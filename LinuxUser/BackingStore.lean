import Std.Data.TreeMap

namespace LinuxUser

namespace BackingStore

def pageSize : Nat := 4096

abbrev PageId := Nat

abbrev PageBytes := { bytes : ByteArray // bytes.size = pageSize }

def PageBytes.zeros : PageBytes := ⟨⟨Array.replicate pageSize 0⟩, Array.size_replicate⟩

def PageBytes.get (bytes : PageBytes) (offset : Fin pageSize) : UInt8 :=
  bytes.1[offset.1]'(Nat.lt_of_lt_of_eq offset.2 bytes.2.symm)

def PageBytes.set (bytes : PageBytes) (offset : Fin pageSize) (byte : UInt8) : PageBytes :=
  ⟨bytes.1.set offset.1 byte (Nat.lt_of_lt_of_eq offset.2 bytes.2.symm), by
    rw [← ByteArray.size_data, ByteArray.data_set, Array.size_set, ByteArray.size_data, bytes.2]⟩

def pageOf (page : PageId) (offset : Nat) : PageId := (page * pageSize + offset) / pageSize

def offsetOf (page : PageId) (offset : Nat) : Fin pageSize :=
  ⟨(page * pageSize + offset) % pageSize, Nat.mod_lt _ (by decide)⟩

end BackingStore

structure BackingStore where
  pages : Std.TreeMap BackingStore.PageId BackingStore.PageBytes := {}
  nextPage : BackingStore.PageId := 0
  deriving Inhabited

namespace BackingStore

def read (store : BackingStore) (page : PageId) (offset : Nat) : UInt8 :=
  match store.pages[pageOf page offset]? with
  | some bytes => bytes.get (offsetOf page offset)
  | none => 0

def write (store : BackingStore) (page : PageId) (offset : Nat) (byte : UInt8) : BackingStore :=
  { store with
    pages := store.pages.alter (pageOf page offset) fun bytes =>
      some ((bytes.getD PageBytes.zeros).set (offsetOf page offset) byte) }

def pageCount (bytes : Nat) : Nat := (bytes + pageSize - 1) / pageSize

def pagesSpanned (address length : Nat) : Nat :=
  (address + length - 1) / pageSize - address / pageSize + 1

def allocated (store : BackingStore) (page : PageId) : Bool := page < store.nextPage

def allocate (store : BackingStore) (n : Nat := 1) : PageId × BackingStore :=
  (store.nextPage, { store with nextPage := store.nextPage + n })

def erasePages (pages : Std.TreeMap Nat PageBytes) (low high : Nat) : Std.TreeMap Nat PageBytes :=
  match pages.getKeyGE? low with
  | some key =>
    if inside : low ≤ key ∧ key < high then
      erasePages (pages.erase key) (key + 1) high
    else pages
  | none => pages
termination_by high - low
decreasing_by omega

def copyPage (store : BackingStore) (source target : PageId) : BackingStore :=
  { store with
    pages := match store.pages[source]? with
      | some bytes => store.pages.insert target bytes
      | none => store.pages.erase target }

def clearPages (store : BackingStore) (start count : Nat) : BackingStore :=
  { store with pages := erasePages store.pages start (start + count) }

end BackingStore

end LinuxUser
