import HanoiFreeChildren

/-! Starting capacities. All slot calculations take place on a fixed
five-element alphabet, including the tests on smaller subsets. -/
namespace Hanoi.FreeSlots

variable {A B : Slots} {n a b : Nat}

def emptyTest (A : Slots) : Bool := A.isEmpty

theorem empty_safe : Safe emptyTest 0 := by
  intro A pass
  cases A with
  | nil => exact bound_empty
  | cons => contradiction

theorem pair : Bound [3] 1 :=
  children_bound empty_safe (by decide +kernel)

def threeTest : Test := children (children (children (children emptyTest)))

theorem triple : Bound [7] 4 :=
  children_safe (children_safe (children_safe (children_safe empty_safe))) _
    (by decide +kernel)


/-- Nibble values indicate the proven capacity for at most four pegs.
The sentinel 15 must be rejected as a slot price. -/
def cost (a : Nat) := (0xfaa4a441a4414110a441411041101000 >>> (4*a)) &&& 15
def target (a : Nat) := (0xfbde779ce379ce338c6179ce338c6138c6118420 >>> (5*a)) &&& 31

/-- Move the set bits to the leftmost available peg numbers.
Each entry uses three bits per peg. The table is checked below. -/
def compact (a : Nat) (x : Peg) : Peg :=
  ⟨((0x8d10d111a3022236a108c0d18c111a7110a10d42c181a51906308c6808d18d11110e22c421a89910b0a16840d18d11190a32846118d111a063444688 >>> (15*a+3*x.val)) &&& 7) % 5, Nat.mod_lt _ (by decide)⟩

theorem table :
    ∀ a : Fin 32,
      (∀ i j, compact a i = compact a j → i = j) ∧
      (∀ i : Peg, a.val.testBit i.val = true → (target a).testBit (compact a i).val = true) ∧
      ((target a = 0 ∨ target a = 1) ∧ cost a = 0 ∨
        target a = 3 ∧ cost a = 1 ∨ target a = 7 ∧ cost a = 4 ∨
        target a = 15 ∧ cost a = 10 ∨ cost a = 15) := by
  decide +kernel

theorem compressed (h : Bound [target a] n) (ha : a < 32) : Bound [a] n := by
  obtain ⟨inj,move,_⟩ := table ⟨a,ha⟩
  rintro k ⟨w,p,r⟩
  apply h
  refine ⟨_,p.map (compact a) inj,Read.single ?_⟩
  intro e mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact permits_edge.mpr ⟨move _ (r.only e he).1,move _ (r.only e he).2⟩


def Prices (limit : Nat) := ∀ a, a < 31 → cost a ≤ limit → Bound [a] (cost a)

theorem prices (limit : Nat) (lt : limit < 15) (four : 10 ≤ limit → Bound [15] 10) :
    Prices limit := by
  intro a small le
  have sz : a < 32 := by omega
  have tests := (table ⟨a,sz⟩).2.2
  change ((target a = 0 ∨ target a = 1) ∧ cost a = 0 ∨
      target a = 3 ∧ cost a = 1 ∨ target a = 7 ∧ cost a = 4 ∨
      target a = 15 ∧ cost a = 10 ∨ cost a = 15) at tests
  suffices h : Bound [target a] (cost a) by
    intro j live
    exact compressed h sz live
  rcases tests with ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ | h
  · rw [e]
    have few : tiny (target a) = true := by rcases h with h|h <;> rw [h] <;> decide
    intro k live
    exact bound_empty ((unused few).feasible live)
  · rw [h,e]; exact pair
  · rw [h,e]; exact triple
  · rw [h,e]; exact four (by omega)
  · omega

theorem small_prices : Prices 4 := prices _ (by decide) (fun h => by omega)

end Hanoi.FreeSlots
