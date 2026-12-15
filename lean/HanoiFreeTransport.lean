import HanoiFreeBlocks

/-! An exclusion for one word applies after reflecting time, renaming
the pegs, taking subsets of the masks and omitting slots. A hint may
pick any candidate. Its validity is checked on the actual masks. -/
namespace Hanoi.FreeSlots
open Replay

def name (h : Nat) (x : Peg) : Peg :=
  ⟨((h >>> (3*x.val)) &&& 7) % 5, Nat.mod_lt _ (by decide)⟩

def distinct (f : Peg → Peg) : Bool :=
  every (fun i => every (fun j => i == j || f i != f j))

theorem distinct_inj {f : Peg → Peg} (ok : distinct f = true) :
    ∀ i j, f i = f j → i = j := by
  intro i j eq
  have a := every_of (every_of ok i) j
  simpa [eq] using a

def part (f : Peg → Peg) (a : Nat) (i : Peg) :=
  if a.testBit (f i).val then (1 : Nat) <<< i.val else 0

def pull (f : Peg → Peg) (a : Nat) :=
  part f a 0 ||| part f a 1 ||| part f a 2 ||| part f a 3 ||| part f a 4

theorem has_pull (a : Nat) (f : Peg → Peg) (i : Peg) :
    Has (pull f a) i → Has a (f i) := by
  have one (x : Peg) :
      (part f a x).testBit i.val = true ↔ x = i ∧ Has a (f x) := by
    unfold part Has
    split
    · have t : ∀ x y : Peg, ((1 : Nat) <<< x.val).testBit y.val = true ↔ x = y := by decide
      rw [t]
      simp [*]
    · simp [*]
  intro hit
  simp only [Has,pull,Nat.testBit_or,Bool.or_eq_true,one] at hit
  rcases hit with (((⟨rfl,h⟩ | ⟨rfl,h⟩) | ⟨rfl,h⟩) | ⟨rfl,h⟩) | ⟨rfl,h⟩ <;> exact h

variable {A B : Slots} {n l : Nat} {w : Trace}

theorem Read.pull_back (f : Peg → Peg) (h : Read (A.map (pull f)) w) :
    Read A (w.map (renameEdge f)) := by
  induction A generalizing w with
  | nil => cases h; exact .nil
  | cons a A ih =>
    obtain ⟨u,v,rfl,p,q⟩ := h.head
    rw [List.map_append]
    apply Read.front (.next (ih q))
    intro e m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    exact permits_edge.mpr ⟨has_pull _ _ _ (p _ he).1,has_pull _ _ _ (p _ he).2⟩

theorem Bound.pull_back (h : Bound A n) (f : Peg → Peg) (ok : distinct f = true) :
    Bound (A.map (pull f)) n := by
  rintro m ⟨w,p,r⟩
  exact h ⟨_,p.map f (distinct_inj ok),r.pull_back f⟩


/-- A row names one parent and the relabelled children against which
to compare its actual branches. -/
abbrev Row := Slots × List Nat
abbrev Layer := List Row

def Good (d : Array Slots) (n : Nat) := ∀ A ∈ d, Bound A n

def clone (d : Array Slots) (h : Nat) : Slots :=
  let f := name h
  if distinct f then
    let W := d[h >>> 16]?.getD []
    (if h.testBit 15 then W.reverse else W).map (pull f)
  else []

theorem empty_bound (n : Nat) : Bound [] n := by
  intro m live
  exact Nat.le_trans (bound_empty live) (Nat.zero_le _)

theorem clone_bound {d : Array Slots} (good : Good d n) (h : Nat) :
    Bound (clone d h) n := by
  have prev : Bound (d[h >>> 16]?.getD []) n := by
    by_cases b : h >>> 16 < d.size
    · rw [Array.getElem?_eq_getElem b]
      exact good _ (Array.getElem_mem b)
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt b)]
    exact empty_bound _
  unfold clone
  dsimp only
  split
  · rename_i ok
    intro m live
    apply Bound.pull_back _ _ ok live
    split
    · intro j a
      have z := a.flip
      rw [List.reverse_reverse] at z
      exact prev z
    exact prev
  · intro j live; exact empty_bound n live

def compareTo (l n : Nat) (candidates : List Slots) (A : Slots) : Bool :=
  decide (blocks l A ≤ n) || candidates.any (embeds A)

theorem compare_safe {d : Array Slots} (prices : Prices l) (small : n < 32)
    (good : Good d n) (hs : List Nat) : Safe (compareTo l n (hs.map (clone d))) n := by
  intro A pass m live
  rw [compareTo,Bool.or_eq_true] at pass
  rcases pass with price | cover
  · exact block_safe prices small _ price live
  obtain ⟨W,mem,sub⟩ := List.any_eq_true.mp cover
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp mem
  exact clone_bound good h ((embeds_sound sub).feasible live)


def words (rows : Layer) : Array Slots := (rows.map Prod.fst).toArray

def verifyLayer (l n : Nat) (d : Array Slots) (rows : Layer) : Bool :=
  rows.all fun row =>
    let candidates := row.2.map (clone d)
    children (compareTo l n candidates) row.1

theorem verifyLayer_sound {d : Array Slots} {rows : Layer} (prices : Prices l) (small : n < 32)
    (prev : Good d n) (pass : verifyLayer l n d rows = true) : Good (words rows) (n+1) := by
  intro A member m live
  simp [words] at member
  obtain ⟨hs,mem⟩ := member
  exact children_bound (compare_safe prices small prev hs)
    (List.all_eq_true.mp pass (A,hs) mem) live

/-- Layers are supplied from the largest board to the smallest.
Every child index points into the very next layer. -/
def first : List Layer → Array Slots
  | [] => #[]
  | rows::_ => words rows

def verify (l : Nat) : Nat → List Layer → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, rows::rest => verify l n rest && verifyLayer l n (first rest) rows

theorem verify_sound {layers : List Layer} (prices : Prices l) (small : n ≤ 32)
    (pass : verify l n layers = true) : Good (first layers) n := by
  induction layers generalizing n with
  | nil => simp [Good,first]
  | cons rows rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [verify,Bool.and_eq_true] at pass
      exact verifyLayer_sound prices (by omega) (ih (by omega) pass.1) pass.2

def check (l n : Nat) (root : Slots) (layers : List Layer) :=
  first layers == #[root] && verify l n layers

theorem check_bound {layers : List Layer} (prices : Prices l) (small : n ≤ 32)
    (pass : check l n A layers = true) : Bound A n := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at pass
  have good := verify_sound prices small pass.2
  rw [pass.1] at good
  intro j live
  exact good A (by simp) live

end Hanoi.FreeSlots
