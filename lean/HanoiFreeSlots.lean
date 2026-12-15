import HanoiFreeTrace

/-! Available slots for the disks not traced yet. Lists run in chronological
order. A slot allows zero or more moves. -/
namespace Hanoi.FreeSlots
open Replay

abbrev Slots := List Nat

def Has (a : Nat) (x : Peg) := a.testBit x.val = true
def without (a : Nat) (x : Peg) := a &&& (31 ^^^ (1 <<< x.val))

variable {A B C : Slots} {a b k n m : Nat} {w v u : Trace} {x y : Peg}
    {e : Edge 5}

theorem has_all (x : Peg) : Has 31 x := by
  revert x
  unfold Has
  decide

@[simp] theorem has_without : Has (without a x) y ↔ Has a y ∧ y ≠ x := by
  have test : ∀ x y : Peg, (31 ^^^ ((1 : Nat) <<< x.val)).testBit y.val = true ↔ y ≠ x := by
    decide
  simp only [Has,without,Nat.testBit_and,Bool.and_eq_true,test]

def Permits (a : Nat) (e : Edge 5) := Has a e.1 ∧ Has a e.2

@[simp] theorem permits_edge : Permits a (edge x y) ↔ Has a x ∧ Has a y := by
  unfold Permits edge
  split <;> simp [and_comm]

inductive Read : Slots → Trace → Prop
  | nil : Read [] []
  | next {A w a} (h : Read A w) : Read (a::A) w
  | use {A w a e} (ok : Permits a e) (h : Read (a::A) w) : Read (a::A) (e::w)

def Feasible (A : Slots) (n : Nat) := ∃ w, Pack n w ∧ Read A w
def Bound (A : Slots) (m : Nat) := ∀ {n}, Feasible A n → n ≤ m

theorem Read.empty (A : Slots) : Read A [] := by
  induction A with
  | nil => exact .nil
  | cons _ _ ih => exact .next ih

theorem Read.single (h : ∀ e ∈ w, Permits a e) : Read [a] w := by
  induction w with
  | nil => exact .next .nil
  | cons _ _ ih =>
    exact .use (h _ List.mem_cons_self)
      (ih (fun e he => h _ (List.mem_cons_of_mem _ he)))

theorem all_read (w : Trace) : Read [31] w :=
  .single (fun _ _ => ⟨has_all _,has_all _⟩)

theorem five_cap (h : Bound [31] 20) : SlotCapacity.FiveCap := by
  apply excluded_of_no_pack
  intro w p
  have := h ⟨w,p,all_read w⟩
  omega


theorem Read.join (h : Read A w) (g : Read B v) : Read (A++B) (w++v) := by
  induction h with
  | nil => exact g
  | next _ ih => exact .next ih
  | use ok _ ih => exact .use ok ih

theorem Read.split (h : Read (A++B) w) :
    ∃ u v, w = u++v ∧ Read A u ∧ Read B v := by
  generalize eq : A++B = W at h
  induction h generalizing A with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨[],[],rfl,.nil,.nil⟩
  | next tail ih =>
    cases A with
    | nil => exact ⟨[],_,rfl,.nil,by rw [List.nil_append] at eq; rw [eq]; exact .next tail⟩
    | cons a A =>
      obtain ⟨rfl,r⟩ := List.cons.inj eq
      obtain ⟨u,v,rfl,f,g⟩ := ih r
      exact ⟨u,v,rfl,.next f,g⟩
  | @use W w a e ok tail ih =>
    cases A with
    | nil => exact ⟨[],_,rfl,.nil,by rw [List.nil_append] at eq; rw [eq]; exact .use ok tail⟩
    | cons z A =>
      obtain ⟨rfl,r⟩ := List.cons.inj eq
      obtain ⟨u,v,rfl,f,g⟩ := ih eq
      exact ⟨e::u,v,rfl,.use ok f,g⟩

theorem Read.only (h : Read [a] w) : ∀ e ∈ w, Permits a e := by
  induction w with
  | nil => simp
  | cons e w ih =>
    cases h with
    | next tail => cases tail
    | use ok tail =>
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ok
      exact ih tail e later

theorem Read.head (h : Read (a::A) w) :
    ∃ u v, w = u++v ∧ (∀ e ∈ u, Permits a e) ∧ Read A v := by
  obtain ⟨u,v,rfl,f,g⟩ := Read.split (A := [a]) (B := A) h
  exact ⟨u,v,rfl,f.only,g⟩

theorem Bound.add (h : Bound A k) (g : Bound B m) : Bound (A++B) (k+m) := by
  rintro n ⟨w,p,r⟩
  obtain ⟨u,v,rfl,f,q⟩ := r.split
  obtain ⟨l,i,a,b,le⟩ := p.split
  exact Nat.le_trans le (Nat.add_le_add (h ⟨_,a,f⟩) (g ⟨_,b,q⟩))


theorem Read.flip (h : Read A w) : Read A.reverse w.reverse := by
  induction A generalizing w with
  | nil => cases h; exact .nil
  | cons a A ih =>
    obtain ⟨u,v,rfl,first,tail⟩ := h.head
    rw [List.reverse_cons,List.reverse_append]
    exact (ih tail).join (.single (fun e he => first e (List.mem_reverse.mp he)))

theorem Feasible.flip (h : Feasible A n) : Feasible A.reverse n := by
  obtain ⟨w,p,r⟩ := h
  exact ⟨_,p.reverse,r.flip⟩

/-- The slots below a disk's trajectory. During a move the original
slot occurs on both sides of the cut with a different peg removed. -/
inductive Cut : Peg → Slots → Nat → Slots → Prop
  | nil (x) : Cut x [] 0 []
  | next {x a A k B} (h : Cut x A k B) :
      Cut x (a::A) k (without a x :: B)
  | step {x z a A k B} (src : Has a x) (dst : Has a z) (ne : x ≠ z)
      (h : Cut z (a::A) k B) : Cut x (a::A) (k+1) (without a x :: B)

/-- During reconstruction the slots are used from left to right,
without a bound on the number of times one slot can be used. -/
theorem Read.cut (h : Read A w) (d : Thread x y w k v) :
    ∃ B, Cut x A k B ∧ Read B v := by
  induction h generalizing x k v with
  | nil =>
    cases d
    exact ⟨_,.nil _,.nil⟩
  | next _ ih =>
    obtain ⟨_,c,r⟩ := ih d
    exact ⟨_,.next c,.next r⟩
  | @use A w a e ok h ih =>
    cases d with
    | stay i j tail =>
      obtain ⟨B,c,r⟩ := ih tail
      have yes : Permits (without a x) e := ⟨has_without.mpr ⟨ok.1,i⟩,has_without.mpr ⟨ok.2,j⟩⟩
      cases c with
      | next t => exact ⟨_,.next t,.use yes r⟩
      | step s u ne t => exact ⟨_,.step s u ne t,.use yes r⟩
    | move ne tail =>
      obtain ⟨B,c,r⟩ := ih tail
      rw [permits_edge] at ok
      exact ⟨_,.step ok.1 ok.2 ne c,.next r⟩

theorem Feasible.child (h : Feasible A (n+1)) :
    ∃ x k B, 0 < k ∧ k ≤ 3 ∧ Cut x A k B ∧ Feasible B n := by
  obtain ⟨w,p,r⟩ := h
  cases p with
  | step path pos cap tail =>
    obtain ⟨_,c,t⟩ := r.cut path
    exact ⟨_,_,_,pos,cap,c,_,tail,t⟩

theorem bound_empty : Bound [] 0 := by
  intro n h
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    obtain ⟨_,_,_,pos,_,c,_⟩ := h.child
    cases c; omega

end Hanoi.FreeSlots
