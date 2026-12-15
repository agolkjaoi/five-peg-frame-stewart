import HanoiFreeSlots

/-! Reduction of adjacent slots and transport of capacity certificates.
Only soundness in the direction used for exclusion is needed. -/
namespace Hanoi.FreeSlots
open Replay

variable {A B C D : Slots} {a b n : Nat} {w u v : Trace} {x : Peg}

def Proper (w : Trace) := ∀ e ∈ w, e.1 ≠ e.2
def Subsumed (A B : Slots) := ∀ w, Proper w → Read A w → Read B w

theorem Subsumed.refl (A : Slots) : Subsumed A A := fun _ _ h => h

theorem Subsumed.trans (h : Subsumed A B) (g : Subsumed B C) : Subsumed A C :=
  fun w ok r => g w ok (h w ok r)

theorem Subsumed.feasible (h : Subsumed A B) (p : Feasible A n) : Feasible B n := by
  obtain ⟨w,q,r⟩ := p
  exact ⟨w,q,h w q.proper r⟩

theorem Subsumed.append (h : Subsumed A B) (g : Subsumed C D) :
    Subsumed (A++C) (B++D) := by
  intro w ok r
  obtain ⟨u,v,rfl,f,j⟩ := r.split
  exact (h u (fun e he => ok _ (List.mem_append_left _ he)) f).join
    (g v (fun e he => ok _ (List.mem_append_right _ he)) j)

def subset (a b : Nat) := (a &&& b) == a

theorem subset_has (h : subset a b = true) (hx : Has a x) : Has b x := by
  have eq : a &&& b = a := beq_iff_eq.mp h
  rw [← eq] at hx
  unfold Has at *
  simp only [Nat.testBit_and,Bool.and_eq_true] at hx
  exact hx.2

theorem nested (ha : subset a n = true) (hb : subset b n = true) :
    Subsumed [a,b] [n] := by
  intro w _ r
  obtain ⟨u,v,rfl,p,q⟩ := r.head
  apply Read.single
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact ⟨subset_has ha (p e h).1,subset_has ha (p e h).2⟩
  · exact ⟨subset_has hb (q.only e h).1,subset_has hb (q.only e h).2⟩

def tiny (a : Nat) := a == 0 || a == 1 || a == 2 || a == 4 || a == 8 || a == 16

theorem no_edge (h : tiny a = true) : ∀ x y : Peg, Has a x → Has a y → x = y := by
  simp only [tiny,Bool.or_eq_true,beq_iff_eq] at h
  unfold Has
  rcases h with h|h <;> repeat' first | subst a; decide | rcases h with h|h

theorem unused (h : tiny a = true) : Subsumed (a::A) A := by
  intro w good r
  obtain ⟨u,v,rfl,f,g⟩ := r.head
  cases u with
  | nil => exact g
  | cons e u =>
    have pair := f e List.mem_cons_self
    exact False.elim (good e List.mem_cons_self (no_edge h _ _ pair.1 pair.2))

/-- Prepend one new slot to a previously reduced suffix. -/
def push (a : Nat) : Slots → Slots
  | [] => if tiny a then [] else [a]
  | b::A =>
    if tiny a || subset a b then b::A
    else if subset b a then push a A else a::b::A

theorem push_sound (a : Nat) (A : Slots) : Subsumed (a::A) (push a A) := by
  have self (b : Nat) : subset b b = true := by simp [subset]
  induction A with
  | nil =>
    rw [push]
    split
    · exact unused ‹_›
    exact .refl _
  | cons b A ih =>
    rw [push]
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with h|h
      · exact unused h
      exact (nested h (self _)).append (.refl A)
    split
    · rename_i h
      exact ((nested (self _) h).append (.refl A)).trans ih
    exact .refl _


theorem Read.front (tail : Read (b::B) v) (allowed : ∀ e ∈ u, Permits b e) :
    Read (b::B) (u++v) := by
  induction u with
  | nil => exact tail
  | cons _ _ ih =>
    exact .use (allowed _ List.mem_cons_self)
      (ih (fun _ he => allowed _ (List.mem_cons_of_mem _ he)))

def seek (a : Nat) : Slots → Slots
  | [] => []
  | b::B => if subset a b then b::B else seek a B

def embeds : Slots → Slots → Bool
  | [], _ => true
  | a::A, B =>
    match seek a B with
    | [] => false
    | b::C => embeds A (b::C)

theorem seek_read (eq : seek a B = b::C) (h : Read (b::C) w) :
    subset a b = true ∧ Read B w := by
  induction B with
  | nil => simp [seek] at eq
  | cons s B ih =>
    rw [seek] at eq
    split at eq
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨‹_›,h⟩
    exact ⟨(ih eq).1,.next (ih eq).2⟩

theorem embeds_sound (e : embeds A B = true) : Subsumed A B := by
  induction A generalizing B with
  | nil =>
    intro w _ h
    cases h
    exact .empty _
  | cons a A ih =>
    rw [embeds] at e
    split at e
    · contradiction
    rename_i b C found
    intro w ok r
    obtain ⟨u,v,rfl,f,q⟩ := r.head
    have rest := ih e v (fun _ m => ok _ (List.mem_append_right _ m)) q
    have le := (seek_read found rest).1
    exact (seek_read found (rest.front (u := u) (fun _ m =>
      ⟨subset_has le (f _ m).1,subset_has le (f _ m).2⟩))).2

theorem Read.rename (h : Read A w) (f : Peg → Peg) (g : Nat → Nat)
    (ok : ∀ a x, Has a x → Has (g a) (f x)) :
    Read (A.map g) (w.map (renameEdge f)) := by
  induction h with
  | nil => exact .nil
  | next _ ih => exact .next ih
  | use pair _ ih =>
    apply Read.use _ ih
    exact permits_edge.mpr ⟨ok _ _ pair.1,ok _ _ pair.2⟩

theorem Feasible.embed (h : Feasible A n) (f : Peg → Peg)
    (inj : ∀ a b, f a = f b → a = b) (g : Nat → Nat)
    (ok : ∀ a x, Has a x → Has (g a) (f x)) (e : embeds (A.map g) B = true) :
    Feasible B n := by
  obtain ⟨w,p,r⟩ := h
  exact (embeds_sound e).feasible ⟨_,p.map f inj,r.rename f g ok⟩

end Hanoi.FreeSlots
