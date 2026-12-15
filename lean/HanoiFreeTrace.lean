import HanoiSlotCapacity

/-! A trace records just the unordered pairs, as in the replay proof.
Tracing one disk requires it to be clear of every remaining pair.
No initial or final peg is prescribed. -/
namespace Hanoi.FreeSlots
open Replay EssentialShadows

abbrev Peg := Fin 5
abbrev Trace := Word 5

inductive Thread : Peg → Peg → Trace → Nat → Trace → Prop
  | nil (x) : Thread x x [] 0 []
  | stay {x y e w k v} (a : e.1 ≠ x) (b : e.2 ≠ x) (h : Thread x y w k v) :
      Thread x y (e::w) k (e::v)
  | move {x z y w k v} (ne : x ≠ z) (h : Thread z y w k v) :
      Thread x y (edge x z::w) (k+1) v

inductive Pack : Nat → Trace → Prop
  | nil : Pack 0 []
  | step {x y w k v n} (h : Thread x y w k v) (pos : 0 < k) (cap : k ≤ 3)
      (r : Pack n v) : Pack (n+1) w

variable {n k m : Nat} {x y z : Peg} {v w u s : Trace}
    {c : Board n 5} {ms : List (Move n 5)}

theorem thread_high (i : Fin n) (leg : LegalPath c ms) :
    Thread (c i) (run c ms i) (high i.val c ms) (movesOf [i] ms)
      (high (i.val+1) c ms) := by
  induction ms generalizing c with
  | nil => exact .nil _
  | cons a ms ih =>
    obtain ⟨j,D⟩ := a
    have tail := ih leg.2
    have after : run c ((j,D)::ms) = run (place c j D) ms := rfl
    rw [after,high,high]
    by_cases eq : j = i
    · subst j
      simp only [place,ite_true] at tail
      have freq : movesOf [i] ((i,D)::ms) = movesOf [i] ms + 1 := by
        simp [movesOf,List.countP_cons]
      rw [freq]
      simp only [Nat.lt_irrefl,ite_false,Nat.lt_succ_self,ite_true]
      exact .move leg.1.1 tail
    have freq : movesOf [i] ((j,D)::ms) = movesOf [i] ms := by
      simp [movesOf,List.countP_cons,eq]
    rw [freq]
    have peq : place c j D i = c i := by simp [place,Ne.symm eq]
    rw [peq] at tail
    by_cases lt : j < i
    · simp only [if_pos (show j.val < i.val from lt),if_pos (show j.val < i.val+1 by omega)]
      exact tail
    · simp only [if_neg (show ¬j.val < i.val from lt),if_neg (show ¬j.val < i.val+1 by omega)]
      have free := leg.1.2 i (show i < j by omega)
      have off := Avoids.single (Ne.symm free.1) (Ne.symm free.2) _ List.mem_cons_self
      exact .stay off.1 off.2 tail

theorem pack_high (leg : LegalPath c ms)
    (pos : ∀ d, 0 < movesOf [d] ms) (cap : ∀ d, movesOf [d] ms ≤ 3)
    (r : Nat) (eq : r+k = n) : Pack k (high r c ms) := by
  induction k generalizing r with
  | zero =>
    rw [high_empty (by omega : n ≤ r)]
    exact .nil
  | succ k ih =>
    let i : Fin n := ⟨r,by omega⟩
    exact .step (thread_high i leg) (pos i) (cap i) (ih (r+1) (by omega))

theorem excluded_of_no_pack (b : Nat) (h : ∀ w, ¬Pack (b+1) w) : Excluded 5 3 b := by
  intro c ms leg pos cap
  exact h _ (pack_high leg pos cap 0 (by omega))


theorem Thread.append (a : Thread x y w k v) (b : Thread y z u m s) :
    Thread x z (w++u) (k+m) (v++s) := by
  induction a with
  | nil => simpa
  | stay i j _ ih => exact .stay i j (ih b)
  | move ne _ ih => rw [Nat.succ_add]; exact .move ne (ih b)

theorem Thread.reverse (h : Thread x y w k v) : Thread y x w.reverse k v.reverse := by
  induction h with
  | nil => exact .nil _
  | stay i j _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.stay i j (.nil _))
  | @move x z y w k v ne _ ih =>
    rw [List.reverse_cons,edge_symm x z]
    simpa using ih.append (.move ne.symm (.nil _))

theorem Pack.reverse (h : Pack n w) : Pack n w.reverse := by
  induction h with
  | nil => exact .nil
  | step h pos cap _ ih => exact .step h.reverse pos cap ih

theorem Thread.stationary (h : Thread x y w 0 v) : w = v := by
  generalize eq : 0 = k at h
  induction h with
  | nil => rfl
  | stay _ _ _ ih => rw [ih eq]
  | move => omega

theorem Thread.split (h : Thread x y (w++u) k v) :
    ∃ z l m a b, k = l+m ∧ v = a++b ∧ Thread x z w l a ∧ Thread z y u m b := by
  induction w generalizing x k v with
  | nil => exact ⟨x,0,k,[],v,by omega,rfl,.nil _,h⟩
  | cons e w ih =>
    rw [List.cons_append] at h
    cases h with
    | stay i j tail =>
      obtain ⟨z,l,m,a,b,eq,rfl,f,g⟩ := ih tail
      exact ⟨z,l,m,e::a,b,eq,rfl,.stay i j f,g⟩
    | move ne tail =>
      obtain ⟨z,l,m,a,b,eq,rfl,f,g⟩ := ih tail
      exact ⟨z,l+1,m,a,b,by omega,rfl,.move ne f,g⟩

theorem Pack.maybe (f : Thread x y w k v) (cap : k ≤ 3) (h : Pack n v) :
    ∃ m, Pack m w ∧ n ≤ m ∧ (0 < k → n < m) := by
  cases k with
  | zero => exact ⟨n,f.stationary.symm ▸ h,by omega,by omega⟩
  | succ k => exact ⟨n+1,.step f (by omega) cap h,by omega,by omega⟩

/-- Both pieces have their own active disk counts. A disk active
on both pieces contributes to both upper bounds. -/
theorem Pack.split (h : Pack n (w++u)) :
    ∃ l m, Pack l w ∧ Pack m u ∧ n ≤ l+m := by
  induction n generalizing w u with
  | zero =>
    have eq : w++u = [] := by generalize w++u = t at *; cases h; rfl
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨0,0,.nil,.nil,by omega⟩
  | succ n ih =>
    cases h with
    | step f pos cap tail =>
      obtain ⟨z,l,m,a,b,eq,rfl,first,last⟩ := f.split
      obtain ⟨i,j,one,two,le⟩ := ih tail
      obtain ⟨d,h1,_,_⟩ := Pack.maybe first (by omega) one
      obtain ⟨e,h2,_,_⟩ := Pack.maybe last (by omega) two
      exact ⟨d,e,h1,h2,by omega⟩


theorem Thread.map (h : Thread x y w k v) (f : Peg → Peg)
    (inj : ∀ a b, f a = f b → a = b) :
    Thread (f x) (f y) (w.map (renameEdge f)) k (v.map (renameEdge f)) := by
  induction h with
  | nil => exact .nil _
  | @stay x y e _ _ _ a b _ ih =>
    have off := Avoids.single (fun h => a (inj _ _ h : e.1 = x))
      (fun h => b (inj _ _ h : e.2 = x)) _ List.mem_cons_self
    exact .stay off.1 off.2 ih
  | move ne _ ih =>
    rw [List.map_cons,rename_edge]
    exact .move (fun h => ne (inj _ _ h)) ih

theorem Pack.map (h : Pack n w) (f : Peg → Peg) (inj : ∀ a b, f a = f b → a = b) :
    Pack n (w.map (renameEdge f)) := by
  induction h with
  | nil => exact .nil
  | step path pos cap _ ih => exact .step (path.map f inj) pos cap ih

theorem Thread.proper (h : Thread x y w k v) (proper : ∀ e ∈ v, e.1 ≠ e.2) :
    ∀ e ∈ w, e.1 ≠ e.2 := by
  induction h with
  | nil => simp
  | stay _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact proper _ List.mem_cons_self
    exact ih (fun a ha => proper _ (List.mem_cons_of_mem _ ha)) e he
  | move ne _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · unfold edge; split <;> first | exact ne | exact ne.symm
    exact ih proper e he

theorem Pack.proper (h : Pack n w) : ∀ e ∈ w, e.1 ≠ e.2 := by
  induction h with
  | nil => simp
  | step path _ _ _ ih => exact path.proper ih

end Hanoi.FreeSlots
