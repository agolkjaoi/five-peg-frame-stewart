import HanoiReplayCopy
import HanoiReplayCovers

/-!
From actual upper moves to the observation hypotheses of cover_split.
The low disks may be a sparse subset of the original ranks, and may
include disks that never move in the chosen interval.
-/
namespace Hanoi.Replay.Switch
open Essential Gates

variable {n p r : Nat} {c : Board n p} {xs : List (Move n p)} {S : Fin n → Prop}

/-- Exact dual to weaving for the original lower trajectory. Every
upper letter emits its two endpoints, in the original order. -/
theorem read_actual (leg : LegalPath c xs) (small : ∀ i, S i → i.val < r) :
    let u := c ∘ (ranks S).get
    ∃ ys U, Reads u ys (requests (high r c xs)) U ∧ word u ys = letters S c xs ∧
      run u ys = run c xs ∘ (ranks S).get ∧ ys.length = work S xs := by
  classical
  let F := (ranks S).get
  have mem i : S (F i) := (members S _).mpr ⟨i,rfl⟩
  have ord : ∀ i j, i < j → F i < F j := order_get _ (ranks_sorted S)
  induction xs generalizing c with
  | nil => exact ⟨[],_,.done _,rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,U,read,eq,last,len⟩ := ih leg.2
    change Reads (place c a.1 a.2 ∘ F) ys _ U at read
    change word (place c a.1 a.2 ∘ F) ys = _ at eq
    change run (place c a.1 a.2 ∘ F) ys = _ at last
    dsimp only
    rw [high,letters]
    by_cases sa : S a.1
    · obtain ⟨i,hi⟩ : ∃ i, F i = a.1 := (members S _).mp sa
      have same (j) : F j = a.1 ↔ j = i := by
        rw [← hi]
        have := ord i j
        have := ord j i
        exact ⟨fun _ => by omega,congrArg F⟩
      have update : place c a.1 a.2 ∘ F = place (c ∘ F) i a.2 := by
        funext j; simp [place,same]
      rw [update] at read eq last
      have step : Legal (c ∘ F) (i,a.2) := by
        simp only [Legal,Function.comp_apply,hi]
        exact ⟨leg.1.1,fun j hj => leg.1.2 _ (by simpa only [hi] using ord j i hj)⟩
      rw [if_pos sa,if_pos (small _ sa)]
      refine ⟨(i,a.2)::ys,_,.move step read,?_,last,?_⟩
      · change word (c ∘ F) _ = _
        simp only [word,eq,Function.comp_apply,hi]
      · rw [List.length_cons,len]
        simp [work,List.countP_cons,sa]
    · have update : place c a.1 a.2 ∘ F = c ∘ F := by
        funext j
        have ne : F j ≠ a.1 := fun e => sa (e ▸ mem j)
        simp [place,ne]
      rw [update] at read eq last
      rw [if_neg sa]
      have size : ys.length = work S (a::xs) := by
        rw [len]; simp [work,List.countP_cons,sa]
      by_cases lt : a.1.val < r
      · rw [if_pos lt]; exact ⟨ys,_,read,eq,last,size⟩
      rw [if_neg lt,requests_step]
      refine ⟨ys,_,.see ?_ read,eq,last,size⟩
      intro i hit
      have lo := small _ (mem i)
      have clear := leg.1.2 (F i) (Nat.lt_of_lt_of_le lo (Nat.le_of_not_gt lt))
      exact hit.elim clear.1 clear.2

/-- Every request containing A witnesses an actual board with A clear. -/
theorem observed {W U : Request p} (read : Reads c xs W U)
    {A : Fin p} (hit : ∃ m ∈ W, m A) :
    ∃ us vs, xs = us ++ vs ∧ ∀ i, run c us i ≠ A := by
  induction read with
  | done => simp at hit
  | @move c xs _ _ i b _ _ ih =>
    obtain ⟨us,vs,rfl,clear⟩ := ih hit
    exact ⟨(i,b)::us,vs,rfl,clear⟩
  | @see c xs W _ m free _ ih =>
    obtain ⟨s,hs,h⟩ := hit
    rcases List.mem_cons.mp hs with e | rest
    · subst s
      exact ⟨[],xs,rfl,fun i eq => free i ((show A = c i from eq.symm) ▸ h)⟩
    · exact ih ⟨_,rest,h⟩

/-- Removing a peg sends all observed masks through the same relabelling,
even if one disk is motionless on the interval. -/
theorem omit_observations {c : Board n (p+2)} {xs : List (Move n (p+2))}
    {Q : Fin (p+2)} {W U : Request (p+2)} (read : Reads c xs W U)
    (init : ∀ i, c i ≠ Q) (off : Avoids Q (word c xs)) :
    ∃ ys V, Reads (omitPeg Q ∘ c) ys (W.map (fun m => m ∘ liftPeg Q)) V ∧
      ys.length = xs.length ∧ run (omitPeg Q ∘ c) ys = omitPeg Q ∘ run c xs := by
  induction read with
  | done => exact ⟨[],_,.done _,rfl,rfl⟩
  | @see c xs _ _ m free _ ih =>
    obtain ⟨ys,V,ok,len,last⟩ := ih init off
    refine ⟨ys,_,.see ?_ ok,len,last⟩
    intro i
    simpa only [Function.comp_apply,lift_omit _ _ (init i)] using free i
  | @move c xs _ _ i b step _ ih =>
    rw [word] at off
    have dest : b ≠ Q := off.step.1.2
    have next (j) : place c i b j ≠ Q := by
      by_cases e : j = i <;> simp [place,e,dest,init]
    obtain ⟨ys,V,ok,len,last⟩ := ih next off.step.2
    have mv : Legal (omitPeg Q ∘ c) (i,omitPeg Q b) := by
      refine ⟨fun e => step.1 (omit_inj (init _) dest e),?_⟩
      intro j lt
      have both := step.2 j lt
      exact ⟨fun e => both.1 (omit_inj (init _) (init _) e),
        fun e => both.2 (omit_inj (init _) dest e)⟩
    have update : place (omitPeg Q ∘ c) i (omitPeg Q b) = omitPeg Q ∘ place c i b := by
      funext j; by_cases h : j = i <;> simp [place,h]
    rw [← update] at ok last
    exact ⟨(i,omitPeg Q b)::ys,_,.move mv ok,by simp [len],last⟩

def Complete (P Q : Fin p) (w : Word p) : Prop :=
  ∀ A, A ≠ P → A ≠ Q → ∃ m ∈ requests w, m A

/-- A complete interval in an actual arm gives two disjoint essential
plays. The upper requests themselves contribute zero to the budget.
For the six-peg application these are plays on five and four pegs. -/
theorem complete_interval {c : Board n (p+3)} {xs : List (Move n (p+3))}
    {P Q : Fin (p+3)} (ne : P ≠ Q) (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (small : ∀ i, S i → i.val < r) (init : ∀ i, S i → c i ≠ Q)
    (cover : Complete P Q (high r c xs)) :
    ∃ s, s ≤ count S ∧ ∃ U : Word (p+2), ∃ V : Word (p+1),
      Plays s U ∧ Plays (count (fun j : Fin (ranks S).length =>
        s ≤ j.val ∧ c ((ranks S).get j) ≠ P)) V ∧ U.length + V.length ≤ work S xs := by
  obtain ⟨ys,W,read,eq,_,size⟩ := read_actual leg small
  let F := (ranks S).get
  have away i : c (F i) ≠ Q := init _ ((members S _).mpr ⟨i,rfl⟩)
  obtain ⟨zs,T,rd,len,_⟩ := omit_observations (Q := Q) read away
    (by rw [eq]; exact off.sub (letters_sub ..))
  have clear (A : Fin (p+2)) (out : A ≠ omitPeg Q P) :
      ∃ us vs, zs = us ++ vs ∧ ∀ i, run (omitPeg Q ∘ c ∘ F) us i ≠ A := by
    have ap : liftPeg Q A ≠ P := fun e => out
      (lift_inj Q (e.trans (lift_omit Q P ne).symm))
    obtain ⟨m,mem,hit⟩ := cover _ ap (lift_off Q A)
    exact observed rd ⟨_,List.mem_map_of_mem mem,hit⟩
  obtain ⟨s,le,_,U,V,u,v,cost⟩ := Tail.cover_split rd.legal clear
  have same (j) : (omitPeg Q ∘ c ∘ F) j ≠ omitPeg Q P ↔ c (F j) ≠ P :=
    ⟨fun no e => no (congrArg (omitPeg Q) e),fun no e => no (omit_inj (away j) ne e)⟩
  refine ⟨s,le,U,V,u,?_,by rwa [← size,← len]⟩
  have eqCount := count_congr (fun j : Fin (ranks S).length =>
    and_congr_right (fun _ : s ≤ j.val => same j))
  rw [← eqCount]
  exact v

/-- At any two observation times up to v the charged letters belong
to the low group G. The two slopes may be chosen after seeing the split. -/
theorem Cut.six_interval {c : Board n 6} {xs a z b post : List (Move n 6)}
    {P Q B : Fin 6} (cut : Cut c xs P Q r (a ++ z ++ b) post B)
    (ne : P ≠ Q) (full : Complete P Q (high r (run c a) z)) :
    let G := Low xs r
    let d := run c a ∘ (ranks G).get
    ∃ s, s ≤ count G ∧ ∀ t u,
      2^(t+1)*s + 2^(u+1)*count (fun j => s ≤ j.val ∧ d j ≠ P) ≤
        work G z + General.K 2 t + General.K 1 u := by
  have leg := cut.parts.1
  rw [List.append_assoc] at leg
  have path := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).2).1
  have off := cut.avoids.1
  rw [word_append,word_append] at off
  have init (i) (hi : Low xs r i) : run c a i ≠ Q := by
    intro e
    apply cut.off.stays (cut.off.start hi.2)
    exact ⟨a,z++b++post,by rw [cut.split]; simp,e⟩
  obtain ⟨s,le,U,V,pu,pv,len⟩ := complete_interval (S := Low xs r) ne path
    off.parts.1.parts.2 (fun _ hi => hi.1) init full
  refine ⟨s,le,fun t u => ?_⟩
  have l := Support.play (General.line 2 t (fun j _ => General.five j)) pu
  have q := Support.play (General.line 1 u (fun j _ => General.four j)) pv
  simp only [Function.comp_apply]
  omega

/-- Low work is additive even if the intervals share a boundary request.
Thus the same upper move may finish one cover and begin the next. -/
theorem overlap_cost {a b : List (Move n p)} {x : Move n p}
    (small : ∀ i, S i → i.val < r) (big : r ≤ x.1.val) :
    work S (a ++ [x]) + work S (x::b) = work S (a ++ x::b) := by
  have no : ¬S x.1 := fun h => Nat.not_lt_of_le big (small _ h)
  rw [work_append,work_append]
  simp [work,List.countP_cons,no]

end Hanoi.Replay.Switch
