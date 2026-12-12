import HanoiCornerPreparation
import HanoiPegCompression

/-! Simultaneously replace temporary visits to P by direct moves.
The retained visitors are the smallest ranks, and all begin outside P. -/
namespace Hanoi.GuardedVisitors

variable {n p : Nat}

/-- U is the initial board. V specifies the permanent target of each
visitor below the cut; entries of V for larger disks are immaterial. -/
structure AtBoard (cut : Nat) (P : Fin p) (U V c : Board n p) : Prop where
  position : ∀ i, i.val < cut → c i=U i ∨ c i=P ∨ c i=V i
  largeOff : ∀ d, cut ≤ d.val → c d ≠ P
  guarded : ∀ i, i.val < cut → c i=P → ∀ d, cut ≤ d.val → c d ≠ U i
  supported : ∀ i, i.val < cut → c i=V i → ∃ d, cut ≤ d.val ∧ c d=c i

def VisitStep (cut : Nat) (P : Fin p) (U V c : Board n p) (m : Move n p) :=
  m.1.val < cut → (c m.1=U m.1 ∧ m.2=P) ∨ (c m.1=P ∧ m.2=V m.1)

private def Ordered (cut : Nat) (U c : Board n p) :=
  ∀ i d : Fin n, i < d → d.val < cut → U i=U d → c i=U i → c d=U d

private theorem ordered_step {cut : Nat} {P : Fin p} {U V c : Board n p}
    (off : ∀ i, U i ≠ P) (distinct : ∀ i, i.val < cut → V i ≠ U i)
    (m : Move n p) (legal : Legal c m) (trace : VisitStep cut P U V c m)
    (order : Ordered cut U c) : Ordered cut U (place c m.1 m.2) := by
  intro i d lt small same atU
  have si : i.val < cut := Nat.lt_trans lt small
  have ni : i ≠ m.1 := by
    intro e; subst i
    have dst : m.2=U m.1 := by simpa [place] using atU
    rcases trace si with ⟨_,h⟩ | ⟨_,h⟩
    · exact off _ (dst.symm.trans h)
    · exact distinct _ si (h.symm.trans dst)
  have ci : c i=U i := by simpa [place,ni] using atU
  have cd := order i d lt small same ci
  by_cases active : d=m.1
  · subst d; exact False.elim ((legal.2 i lt).1 (ci.trans (same.trans cd.symm)))
  · simpa [place,active] using cd

private def held (P : Fin p) (U c : Board n p) (i : Fin n) :=
  if c i=P then U i else c i

private theorem held_off {P : Fin p} {U c : Board n p} (off : ∀ i, U i ≠ P) (i : Fin n) :
    held P U c i ≠ P := by unfold held; split <;> first | assumption | exact off _

private theorem held_legal {cut : Nat} {P : Fin p} {U V c : Board n p}
    (off : ∀ i, U i ≠ P) (distinct : ∀ i, i.val < cut → V i ≠ U i)
    (m : Move n p) (legal : Legal c m) (trace : VisitStep cut P U V c m)
    (before : AtBoard cut P U V c) (after : AtBoard cut P U V (place c m.1 m.2))
    (order : Ordered cut U c) (keep : m.2 ≠ P) : Legal (held P U c) m := by
  obtain ⟨d,dst⟩ := m
  by_cases small : d.val < cut
  · have inside : c d=P := (trace small).resolve_left (fun h => keep h.2) |>.1
    have target : dst=V d := (trace small).resolve_left (fun h => keep h.2) |>.2
    refine ⟨by simpa [held,inside,target] using (distinct d small).symm,?_⟩
    intro i lt
    have outside : c i ≠ P := by simpa [inside] using (legal.2 i lt).1
    have low : i.val < cut := Nat.lt_trans lt small
    have source : c i ≠ U d := by
      intro eq
      rcases before.position i low with first | middle | last
      · exact off d ((order i d lt small (first.symm.trans eq) first).symm.trans inside)
      · exact outside middle
      · obtain ⟨b,large,support⟩ := before.supported i low last
        exact before.guarded d small inside b large (support.trans eq)
    simpa [held,inside,outside] using And.intro source (legal.2 i lt).2
  · have large : cut ≤ d.val := Nat.le_of_not_gt small
    have src := before.largeOff d large
    refine ⟨by simpa [held,src] using legal.1,?_⟩
    intro i lt
    by_cases inside : c i=P
    · have low : i.val < cut := by
        apply Nat.lt_of_not_ge; intro big; exact before.largeOff i big inside
      have still : place c d dst i=P := by simpa [place,Fin.ne_of_lt lt] using inside
      have a := before.guarded i low inside d large
      have b : dst ≠ U i := by simpa [place] using after.guarded i low still d large
      simpa [held,inside,src] using And.intro a.symm b.symm
    · simpa [held,inside,src] using legal.2 i lt

private theorem initial {W : Board n p → Prop} {c : Board n p} {xs : List (Move n p)}
    (h : Throughout W c xs) : W c := by cases xs with | nil => exact h | cons _ _ => exact h.1

def directMoves (P : Fin p) (xs : List (Move n p)) :=
  xs.filter (fun m => m.2 != P)

private theorem direct_from {cut : Nat} {P : Fin p} {U V : Board n p}
    (off : ∀ i, U i ≠ P) (finalOff : ∀ i, i.val < cut → V i ≠ P)
    (distinct : ∀ i, i.val < cut → V i ≠ U i)
    (c : Board n p) (xs : List (Move n p)) (legal : LegalPath c xs)
    (trace : EveryStep (VisitStep cut P U V) c xs) (valid : Throughout (AtBoard cut P U V) c xs)
    (order : Ordered cut U c) :
    LegalPath (held P U c) (directMoves P xs) ∧
    run (held P U c) (directMoves P xs) = held P U (run c xs) ∧
    Throughout (fun b => ∀ i, b i ≠ P) (held P U c) (directMoves P xs) := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,held_off off⟩
  | cons m xs ih =>
    obtain ⟨d,dst⟩ := m
    have tail := ih _ legal.2 trace.2 valid.2 (ordered_step off distinct _ legal.1 trace.1 order)
    by_cases enter : dst=P
    · have low : d.val < cut := by
        apply Nat.lt_of_not_ge; intro large
        exact (initial valid.2).largeOff d large (by simp [place,enter])
      have src : c d=U d := ((trace.1 low).resolve_right
        (fun h => finalOff d low (h.2.symm.trans enter))).1
      have eq : held P U (place c d dst) = held P U c := by
        funext i
        by_cases e : i=d
        · subst i; simp [held,place,src,off,enter]
        · simp [held,place,e]
      rw [eq] at tail
      simpa [directMoves,List.filter_cons,enter,run] using tail
    · have step := held_legal off distinct (d,dst) legal.1 trace.1 valid.1 (initial valid.2) order enter
      have eq : held P U (place c d dst) = place (held P U c) d dst := by
        funext i; by_cases e : i=d <;> simp [held,place,e,enter]
      rw [eq] at tail
      have result : LegalPath (held P U c) ((d,dst)::directMoves P xs) ∧
          run (held P U c) ((d,dst)::directMoves P xs) = held P U (run (place c d dst) xs) ∧
          Throughout (fun b => ∀ i, b i ≠ P) (held P U c) ((d,dst)::directMoves P xs) :=
        ⟨⟨step,tail.1⟩,tail.2.1,⟨held_off off,tail.2.2⟩⟩
      simpa [directMoves,List.filter_cons,enter,run] using result

/-- Drop all entries into P, keeping the visitors at their original
sources until their exits. Omit P from the board. The cost is bounded
by the number of large moves plus the number of exits of the visitors. -/
theorem replay {k cut : Nat} (P : Fin (k+2)) (U V : Board n (k+2))
    (off : ∀ i, U i ≠ P) (finalOff : ∀ i, i.val < cut → V i ≠ P)
    (distinct : ∀ i, i.val < cut → V i ≠ U i)
    (xs : List (Move n (k+2))) (legal : LegalPath U xs)
    (trace : EveryStep (VisitStep cut P U V) U xs) (valid : Throughout (AtBoard cut P U V) U xs)
    (finished : ∀ i, run U xs i ≠ P) :
    Reach (omitPeg P ∘ U) (omitPeg P ∘ run U xs) (xs.countP (fun m => m.2 != P)) := by
  obtain ⟨ly,ey,clear⟩ := direct_from off finalOff distinct U xs legal trace valid
    (fun _ _ _ _ _ _ => rfl)
  let ys := directMoves P xs
  have proj := Essential.replay_counts (fun i : Fin n => i) (fun _ _ h => h) (fun a => a ≠ P)
    (omitPeg P) (fun _ _ ha hb e => omit_inj ha hb e) (held P U U) ys ly clear
  obtain ⟨zs,lz,ez,len,_⟩ := proj
  have first : held P U U=U := by funext i; simp [held]
  have last : held P U (run U xs) = run U xs := by funext i; simp [held,finished]
  rw [first] at lz ez
  change run (held P U U) ys = _ at ey
  rw [first,last] at ey
  refine ⟨zs,lz,?_,?_⟩
  · simpa only [Function.comp_def,ey] using ez
  · simpa only [ys,directMoves,←List.countP_eq_length_filter] using len

/-- A short enough rank set can reproduce any actual preparation on
one fewer peg at its original cost, with *specified* target peg labels.
Replay backwards from the cut with P initially omitted. The naming at
the original tower is immaterial except at its pinned source. -/
theorem compress_preparation {k j : Nat} (P A : Fin (k+2)) (ap : A ≠ P)
    (room : j ≤ k) (pre : List (Move j (k+2))) (legal : LegalPath (fun _ => A) pre)
    (off : ∀ i, run (fun _ => A) pre i ≠ P) :
    Reach (fun _ => omitPeg P A) (omitPeg P ∘ run (fun _ => A) pre) pre.length := by
  obtain ⟨back,lb,eb,len,_⟩ := path_backwards_counts _ pre legal
  let g : PegCompression.Naming A (omitPeg P A) :=
    ⟨P,ap,omitPeg P,rfl,fun ha hb e => omit_inj ha hb e⟩
  have free (v : Board j (k+2)) : PegCompression.HasHole A v := by
    obtain ⟨R,ar,empty⟩ := CornerPreparation.unused (by omega) A v
    exact ⟨R,ar.symm,empty⟩
  obtain ⟨h,_,rev⟩ := PegCompression.compress back lb (Essential.everywhere _ _ free) g off
  rw [eb,len] at rev
  change Reach (omitPeg P ∘ run (fun _ => A) pre) (fun _ => h.name A) pre.length at rev
  rw [h.pinned] at rev
  exact rev.back

/-- Insert the prepared visitors above a larger tower, carry out the
shortcuts together, and stop on the actual final destinations. -/
theorem evacuation {s j k G : Nat} (P A X : Fin (s+2)) (ap : A ≠ P) (xp : X ≠ P)
    (lo : Board j (s+2)) (U V : Board (j+k) (s+2))
    (cutBoard : U=joinRanks lo (fun _ => A))
    (prep : Reach (fun _ => omitPeg P A) (omitPeg P ∘ lo) G)
    (off : ∀ i, U i ≠ P) (finalOff : ∀ i, i.val < j → V i ≠ P)
    (distinct : ∀ i, i.val < j → V i ≠ U i)
    (xs : List (Move (j+k) (s+2))) (legal : LegalPath U xs)
    (trace : EveryStep (VisitStep j P U V) U xs) (valid : Throughout (AtBoard j P U V) U xs)
    (ends : ∀ i, run U xs i ≠ P ∧ run U xs i ≠ A ∧ run U xs i ≠ X) :
    evacuationDistance (j+k) (omitPeg P A) (omitPeg P X) ≤ G + xs.countP (fun m => m.2 != P) := by
  have first := prep.above_fixed (k := k) (fun _ => omitPeg P A)
  have src : joinRanks (j := j) (k := k) (fun _ => omitPeg P A) (fun _ => omitPeg P A) =
      fun _ => omitPeg P A := by funext i; simp [joinRanks]
  have cut : joinRanks (omitPeg P ∘ lo) (k := k) (fun _ => omitPeg P A) = omitPeg P ∘ U := by
    rw [cutBoard]
    funext i; simp only [Function.comp_apply,joinRanks]; split <;> rfl
  rw [src,cut] at first
  have follow := replay P U V off finalOff distinct xs legal trace valid (fun i => (ends i).1)
  obtain ⟨ms,lm,em,len⟩ := first.trans follow
  have feasible : EvacuationLength (j+k) (omitPeg P A) (omitPeg P X) ms.length := by
    refine ⟨ms,lm,?_,rfl⟩
    rw [em]; intro i
    obtain ⟨ip,ia,ix⟩ := ends i
    exact ⟨fun e => ia (omit_inj ip ap e),fun e => ix (omit_inj ip xp e)⟩
  exact Nat.le_trans (evacuationDistance_spec feasible).2 len

private theorem stationary_without_entry {cut : Nat} {P : Fin p} {U V : Board n p}
    (i : Fin n) (low : i.val < cut) (off : U i ≠ P) (c : Board n p)
    (xs : List (Move n p)) (atSource : c i=U i) (trace : EveryStep (VisitStep cut P U V) c xs)
    (absent : (i,P) ∉ xs) : run c xs i=U i := by
  induction xs generalizing c with
  | nil => exact atSource
  | cons m xs ih =>
    have different : i ≠ m.1 := by
      intro eq; subst i
      have dst : m.2=P := ((trace.1 low).resolve_right
        (fun h => off (atSource.symm.trans h.1))).2
      exact absent (List.mem_cons.mpr (.inl (Prod.ext rfl dst.symm)))
    exact ih _ (by simpa [place,different] using atSource) trace.2
      (fun mem => absent (List.mem_cons_of_mem _ mem))

/-- Every visitor that finishes at its distinct target accounts for
at least one of the removed entries. -/
theorem saved_entries {j k : Nat} (P : Fin p) (U V : Board (j+k) p)
    (off : ∀ i, U i ≠ P) (distinct : ∀ i : Fin (j+k), i.val < j → V i ≠ U i)
    (xs : List (Move (j+k) p)) (trace : EveryStep (VisitStep j P U V) U xs)
    (done : ∀ i : Fin (j+k), i.val < j → run U xs i=V i) :
    xs.countP (fun m => m.2 != P) + j ≤ xs.length := by
  let disk (i : Fin j) : Fin (j+k) := ⟨i.val,by have := i.isLt; omega⟩
  let entry (i : Fin j) : Move (j+k) p := (disk i,P)
  have nd : ((List.finRange j).map entry).Nodup := by
    apply List.pairwise_map.mpr
    apply (Grosu.ranks_sorted j).imp
    intro i t lt eq
    exact (Nat.ne_of_lt lt) (congrArg (fun m : Move (j+k) p => m.1.val) eq)
  have count := Grosu.distinct_count _ (xs.filter (fun m => m.2 == P)) nd (by
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    apply List.mem_filter.mpr
    refine ⟨?_,by simp [entry]⟩
    apply Classical.byContradiction
    intro missing
    have idle := stationary_without_entry (disk i) i.isLt (off _) U xs rfl trace missing
    exact distinct _ i.isLt ((done _ i.isLt).symm.trans idle))
  simp only [List.length_map,List.length_finRange,←List.countP_eq_length_filter] at count
  have sum := List.length_eq_countP_add_countP (fun m : Move (j+k) p => m.2 == P) (l := xs)
  have flip : (fun m : Move (j+k) p => decide (¬(m.2 == P)=true)) = (fun m => m.2 != P) := by
    funext m; by_cases e : m.2=P <;> simp [e]
  rw [flip] at sum
  omega

/-- Level-independent saving against the actual prefix and suffix of
the retained disks. The visitors' prefix may itself use P. -/
theorem evacuation_saving {s j k : Nat} (P A X : Fin (s+2)) (ap : A ≠ P) (xp : X ≠ P)
    (room : j ≤ s) (pre : List (Move j (s+2))) (lp : LegalPath (fun _ => A) pre)
    (atCut : ∀ i, run (fun _ => A) pre i ≠ P)
    (U V : Board (j+k) (s+2)) (cutBoard : U=joinRanks (run (fun _ => A) pre) (fun _ => A))
    (off : ∀ i, U i ≠ P) (finalOff : ∀ i, i.val < j → V i ≠ P)
    (distinct : ∀ i, i.val < j → V i ≠ U i)
    (xs : List (Move (j+k) (s+2))) (legal : LegalPath U xs)
    (trace : EveryStep (VisitStep j P U V) U xs) (valid : Throughout (AtBoard j P U V) U xs)
    (done : ∀ i : Fin (j+k), i.val < j → run U xs i=V i)
    (ends : ∀ i, run U xs i ≠ P ∧ run U xs i ≠ A ∧ run U xs i ≠ X) :
    evacuationDistance (j+k) (omitPeg P A) (omitPeg P X)+j ≤ pre.length+xs.length := by
  have prep := compress_preparation P A ap room pre lp atCut
  have lower := evacuation P A X ap xp _ U V cutBoard prep off finalOff distinct xs legal trace valid ends
  have saved := saved_entries P U V off distinct xs trace done
  omega

end Hanoi.GuardedVisitors
