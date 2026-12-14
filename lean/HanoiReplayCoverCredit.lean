import HanoiReplayCovers

/-! A request interval already gives enough activity to clip the high
tower even when its missing peg is occupied by a low disk. -/
namespace Hanoi.Replay.Tail
open Essential GrosuCut Propagation

variable {n p i a U : Nat}

/-- Visiting a board with every disk off P and covering the other pegs
forces full activity. No ordering of the observations is required. -/
theorem cover_active {c : Board n p} {P : Fin p} {xs : List (Move n p)}
    (cover : ∀ Q, Q ≠ P → ∃ us vs, xs = us++vs ∧ ∀ j, run c us j ≠ Q)
    (peak : ∃ us vs, xs = us++vs ∧ ∀ j, run c us j ≠ P) :
    ∀ j, Visits xs j := by
  intro j
  by_cases eq : c j = P
  · obtain ⟨us,vs,rfl,clear⟩ := peak
    exact Classical.byContradiction (fun no => clear j
      ((run_stationary _ j us (fun t h e => no ⟨t,List.mem_append_left _ h,e⟩)).trans eq))
  obtain ⟨us,vs,rfl,clear⟩ := cover (c j) eq
  exact Classical.byContradiction (fun no => clear j
    (run_stationary _ j us (fun t h e => no ⟨t,List.mem_append_left _ h,e⟩)))

/-- The word starts at the *start* of a complete interval. The ranks
at and above a wait until it ends. The numerical reserve is a bound
on a difference of distances, with no gathering cost. -/
theorem cover_descent {c : Board n (i+4)} {P : Fin (i+4)}
    {pre : List (Move n (i+4))}
    (pos : 0 < a) (base : ∀ j, a ≤ j.val → c j = P)
    (waiting : ∀ j, a ≤ j.val → ¬Visits pre j)
    (cover : ∀ Q, Q ≠ P → ∃ us vs, pre = us++vs ∧ ∀ j, run c us j ≠ Q)
    (reserve : ∀ j : Fin n, a ≤ j.val →
      distance (i+1) (j.val+1) ≤ 2*U+1 ∨
      Sharp (i+1) (j.val+1) ∧
        distance (i+1) (j.val+1) ≤ distance i (j.val+1-a)+4*U+2)
    (m : Fin n) (ge : a ≤ m.val) (xs : List (Move n (i+4))) (X : Fin (i+4))
    (leg : LegalPath c ((pre++xs)++[(m,X)])) (idle : ¬Visits (pre++xs) m) :
    distance (i+1) (m.val+1) ≤ 2*(pre.length+xs.length)+1+2*U := by
  generalize he : m.val = z
  induction z using Nat.strongRecOn generalizing m xs X with
  | ind z ih =>
    rw [← he]
    rcases reserve m ge with paid | ⟨sharp,diff⟩
    · omega
    have lo : Covers a (pre++xs) := by
      intro j low
      apply Classical.byContradiction
      intro no
      have start : c j ≠ P := by
        have step := ((legalPath_append ..).mp leg).2
        have last := (step.1.2 j (by change j < m; omega)).1
        have e := run_stationary c j (pre++xs) (fun t h e => no ⟨t,h,e⟩)
        have f := run_stationary c m (pre++xs) (fun t h e => idle ⟨t,h,e⟩)
        exact fun on => last ((e.trans on).trans (f.trans (base m ge)).symm)
      obtain ⟨us,vs,rfl,clear⟩ := cover (c j) start
      exact clear j (run_stationary _ j us
        (fun t h e => no ⟨t,List.mem_append_left _ (List.mem_append_left _ h),e⟩))
    have step := at_rank_credit (U := U) pos ge base leg idle sharp
    refine (fun credit => ?_) (step ?_)
    · rcases credit with paid | ⟨_,more⟩
      · rw [List.length_append] at paid
        exact paid
      have pay := more lo
      rw [List.length_append] at pay
      omega
    · intro d da dm us D vs eq fixed
      have le : pre.length ≤ us.length := by
        apply Classical.byContradiction
        intro h
        have split := congrArg (fun ss => ss[us.length]?) eq
        dsimp only at split
        rw [List.getElem?_append_left (by omega : us.length < pre.length),List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self,List.getElem?_cons_zero] at split
        exact waiting d da ⟨_,List.mem_of_getElem? split,rfl⟩
      obtain ⟨ys,rfl⟩ : ∃ ys, us = pre++ys := by
        refine ⟨us.drop pre.length,?_⟩
        have e := congrArg (List.take pre.length) eq
        rw [List.take_left,List.take_append_of_le_length le] at e
        exact (congrArg (fun w => w ++ us.drop pre.length) e |>.trans (List.take_append_drop ..)).symm
      have step : LegalPath c ((pre++ys)++[(d,D)]) := by
        rw [eq] at leg
        exact ((legalPath_append _ _ (vs++[(m,X)])).mp (by simpa using leg)).1
      rw [List.length_append]
      exact ih d.val (by omega) d da ys D step fixed rfl

end Hanoi.Replay.Tail

namespace Hanoi.Replay.General
open Essential Propagation

theorem credit_knot : start 3 (5+4) = 495 := by
  have h := SixCutoff.start_six 9
  rw [FrameLevels.tet_formula] at h
  change start 3 9 = _
  omega

theorem credit_constant : K 3 5 = 15293 := by
  have h := exact_constant 3 5
  have s := SixCutoff.start_six 8
  have b := SixCutoff.base_six 7
  rw [FrameLevels.tet_formula] at s b
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reducePow] at s b
  change 4*K 3 5 + base 3 8 + 2*3+5 = 2^8*start 3 8 at h
  omega

/-- The two remaining premises refer to sizes on one finite interval
and prices from index 5 on. No lower replay price is assumed. -/
theorem six_from_credit
    (prices : ∀ t, 5 ≤ t → Price 3 t)
    (finite : ∀ m, 243 ≤ m → m ≤ 495 → ∀ W : Word 6, Plays m W →
      2^6*m ≤ W.length + 15293)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  refine fs_of_tail_lines (i := 2) (t₀ := 5) (support_from_tail prices ?_) n
  intro m hm W play
  rw [credit_knot] at hm
  rw [credit_constant]
  by_cases lo : 243 ≤ m
  · exact finite m lo hm W play
  have := play.size
  change 2^6*m ≤ _
  omega

end Hanoi.Replay.General
