import HanoiReplayFiveExact

/-! Four successive clearings. Put four additional disks underneath
the original board on peg 0. Move them in order to 4, 3, 2 and 1. -/
namespace Hanoi.Replay
open Essential

variable {n s t u : Nat} {a b c d : Board n 5}

private theorem acrossThree (x : Reach a b s) (y : Reach b c t) (z : Reach c d u)
    (all : ∀ i, a i = b i → b i = c i → c i = d i → False)
    {m : Nat} (lower : EssentialLowerBound n 5 m) : m ≤ s+t+u := by
  obtain ⟨xs,lx,ex,hx⟩ := x
  obtain ⟨ys,ly,ey,hy⟩ := y
  obtain ⟨zs,lz,ez,hz⟩ := z
  have leg : LegalPath a (xs++ys++zs) := by
    rw [legalPath_append,legalPath_append,run_append,ex,ey]
    exact ⟨⟨lx,ly⟩,lz⟩
  have active (i : Fin n) : Visits (xs++ys++zs) i := by
    apply Classical.byContradiction
    intro no
    rw [visits_append,visits_append] at no
    apply all i
    · rw [← ex]; exact (run_stationary _ _ _ (fun m hm h => no (.inl (.inl ⟨m,hm,h⟩)))).symm
    · rw [← ey]; exact (run_stationary _ _ _ (fun m hm h => no (.inl (.inr ⟨m,hm,h⟩)))).symm
    · rw [← ez]; exact (run_stationary _ _ _ (fun m hm h => no (.inr ⟨m,hm,h⟩))).symm
  have := lower _ _ leg active
  simp only [List.length_append] at this
  omega

private theorem carry (h : Reach a b s) (v : Board 4 5) :
    Reach (stack a v) (stack b v) s := by
  have eq (w : Board n 5) : stack w v = joinRanks w v := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [joinRanks]
    | right i =>
      simp [joinRanks,Nat.not_lt_of_ge (Nat.le_add_right n i.val)]
      congr 1; apply Fin.ext; simp; omega
  rw [eq,eq]; exact h.above_fixed v

def EmptyPair (a : Board n 5) (q : Fin 5) := ∀ i, a i ≠ 0 ∧ a i ≠ q

private theorem sendBase {q : Fin 5} (h : EmptyPair a q) (v : Board 4 5) (i : Fin 4)
    (src : v i = 0) (leg : Legal v (i,q)) :
    Reach (stack a v) (stack a (place v i q)) 1 := by
  refine ⟨[(Fin.natAdd n i,q)],⟨(legal_right ..).mpr ⟨leg,?_⟩,trivial⟩,?_,by simp⟩
  · rw [src]; exact h
  · simp [run,place_right]

/-- The path may use any peg between the observations. Its three
segments can have length zero and both endpoints are free. -/
theorem five_successive (x : Reach a b s) (y : Reach b c t) (z : Reach c d u)
    (a4 : EmptyPair a 4) (b3 : EmptyPair b 3) (c2 : EmptyPair c 2) (d1 : EmptyPair d 1) :
    frameFive (n+4) ≤ 4*(s+t+u)+7 := by
  let v : Board 4 5 := fun _ => 0
  let w := place v 0 4
  let r := place w 1 3
  let q := place r 2 2
  let p := place q 3 1
  have m4 := sendBase a4 v 0 rfl (by unfold Legal v; decide)
  have m3 := sendBase b3 w 1 rfl (by unfold Legal w v; decide)
  have m2 := sendBase c2 r 2 rfl (by unfold Legal r w v; decide)
  have m1 := sendBase d1 q 3 rfl (by unfold Legal q r w v; decide)
  have all (i) : stack a v i = stack b w i → stack b w i = stack c r i →
      stack c r i = stack d p i → False := by
    induction i using Fin.addCases with
    | left i =>
      simp only [stack_left]
      have := a4 i
      have := b3 i
      have := c2 i
      have := d1 i
      omega
    | right i =>
      simp only [stack_right]
      have diff : ∀ j, v j ≠ p j := by unfold p q r w v; decide
      exact fun e f g => diff i (e.trans (f.trans g))
  obtain ⟨lo,_,div⟩ := five_grosu (n+4) (by omega)
  have cost := acrossThree (m4.trans (carry x w)) (m3.trans (carry y r))
    ((m2.trans (carry z q)).trans m1) all lo
  omega

end Hanoi.Replay
