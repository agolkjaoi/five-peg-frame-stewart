import HanoiTowerClip

/-! Same-size proof in the Japanese reading guide, pages 6, 11 and 23.
Run `lake build HanoiTowerClip` then `lake env lean checks/CheckFiveDirect.lean`.
Only the supporting lines from qFive are needed on the lower-bound side.
The final argument does not invoke the existing five-peg exact theorems. -/

namespace Hanoi.Replay.Direct
open Essential Propagation

/-- One side of a minimum tower transfer gives an actual essential path.
No assumption on a proposed value of the essential distance is needed. -/
theorem witness (i n : Nat) :
    ∃ (c : Board n (i+3)) (ms : List (Move n (i+3))), LegalPath c ms ∧
      (∀ d, Visits ms d) ∧ 4 * ms.length + 1 ≤ distance i n + 2 * (i+3) := by
  obtain ⟨_,W,tower,half⟩ := tower_word_at_distance i n
  obtain ⟨_,⟨c,ms,legal,all,rfl⟩,_,save⟩ := tower_clip i tower
  rw [length_word] at save
  exact ⟨c,ms,legal,all,by omega⟩

/-- Choosing the supporting line at n. Division rounds the lower bound up. -/
theorem line (n : Nat) (hn : 4 ≤ n) :
    EssentialLowerBound n 5 ((frameFive n + 12) / 4) := by
  have start_eq : start 2 2 = 4 := by rw [startFive]; decide
  obtain ⟨t,e,rfl,room⟩ := General.cell_exists 2 n (start_eq.symm ▸ hn)
  rw [← costFive_eq _ _ (Nat.le_of_lt room)]
  exact qFive.lower t e

/-- F + 9 ≤ 4 · length ≤ H + 9 ≤ F + 9, all at the original n. -/
theorem same_n (n : Nat) (hn : 4 ≤ n) :
    distance 2 n = frameFive n ∧
    (∃ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms ∧
      (∀ i, Visits ms i) ∧ 4 * ms.length = frameFive n + 9) ∧
    (∀ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms →
      (∀ i, Visits ms i) → frameFive n + 9 ≤ 4 * ms.length) := by
  have hi := (distance_spec 2 n).2 _ (frameFive_transfer n)
  obtain ⟨c,ms,legal,all,clip⟩ := witness 2 n
  have lo := line n hn c ms legal all
  refine ⟨by omega, ⟨c,ms,legal,all,by omega⟩, ?_⟩
  intro a xs ok live
  have := line n hn a xs ok live
  omega

theorem tower (n : Nat) : distance 2 n = frameFive n := by
  by_cases hn : 4 ≤ n
  · exact (same_n n hn).1
  obtain ⟨l,e,eq,h,dist⟩ := optimal_through_pairs 2 n
    (Nat.le_trans (show n ≤ 3 by omega) (by decide))
  exact dist.trans ((costFive_eq l e h).trans (congrArg frameFive eq.symm))

/-- The very first doubling after the pair count already proves this example. -/
theorem twenty_seven : EssentialLowerBound 27 5 58 ∧ distance 2 27 = 223 := by
  have bound : EssentialLowerBound 27 5 58 := by
    intro c ms legal all
    have pay : 4 * 27 ≤ ms.length + 50 := qFive.support 1 c ms legal all
    omega
  have lo := same_size 2 bound
  have hi := (distance_spec 2 27).2 _ (frameFive_transfer 27)
  rw [show frameFive 27 = 223 from FrameLevels.five_level 4 7 (by decide)] at hi
  exact ⟨bound,by omega⟩

#print axioms same_n
#print axioms tower
#print axioms twenty_seven
end Hanoi.Replay.Direct
