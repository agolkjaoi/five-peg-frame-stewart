import HanoiReplaySwitchRows

/-! Level eight. For a large number of shares only the observation
with an incomplete suffix is needed. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r g a t : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left y z : List (Move n 6)}

theorem Walk.initial (walk : Walk t g a 0) (positive : 1 ≤ t) (size : g+1 ≤ 2*(t+4)) :
    2*((2^t+1)*a + 2^(t+1)*g+3) ≤ 4*2^(t+1)*(t+4) ∧
    ¬PacketFits t g a 0 ((2^t+1)*a) := by
  cases a with
  | zero =>
    rw [Walk] at walk
    simp only [Nat.mul_zero]
    refine ⟨?_,walk.1⟩
    have le := Nat.mul_le_mul_left (2^(t+1)) size
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm _ 2] at le
    have pos : 3 ≤ 2^(t+1) := Nat.le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show 4*2^(t+1)*(t+4) = 2*(2*2^(t+1)*(t+4)) by
      rw [← Nat.mul_assoc,← Nat.mul_assoc]]
    omega
  | succ a =>
    obtain ⟨k,v,pay,_⟩ := walk
    have lb : (2^t+1)*(a+1) ≤ v := by
      rw [Nat.add_mul,Nat.one_mul]
      have rate : 2^(t+1)*(a+1) = 2*(2^t*(a+1)) := by
        rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      have le : a+1 ≤ 2^t*(a+1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      by_cases small : v < 2^(t+1)*(a+1)
      · have := pay.below small
        have := rise_linear t k (a+1+(2^(t+1)*(a+1)-v))
        omega
      omega
    have := pay.right
    refine ⟨by omega,?_⟩
    rintro ⟨j,sm,room,ok⟩
    exact pay.latest ⟨j,sm,room,by omega⟩

theorem Walk.eight_large (walk : Walk 4 g a 0) (big : 12 ≤ g) (cap : g ≤ 15) :
    (g=12 ∧ a ≤ 1) ∨ (g=13 ∧ a ≤ 3) ∨ (g=14 ∧ a ≤ 3) ∨ (g=15 ∧ a ≤ 1) := by
  obtain ⟨right,no⟩ := walk.initial (by decide) (by omega)
  simp only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at right
  have fits (room : 6+a ≤ g) : 17*a + 384 + (g-6) < 32*g + 34 := by
    apply Nat.lt_of_not_ge
    intro ok
    exact no ⟨6,by decide,room,by simp [limit]; omega⟩
  have five (room : 5+a ≤ g) : 17*a + 320 + (g-5) < 32*g + 26 := by
    apply Nat.lt_of_not_ge
    intro ok
    exact no ⟨5,by decide,room,by simp [limit]; omega⟩
  specialize five (by omega)
  specialize fits (by omega)
  omega

theorem level_eight_schedules : BoundedSchedules 4 := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  apply Classical.byContradiction
  intro fail
  have lower := rg.lower
  simp [Propagation.start] at lower
  have miss := loc.few_after o short (by decide) tight
  obtain ⟨y,z,hor⟩ := horizon miss
  have walk := (hor.landing xs).walk loc o short (by decide) (by omega) miss tight fail
  by_cases small : count (Shares c xs P r) ≤ 11
  · exact no_walk_eight walk (count_subset (fun _ h => h.1)) small
  have cap := rg.shares
  have size : count (Free c xs P r y)+count (Touched c xs P r y) =
      count (Shares c xs P r) := remove_size (fun _ h => h.1)
  apply fail
  rcases walk.eight_large (by omega) (by omega) with
    ⟨eq,h⟩|⟨eq,h⟩|⟨eq,h⟩|⟨eq,h⟩
  · exact hor.split_clear (u := 4) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [eq]; decide)
  · exact hor.split_clear (u := 5) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [eq]; decide)
  · exact hor.split_clear (u := 5) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [eq]; decide)
  · exact hor.split_clear (u := 6) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [eq]; decide)

theorem level_eight_price : Price 3 4 :=
  six_price (short_all 4) (schedules_of_remaining (by decide)
    (remaining_of_bounded (by decide) level_eight_schedules))

end Hanoi.Replay.Switch
