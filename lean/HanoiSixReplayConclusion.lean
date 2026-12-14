import HanoiReplaySix
import HanoiReplayBand

/-! Conditional six-peg conclusions. The only capacity test is on five
pegs. The positive-index replay prices are separate manuscript inputs. -/
namespace Hanoi.Replay.General
open Essential Propagation

theorem six_lines_of_positive
    (cap : SlotCapacity.FiveCap)
    (prices : ∀ t, 1 ≤ t → Price 3 t) :
    ∀ t, Support 6 (2^(t+1)) (K 3 t) := by
  intro t
  induction t with
  | zero => exact line 3 0 (by intros; omega)
  | succ t ih =>
    by_cases zero : t = 0
    · subst t
      rw [first_constant]
      intro c xs leg all
      have low := EssentialShadows.line_of_weight (a := 4) (K := 85)
        (EssentialShadows.fourth_weight_of_cap 1 cap) _ c xs leg all
      change 4*_ ≤ xs.length + 85
      omega
    rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro c xs leg all
    exact ih.double (by decide) (prices t (by omega)) c xs leg all

theorem six_essential_of_positive
    (cap : SlotCapacity.FiveCap)
    (prices : ∀ t, 1 ≤ t → Price 3 t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f := by
  obtain ⟨f,path,up⟩ := essential_frame_upper 3 (t+1) e room
  have lower : EssentialLowerBound (start 3 (t+3)+e) 6
      ((cost 3 (t+3) e + 14)/4) := by
    intro c xs leg all
    have h := six_lines_of_positive cap prices t c xs leg all
    have eq := exact_constant 3 t
    rw [Nat.mul_add] at h
    rw [scale] at eq
    rw [cost,scale]
    omega
  have := path.lower_le (⟨0,by omega⟩ : Fin 6) lower
  change 4*f+1 ≤ cost 3 (t+3) e + 12 at up
  have eq : f = (cost 3 (t+3) e + 14)/4 := by omega
  exact ⟨f,path,by omega,eq.symm ▸ lower⟩

theorem six_fs_of_positive
    (cap : SlotCapacity.FiveCap)
    (prices : ∀ t, 1 ≤ t → Price 3 t)
    (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  fs_of_tail_lines (i := 2) (t₀ := 0)
    (fun t _ => six_lines_of_positive cap prices t) n

end Hanoi.Replay.General
