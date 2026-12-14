import HanoiTowerClip

/-! Weight four at a common peg. The geometric construction of certificates
from the conditions on the two arms is in the manuscript. The conclusions below have no
hypothesis of Frame--Stewart optimality. -/
namespace Hanoi.Replay.Center
open Essential FrameLevels Propagation

variable {p n : Nat}

theorem tower_four {a : Fin p} {W : Word p} (tw : Tower n a W) :
    4*n + 1 ≤ W.length + p*p := by
  match p with
  | 0 => exact Fin.elim0 a
  | 1 =>
    obtain ⟨xs,leg,all,_⟩ := tw
    cases xs with
    | nil =>
      have : n = 0 := by
        by_cases ne : n = 0
        · exact ne
        obtain ⟨_,mem,_⟩ := all ⟨0,by omega⟩
        simp at mem
      omega
    | cons m ms => exact False.elim (leg.1.1 (by apply Fin.ext; omega))
  | 2 =>
    obtain ⟨xs,leg,all,sub⟩ := tw
    have h : Plays n (word (fun _ => a) xs) := ⟨_,_,leg,all,rfl⟩
    have := two_size h
    have size := h.size
    have := sub.length_le
    omega
  | i+3 =>
    obtain ⟨V,⟨c,xs,leg,all,rfl⟩,_,pay⟩ := tower_clip i tw
    have lower := Grosu.twice_minus_pairs n (i+2) c xs leg all
    have dist := same_size i (Grosu.twice_minus_pairs n (i+2))
    have tri := twice_tri (i+2)
    rw [length_word] at pay
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at tri ⊢
    omega

/-- All disks move on both arms. Exactly d make two moves on arm B. -/
theorem both {d L : Nat} (hp : 1 ≤ p) (singles : n+1 ≤ p+d)
    (double : d+1 ≤ p) (paid : 2*n+d ≤ L) : 4*n+1 ≤ L+p*p := by
  cases p with
  | zero => omega
  | succ p =>
    have : p ≤ p*p := by
      by_cases z : p = 0
      · omega
      simpa using Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

/-- Of the h larger off-peg disks, e have empty sites at the checkpoint.
Extend the tower preparation by e bottom moves. Each other site incurs a
later departure by a retained disk, separate from the 3h outside moves. -/
theorem outside {e h T L : Nat} {a : Fin p} {W : Word p}
    (tw : Tower (n+e) a W) (extension : W.length ≤ T+e)
    (paid : T+3*h+(h-e) ≤ L) : 4*(n+h)+1+2*e ≤ L+p*p := by
  have := tower_four tw
  omega

/-- The d small double movers on B lock d pegs for the upper tower
on A. Only the remaining q pegs are used by the tower certificate. -/
theorem blocked {m d q L e h T : Nat} {a : Fin q} {W : Word q}
    (tw : Tower (n+e) a W) (extension : W.length ≤ T+e)
    (pos : 1 ≤ d) (singles : m+1 ≤ q+d+d)
    (cost : T+3*h+(h-e)+2*m+d ≤ L) :
    4*(m+n+h)+1+2*e ≤ L+(q+d)*(q+d) := by
  have bound := outside (h:=h) tw extension (Nat.le_refl _)
  have room := a.isLt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le pos
  have exact_gap : q*q + 2*q + 3*j + 1 ≤ (q+(1+j))*(q+(1+j)) := by
    have prod := Nat.mul_le_mul_right j (show 1 ≤ q by omega)
    have prod' := Nat.mul_le_mul_left j (show 1 ≤ q by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at prod prod' ⊢
    omega
  omega

/-- There are m small disks, b occupied targets and s moves already
spent in the forward direction. The rebuilt prefix costs at most 2m-b. -/
theorem rebuilt {m b s suffix L e h : Nat} {a : Fin p} {W : Word p}
    (tw : Tower (m+n+e) a W) (occupancy : m ≤ b+s)
    (rebuild : W.length+b ≤ 2*m+suffix+e)
    (paid : m+s+suffix+3*h+(h-e) ≤ L) : 4*(m+n+h)+1+2*e ≤ L+p*p := by
  exact outside tw (by omega) paid

end Hanoi.Replay.Center
