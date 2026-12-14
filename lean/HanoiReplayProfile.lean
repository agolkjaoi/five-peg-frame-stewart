import HanoiReplaySlopes

/-! Propagation of a whole function of the ordinary rank. The update
mixes the old function and a translated true tower distance with
equal weight. It needs no equality between distances and split costs. -/
namespace Hanoi.Replay.Tail
open Essential GrosuCut Propagation

variable {i n a m p z e : Nat} {f : Nat → Nat}

/-- f / m is a lower-bound profile for twice the cost plus one. -/
def SplitBound (i m : Nat) (f : Nat → Nat) : Prop :=
  ∀ x y, f (x+y) ≤ 2*f x + m*distance i y

noncomputable def mix (i m e : Nat) (f : Nat → Nat) (x : Nat) :=
  f x + m*distance (i+1) (x+e)

theorem translated_split (i e : Nat) :
    SplitBound i 1 (fun x => distance (i+1) (x+e)) := by
  intro x y
  simp only [Nat.one_mul]
  rw [show x+y+e=x+e+y by omega]
  exact (distance_spec _ _).2 _ (split_transfer (p := i+3) (by omega)
    (distance_spec (i+1) (x+e)).1 (distance_spec i y).1)

theorem SplitBound.mix_next (h : SplitBound i m f) (e : Nat) :
    SplitBound i (2*m) (mix i m e f) := by
  intro x y
  have lo := h x y
  have hi := Nat.mul_le_mul_left m (translated_split i e x y)
  simp only [Nat.one_mul,Nat.mul_add,Nat.mul_left_comm m 2] at hi
  unfold mix
  rw [Nat.mul_assoc 2 m]
  omega

def Paid (f : Nat → Nat) (m x p z : Nat) : Prop :=
  f x + 2*(m*z) ≤ 2*(m*p) + m

private theorem mix_rank {r D X : Nat}
    (h : SplitBound i m f) (er : e ≤ r) (rn : r ≤ n)
    (prev : Paid f m (r-e) (p+D) z)
    (gate : distance (i+1) n + distance i (n-r) + 4*D ≤ 4*X) :
    Paid (mix i m e f) (2*m) (n-e) (p+X) z := by
  have lift := h (r-e) (n-r)
  rw [show r-e+(n-r) = n-e by omega] at lift
  have paid := Nat.mul_le_mul_left m gate
  unfold Paid at prev ⊢
  unfold mix
  rw [show n-e+e=n by omega]
  simp only [Nat.mul_add,Nat.mul_assoc 2 m,Nat.mul_left_comm m 4] at prev paid ⊢
  omega

/-- e is the number of already included shares. The previous profile
is available both at the current rank and before each first departure.
The tail ys may complete low-rank activity after the bottom leaves. -/
theorem gate_profile {c : Board n (i+4)} {P X : Fin (i+4)} {lastDisk : Fin n}
    {xs ys : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ lastDisk.val) (last : lastDisk.val+1 = n)
    (base : ∀ j, a ≤ j.val → c j = P)
    (full : LegalPath c ((xs++[(lastDisk,X)])++ys)) (idle : ¬Visits xs lastDisk)
    (loAll : Covers a ((xs++[(lastDisk,X)])++ys))
    (sharp : Sharp (i+1) n)
    (h : SplitBound i m f) (ea : e ≤ a)
    (now : Paid f m (a-e) p z)
    (later : ∀ d : Fin n, a ≤ d.val → d < lastDisk →
      ∀ us D vs, xs = us ++ (d,D)::vs → ¬Visits us d →
      Paid f m (d.val+1-e) (p+us.length) z) :
    Paid (mix i m e f) (2*m) (n-e) (p+(xs.length+ys.length)) z := by
  rcases gate_step pos lt last base full idle loAll sharp with ready |
    ⟨d,ge,small,us,D,vs,cut,fixed,bound⟩
  · exact mix_rank (D := 0) h ea (by omega) now (by omega)
  · exact mix_rank h (show e ≤ d.val+1 by omega) (by omega)
      (later d ge small us D vs cut fixed) (by omega)

/-- The common estimate is the smaller of the new departure bound
and the old prefix bound plus the interval length. The two terms are
written with common denominator 2*m. The cost w is separate from
the gate estimate and d is the lower bound for the full duration. -/
noncomputable def advance (i m e d w : Nat) (f : Nat → Nat) (x : Nat) :=
  min (mix i m e f x + 4*(m*w)) (2*f x + 4*(m*d))

theorem SplitBound.advance_next (h : SplitBound i m f) (e d w : Nat) :
    SplitBound i (2*m) (advance i m e d w f) := by
  intro x y
  have l := h.mix_next e x y
  have r := h x y
  rw [Nat.mul_assoc 2 m] at l ⊢
  unfold advance
  omega

theorem advance_paid {x d w t : Nat}
    (cases : (∃ u, Paid (mix i m e f) (2*m) x u z ∧ u+w ≤ t) ∨
             (∃ u, Paid f m x u z ∧ u+d ≤ t)) :
    Paid (advance i m e d w f) (2*m) x t z := by
  unfold Paid at cases ⊢
  unfold advance
  simp only [Nat.mul_assoc 2 m] at cases ⊢
  rcases cases with ⟨u,h,le⟩ | ⟨u,h,le⟩
  · have up := Nat.mul_le_mul_left m le
    rw [Nat.mul_add] at up
    omega
  · have up := Nat.mul_le_mul_left m le
    rw [Nat.mul_add] at up
    omega

end Hanoi.Replay.Tail
