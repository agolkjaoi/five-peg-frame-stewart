import HanoiReplaySelect

/-! Nested time windows for replay. The starting board may use a different
observation time for every rank. No assumption on the peg count. -/
namespace Hanoi.Replay.Nested
open Essential

variable {n p : Nat}

structure Windows (n : Nat) where
  lo : Fin n → Nat
  hi : Fin n → Nat
  left : ∀ i j, i < j → lo i ≤ lo j
  right : ∀ i j, i < j → hi j ≤ hi i

/-- Retain moves whose zero-based index belongs to the disk's window. -/
def keep (w : Windows n) (t : Nat) : List (Move n p) → List (Move n p)
  | [] => []
  | a :: xs =>
    let ys := keep w (t+1) xs
    if w.lo a.1 ≤ t ∧ t < w.hi a.1 then a :: ys else ys

/-- Disks whose window has ended no longer constrain any retained larger move. -/
def Aligned (w : Windows n) (t : Nat) (c d : Board n p) (xs : List (Move n p)) : Prop :=
  ∀ i, t < w.hi i → d i = run c (xs.take (w.lo i - t)) i

theorem advance (w : Windows n) (t : Nat) (c d : Board n p)
    (a : Move n p) (xs : List (Move n p)) (h : Aligned w t c d (a::xs)) :
    Aligned w (t+1) (place c a.1 a.2)
      (if w.lo a.1 ≤ t ∧ t < w.hi a.1 then place d a.1 a.2 else d) xs := by
  intro i later
  have old := h i (by omega)
  by_cases began : w.lo i ≤ t
  · have eq : d i = c i := by simpa [Nat.sub_eq_zero_of_le began,run] using old
    rw [Nat.sub_eq_zero_of_le (show w.lo i ≤ t+1 by omega)]
    by_cases same : i = a.1
    · subst i
      simp [began, show t < w.hi a.1 by omega, run, place]
    · split <;> simp [run,place,same,eq]
  · have eq : w.lo i - t = (w.lo i - (t+1)) + 1 := by omega
    rw [eq,List.take_succ_cons] at old
    change d i = run (place c a.1 a.2) (xs.take (w.lo i - (t+1))) i at old
    split
    · next ha =>
        have ne : i ≠ a.1 := by intro e; subst i; omega
        simpa [place,ne] using old
    · exact old

theorem trace (w : Windows n) (t : Nat) (c d : Board n p)
    (xs : List (Move n p)) (leg : LegalPath c xs) (h : Aligned w t c d xs) :
    LegalPath d (keep w t xs) ∧ (word d (keep w t xs)).Sublist (word c xs) := by
  induction xs generalizing t c d with
  | nil => exact ⟨trivial,List.Sublist.slnil⟩
  | cons a xs ih =>
    have tail := advance w t c d a xs h
    by_cases inside : w.lo a.1 ≤ t ∧ t < w.hi a.1
    · rw [if_pos inside] at tail
      have eq : d a.1 = c a.1 := by
        simpa [Nat.sub_eq_zero_of_le inside.1,run] using h a.1 inside.2
      have legal : Legal d a := by
        refine ⟨by rw [eq]; exact leg.1.1, ?_⟩
        intro i smaller
        have start := Nat.le_trans (w.left i _ smaller) inside.1
        have pos : d i = c i := by
          simpa [Nat.sub_eq_zero_of_le start,run] using
            h i (Nat.lt_of_lt_of_le inside.2 (w.right i _ smaller))
        rw [pos,eq]
        exact leg.1.2 i smaller
      obtain ⟨ok,sub⟩ := ih _ _ _ leg.2 tail
      simp only [keep,if_pos inside,word,eq]
      exact ⟨⟨legal,ok⟩,sub.cons₂ _⟩
    · rw [if_neg inside] at tail
      obtain ⟨ok,sub⟩ := ih _ _ _ leg.2 tail
      simp only [keep,if_neg inside,word]
      exact ⟨ok,sub.cons _⟩

def initial (w : Windows n) (c : Board n p) (xs : List (Move n p)) : Board n p :=
  fun i => run c (xs.take (w.lo i)) i

theorem replay (w : Windows n) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) :
    Plays (count (Visits (keep w 0 xs))) (word (initial w c xs) (keep w 0 xs)) ∧
      (word (initial w c xs) (keep w 0 xs)).Sublist (word c xs) := by
  obtain ⟨ok,sub⟩ := trace w 0 c (initial w c xs) xs leg (fun _ _ => rfl)
  exact ⟨active _ _ ok,sub⟩

theorem score (w : Windows n) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (μ L D : Nat)
    (cost : L + (keep w 0 xs).length ≤ xs.length + μ * count (Visits (keep w 0 xs)) + D) :
    Score μ (word c xs) L D := by
  obtain ⟨play,sub⟩ := replay w c xs leg
  exact ⟨_,_,play,sub,by simpa only [length_word] using cost⟩

end Hanoi.Replay.Nested
