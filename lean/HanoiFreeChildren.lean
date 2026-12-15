import HanoiFreeNormalize

/-! Exhaust the choices for the next disk. The consumed slots are
stored in reverse order. The final child may therefore be tested in
reverse, without copying the accumulated suffix. -/
namespace Hanoi.FreeSlots

abbrev Test := Slots → Bool
abbrev More := Slots → Peg → Slots → Bool

def every (f : Peg → Bool) := (List.finRange 5).all f

theorem every_of {f : Peg → Bool} (h : every f = true) (i : Peg) : f i = true :=
  List.all_eq_true.mp h _ (Replay.rank_mem i)

def choices (last : Test) (more : More) : More
  | [], _, R => last R
  | a::A, x, R =>
    let S := push (without a x) R
    choices last more A x S &&
      (!a.testBit x.val || every (fun y =>
        !(a.testBit y.val && x != y) || more (a::A) y S))

def further (test : Test) : Nat → More
  | 0 => choices test (fun _ _ _ => true)
  | i+1 => choices test (further test i)

def children (test : Test) (A : Slots) :=
  every (fun x => choices (fun _ => true) (further test 2) A x [])

variable {A B R : Slots} {k n r : Nat} {x : Peg} {test : Test}

/-- A predicate which accepts only states with at most n active disks. -/
def Safe (test : Test) (n : Nat) := ∀ A, test A = true → Bound A n

theorem prefix_push (a : Nat) (B R : Slots) :
    Subsumed ((a::B).reverse++R) (B.reverse++push a R) := by
  rw [List.reverse_cons,List.append_assoc]
  exact (Subsumed.refl _).append (push_sound _ _)

theorem choices_bound {last : Test} {more : More} {lo hi : Nat}
    (stop : lo = 0 → Safe last n)
    (act : ∀ A x R k B, k < hi → Cut x A k B → more A x R = true →
      Bound (B.reverse++R) n)
    (cut : Cut x A k B) (l : lo ≤ k) (u : k ≤ hi) (small : lo ≤ 1)
    (check : choices last more A x R = true) :
    Bound (B.reverse++R) n := by
  induction cut generalizing R with
  | nil =>
    exact stop (by omega) R check
  | @next x a A k B c ih =>
    rw [choices,Bool.and_eq_true] at check
    intro m h
    exact ih l u check.1 ((prefix_push _ _ _).feasible h)
  | @step x z a A k B src dst ne c ih =>
    rw [choices,Bool.and_eq_true] at check
    unfold Has at src dst
    have all := check.2
    simp only [src,Bool.not_true,Bool.false_or] at all
    have child := every_of all z
    have diff : (x != z) = true := bne_iff_ne.mpr ne
    simp only [dst,diff,Bool.true_and,Bool.not_true,Bool.false_or] at child
    intro m h
    exact act _ _ _ _ _ (by omega) c child ((prefix_push _ _ _).feasible h)


theorem further_bound (safe : Safe test n) (cut : Cut x A k B)
    (le : k ≤ r) (check : further test r A x R = true) :
    Bound (B.reverse++R) n := by
  induction r generalizing A k B x R with
  | zero =>
    rw [further] at check
    exact choices_bound (lo := 0) (fun _ => safe)
      (fun _ _ _ _ _ h => by omega) cut (by omega) le (by omega) check
  | succ r ih =>
    rw [further] at check
    exact choices_bound (lo := 0) (fun _ => safe)
      (fun _ _ _ _ _ h c ch => ih c (by omega) ch) cut (by omega) le (by omega) check

theorem children_bound (safe : Safe test n) (pass : children test A = true) :
    Bound A (n+1) := by
  intro m live
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨x,k,B,pos,cap,c,h⟩ := live.child
    have upper : Bound (B.reverse++[]) n := choices_bound (n := n) (lo := 1) (hi := 3) (fun h => by omega)
      (fun _ _ _ _ _ lt cut ch => further_bound safe cut (by omega) ch)
      c pos cap (by omega) (every_of pass x)
    rw [List.append_nil] at upper
    exact Nat.succ_le_succ (upper h.flip)

theorem children_safe (safe : Safe test n) : Safe (children test) (n+1) :=
  fun _ pass => children_bound safe pass

end Hanoi.FreeSlots
