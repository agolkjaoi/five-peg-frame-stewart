import HanoiIntervalBound
import HanoiLanding
import HanoiFrameLevels

/-! Integer reciprocal charges for the actual early post-landing intervals.
The time coordinate counts only moves of the small disks. -/
namespace Hanoi.IntervalBound

theorem coordinates (u : Nat) : ∃ v k, tri v+k=u ∧ k ≤ v ∧ v ≤ u := by
  induction u with
  | zero => exact ⟨0,0,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ u ih =>
    obtain ⟨v,k,eq,le,small⟩ := ih
    by_cases last : k = v
    · exact ⟨v+1,0,by rw [tri_succ]; omega,by omega,by omega⟩
    · exact ⟨v,k+1,by omega,by omega,by omega⟩

private theorem common_multiple (f : Nat → Nat) (pos : ∀ j, 0 < f j) (n : Nat) :
    ∃ q, 0 < q ∧ ∀ j, j < n → f j ∣ q := by
  induction n with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨q,hq,all⟩ := ih
    refine ⟨q*f n,Nat.mul_pos hq (pos n),?_⟩
    intro j hj
    by_cases h : j=n
    · subst j; exact Nat.dvd_mul_left ..
    · exact Nat.dvd_trans (all j (by omega)) (Nat.dvd_mul_right ..)

theorem common_distances (levels : Nat) :
    ∃ q, 0 < q ∧ ∀ v k, v < levels → k ≤ v → distanceFormula v k ∣ q := by
  induction levels with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨old,pos,prior⟩ := ih
    obtain ⟨row,hrow,all⟩ := common_multiple (distanceFormula n) (fun k => by unfold distanceFormula; omega) (n+1)
    refine ⟨old*row,Nat.mul_pos pos hrow,?_⟩
    intro v k hv hk
    by_cases eq : v=n
    · subst v; exact Nat.dvd_trans (all k (by omega)) (Nat.dvd_mul_left ..)
    · exact Nat.dvd_trans (prior v k (by omega) hk) (Nat.dvd_mul_right ..)

private theorem sum_mono {f h : Nat → Nat} (a len : Nat) (mono : ∀ j, f j ≤ h j) :
    sumFrom f a len ≤ sumFrom h a len := by
  induction len generalizing a with
  | zero => exact Nat.le_refl _
  | succ len ih => exact Nat.add_le_add (mono a) (ih (a+1))

private theorem sum_gain {f h : Nat → Nat} (a len j extra : Nat)
    (mono : ∀ i, f i ≤ h i) (lo : a ≤ j) (hi : j < a+len) (gain : f j + extra ≤ h j) :
    sumFrom f a len + extra ≤ sumFrom h a len := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [sumFrom]
    by_cases eq : j=a
    · subst j; have := sum_mono (a+1) len mono; omega
    · have := ih (a+1) (by omega) (by omega); have := mono a; omega

/-- The number of units already available in the bin for u at time i.
As i increases, this rises by one exactly when D ≤ i+u*s < D+s.
Every bin has capacity s, including bins truncated at time zero. -/
private def filled (D s u i : Nat) := min s (i + u*s - D)

def credit (D s q i v k : Nat) :=
  filled D s (tri v+k) i * (q / distanceFormula v k)

def potential (D s q start levels i : Nat) :=
  sumFrom (block (credit D s q i) start) 0 levels

private theorem credit_mono {D s q i j : Nat} (le : i ≤ j) (v k : Nat) :
    credit D s q i v k ≤ credit D s q j v k := by
  unfold credit
  apply Nat.mul_le_mul_right
  unfold filled; omega

theorem potential_mono {D s q start levels i j : Nat} (le : i ≤ j) :
    potential D s q start levels i ≤ potential D s q start levels j := by
  apply sum_mono
  intro v
  apply sum_mono
  intro k
  split
  · exact credit_mono le v k
  · exact Nat.le_refl _

private theorem potential_step {D s q start levels i u v k : Nat}
    (coord : tri v+k = u) (range : start ≤ u) (blockIn : v < levels) (slot : k ≤ v)
    (covers : D ≤ i+u*s ∧ i+u*s < D+s) :
    potential D s q start levels i + q / distanceFormula v k ≤ potential D s q start levels (i+1) := by
  have rowMono (w : Nat) : block (credit D s q i) start w ≤ block (credit D s q (i+1)) start w := by
    apply sum_mono
    intro j
    split
    · exact credit_mono (Nat.le_succ i) w j
    · exact Nat.le_refl _
  apply sum_gain 0 levels v _ rowMono (Nat.zero_le _) (by omega)
  apply sum_gain 0 (v+1) k _ (fun j => by split; exact credit_mono (Nat.le_succ i) v j; exact Nat.le_refl _) (by omega) (by omega)
  simp only [coord,range,if_true,credit]
  have inc : filled D s u (i+1) = filled D s u i + 1 := by unfold filled; omega
  rw [inc,Nat.succ_mul]
  exact Nat.le_refl _

theorem credit_budget (D s q i v k : Nat) : distanceFormula v k * credit D s q i v k ≤ s*q := by
  unfold credit
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (Nat.min_le_left ..) (Nat.mul_div_le ..)

private theorem potential_cap {D s q start levels v : Nat} (hv : 17 ≤ v) (cut : tri v ≤ start) (i : Nat) :
    2^v * potential D s q start levels i ≤ 9*(s*q) := by
  apply cutoff_tail hv start levels cut
  intro w k _
  exact credit_budget ..

/-- For even a=2s, the ceiling in the paper picks the unique bin of
width s containing the current small move. -/
private theorem time_bin {D s i start y : Nat} (hs : 0 < s) (before : i < D)
    (lo : i + start*s ≤ D) (hi : D ≤ i+y*s) :
    ∃ u, start ≤ u ∧ u ≤ y ∧ D ≤ i+u*s ∧ i+u*s < D+s := by
  let x := D-i-1
  let u := x/s+1
  have rem := Nat.mod_lt x hs
  have div := Nat.div_add_mod x s
  have prod : u*s = s*(x/s)+s := by simp [u,Nat.succ_mul,Nat.mul_comm]
  have left : D ≤ i+u*s := by dsimp [x] at *; omega
  have right : i+u*s < D+s := by dsimp [x] at *; omega
  refine ⟨u,?_,?_,left,right⟩
  · by_cases h : start ≤ u
    · exact h
    · have z := Nat.mul_le_mul_right s (show u+1 ≤ start by omega)
      rw [Nat.succ_mul] at z; omega
  · by_cases h : u ≤ y
    · exact h
    · have z := Nat.mul_le_mul_right s (show y+1 ≤ u by omega)
      rw [Nat.succ_mul] at z; omega

/-- The distance may change on every time step in the block. Multiplying
the gains by the block length m and cancelling at the end avoids a
divisibility assumption about m. -/
theorem interval_credit {D s q start levels i m y : Nat} (hs : 0 < s)
    (inRange : y < levels) (above : i < D) (endBound : i+m+start*s ≤ D)
    (size : D ≤ i+y*s) (exactDiv : ∀ v k, v < levels → k ≤ v → distanceFormula v k ∣ q)
    (cost : ∀ v k, k ≤ v → start ≤ tri v+k → tri v+k ≤ y → distanceFormula v k ≤ m) :
    potential D s q start levels i + q ≤ potential D s q start levels (i+m) := by
  let P := potential D s q start levels
  have term (j : Nat) (hj : i ≤ j) (top : j < D) (lo : j+start*s ≤ D) :
      0 < m ∧ m*P j + q ≤ m*P (j+1) := by
    obtain ⟨u,low,high,left,right⟩ := time_bin hs top lo (show D ≤ j+y*s by omega)
    obtain ⟨v,k,eq,hk,vl⟩ := coordinates u
    have hv : v < levels := by omega
    have c := cost v k hk (by omega) (by omega)
    have d := Nat.mul_div_cancel' (exactDiv v k hv hk)
    have gain := potential_step (q := q) eq low hv hk ⟨left,right⟩
    have paid := Nat.mul_le_mul_right (q / distanceFormula v k) c
    have up := Nat.mul_le_mul_left m gain
    rw [Nat.mul_add] at up
    have pos : 0 < distanceFormula v k := by unfold distanceFormula; omega
    exact ⟨by omega, by dsimp only [P]; omega⟩
  have positive := (term i (Nat.le_refl _) above (by omega)).1
  have add (k : Nat) (hk : k ≤ m) : m*P i + k*q ≤ m*P (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have next := (term (i+k) (by omega) (by omega) (by omega)).2
      rw [Nat.succ_mul]
      rw [←Nat.add_assoc i k 1]
      omega
  have all := add m (Nat.le_refl _)
  rw [← Nat.mul_add] at all
  exact Nat.le_of_mul_le_mul_left all positive

end Hanoi.IntervalBound

namespace Hanoi.MarkProblem
open IntervalBound
variable {n : Nat} (g : MarkProblem n)

/-- Each completed block before the cutoff pays one common denominator.
The first crossing consumes the single exceptional block allowed in the
bound. The exception disappears from the induction after that crossing. -/
private theorem count_with_potential (lim : Limits n) (G q : Nat) (P : Nat → Nat)
    (mono : ∀ i j, i ≤ j → P i ≤ P j) (front : List (Move n 5)) (bs : List (ParkingBlock n))
    (pays : ∀ (pre : List (Move n 5)) (u : Board n 5) (b : ParkingBlock n),
      let i := movesOf g.small pre
      u = run (fun _ => g.A) pre → LegalPath (fun _ => g.A) pre → LegalPath u b.moves →
      g.Swept u b.moves → g.earlyLanded lim G i u b = true →
      i + movesOf g.small b.moves + lim.late ≤ lim.W → P i + q ≤ P (i + movesOf g.small b.moves))
    (frontLegal : LegalPath (fun _ => g.A) front)
    (valid : LegalParking g.P g.big (run (fun _ => g.A) front) bs)
    (marks : g.Marked lim (movesOf g.small front) (run (fun _ => g.A) front) bs) :
    let i := movesOf g.small front
    q * g.countCompleted (g.earlyLanded lim G) i (run (fun _ => g.A) front) bs + P i ≤
      P (i + movesOf g.small (parkingMoves bs)) + (if i+lim.late < lim.W then q else 0) := by
  induction bs generalizing front with
  | nil => simp [countCompleted,parkingMoves,movesOf]
  | cons b bs ih =>
    let i := movesOf g.small front
    let u := run (fun _ => g.A) front
    let m := movesOf g.small b.moves
    have cost : movesOf g.small (front ++ b.moves) = i+m := List.countP_append
    have eq : run (fun _ => g.A) (front ++ b.moves) = run u b.moves := run_append ..
    have tail := ih (front ++ b.moves) ((legalPath_append ..).mpr ⟨frontLegal,valid.1⟩)
      (eq ▸ valid.2.2.2) (by rw [cost,eq]; exact marks.2.2.2.2)
    dsimp only at tail ⊢
    rw [cost,eq] at tail
    have split : movesOf g.small (parkingMoves (b::bs)) = m + movesOf g.small (parkingMoves bs) :=
      List.countP_append
    rw [split,countCompleted,Nat.mul_add]
    change q * (if !bs.isEmpty && g.earlyLanded lim G i u b then 1 else 0) +
      q * g.countCompleted (g.earlyLanded lim G) (i+m) (run u b.moves) bs + P i ≤ _
    change _ ≤ P (i+(m+_)) + (if i+lim.late < lim.W then q else 0)
    rw [←Nat.add_assoc]
    have nondec := mono i (i+m) (by omega)
    split
    · rename_i truth
      obtain ⟨more,test⟩ := Bool.and_eq_true_iff.mp truth
      have ne : bs ≠ [] := by intro z; subst bs; simp at more
      have early := (of_decide_eq_true test).2.1
      rw [if_pos early,Nat.mul_one]
      by_cases within : i+m+lim.late ≤ lim.W
      · have paid := pays front u b rfl frontLegal valid.1 (marks.2.2.2.1 ne) test within
        change P i+q ≤ P (i+m) at paid
        split at tail <;> omega
      · rw [if_neg (show ¬i+m+lim.late < lim.W by omega)] at tail
        omega
    · split at tail <;> split <;> omega

/-- Smaller-tower induction inputs. The slope bound is expressed directly
as a lower bound on the retained tower after deleting y of the small disks. -/
structure LandingData (lim : Limits n) (s : Nat) : Prop where
  source : g.A ≠ g.P
  groups : ∃ below, g.small = below ++ [lim.bottom]
  sorted : g.small.Pairwise (· < ·)
  allSmall : ∀ d, d ≤ lim.bottom → d ∈ g.small
  full : TowerLowerBound (lim.bottom.val+1) 5 lim.W
  floor : ∀ y, y ≤ g.small.length →
    TowerLowerBound (g.small.length-y) 5 (lim.W-2*(y*s))

theorem arrival_split (b : Fin n) (P : Fin 5) (c : Board n 5) (ms : List (Move n 5))
    (start : c b ≠ P) (finish : run c ms b = P) : ∃ pre post, ms = pre ++ (b,P)::post := by
  induction ms generalizing c with
  | nil => exact False.elim (start finish)
  | cons m ms ih =>
    by_cases hit : m = (b,P)
    · exact ⟨[],ms,by rw [hit]; rfl⟩
    · have stay : place c m.1 m.2 b ≠ P := by
        by_cases hb : b = m.1
        · intro eq; exact hit (Prod.ext hb.symm (by simpa [place,hb] using eq))
        · simpa [place,hb] using start
      obtain ⟨pre,post,eq⟩ := ih _ stay finish
      exact ⟨m::pre,post,by simp [eq]⟩

private theorem after_landing_size {lim : Limits n} {s : Nat} (data : g.LandingData lim s)
    (t : Nat) (ms : List (Move n 5)) (legal : LegalPath (fun _ => g.A) ms)
    (landed : run (fun _ => g.A) ms lim.bottom = g.P) :
    let y := (g.outer t (run (fun _ => g.A) ms)).length
    lim.W - t*(frameFive t+1) ≤ movesOf g.small ms + y*s := by
  obtain ⟨pre,post,rfl⟩ := arrival_split lim.bottom g.P (fun _ => g.A) ms data.source landed
  obtain ⟨below,groups⟩ := data.groups
  let c := run (fun _ => g.A) (pre ++ (lim.bottom,g.P)::post)
  let y := (g.outer t c).length
  have sorted := data.sorted
  rw [groups] at sorted
  have bound := g.after_landing_bound t lim.bottom below groups data.sorted data.allSmall g.A pre post legal landed
    lim.W (lim.W-2*(y*s)) _ data.full (data.floor y (List.length_filter_le ..))
    (g.kept_preparation t c below (List.pairwise_append.mp sorted).1)
  change lim.W - t*(frameFive t+1) ≤ _ + y*s
  omega

/-- The early count includes the possible crossing block. All other
completed cheap blocks are charged to the triangular reciprocal tail.
Neither the count nor the allocation of charges is an assumption. -/
theorem early_landed_count (lim : Limits n) (s t G start v : Nat) (hs : 0 < s)
    (data : g.LandingData lim s) (five : EssentialLowerBound (g.low t).length 5 G)
    (four : ∀ w k, k ≤ w → start ≤ tri w+k → EssentialLowerBound (tri w+k) 4 (distanceFormula w k))
    (room : t*(frameFive t+1) + start*s ≤ lim.late) (hv : 17 ≤ v) (cut : tri v ≤ start)
    (front : List (Move n 5)) (bs : List (ParkingBlock n))
    (legal : LegalPath (fun _ => g.A) front) (valid : LegalParking g.P g.big (run (fun _ => g.A) front) bs)
    (marks : g.Marked lim (movesOf g.small front) (run (fun _ => g.A) front) bs) :
    2^v * g.countCompleted (g.earlyLanded lim G) (movesOf g.small front) (run (fun _ => g.A) front) bs ≤
      2^v + 9*s := by
  let levels := g.small.length+1
  let D := lim.W-t*(frameFive t+1)
  obtain ⟨q,pos,div⟩ := common_distances levels
  let P := potential D s q start levels
  have charge := g.count_with_potential lim G q P (fun _ _ le => potential_mono le) front bs (by
    intro pre u b
    dsimp only
    intro eq frontLegal blockLegal sweep test within
    obtain ⟨landed,early,cheap⟩ := of_decide_eq_true test
    subst u
    let u := run (fun _ => g.A) pre
    let y := (g.outer t u).length
    have yMax : y ≤ g.small.length := List.length_filter_le ..
    have size := g.after_landing_size data t pre frontLegal landed
    apply interval_credit (D := D) (y := y) hs (by dsimp [levels]; omega) (by dsimp [D]; omega)
      (by dsimp [D]; omega) size div
    intro w k hk lo hi
    exact g.cheap_interval_four t G five u b.moves data.sorted blockLegal sweep cheap _
      ((four w k hk lo).mono hi)) legal valid marks
  dsimp only at charge
  have cap := potential_cap (D := D) (s := s) (q := q) (levels := levels) hv cut
    (movesOf g.small front + movesOf g.small (parkingMoves bs))
  change 2^v * P _ ≤ 9*(s*q) at cap
  have le : q * g.countCompleted (g.earlyLanded lim G) (movesOf g.small front) (run (fun _ => g.A) front) bs ≤
      P (movesOf g.small front + movesOf g.small (parkingMoves bs)) + q := by split at charge <;> omega
  apply Nat.le_of_mul_le_mul_left (c := q) _ pos
  calc
    _ = 2^v * (q * _) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ le
    _ ≤ q * (2^v+9*s) := by
      rw [Nat.mul_add,Nat.mul_add q, Nat.mul_comm q (2^v)]
      have eq : q*(9*s) = 9*(s*q) := by ac_rfl
      omega

private theorem tri_self (v : Nat) : v ≤ tri v := by
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih => rw [tri_succ]; omega

/-- A linear lower bound is enough before landing: the number of outside
disks itself scales with W/s. It avoids estimating square roots of levels. -/
private theorem large_distance {v k : Nat} (hi : 64 ≤ v) (hk : k ≤ v) :
    2^44 * (tri v+k) ≤ distanceFormula v k := by
  have pow : 4*(2^44*(tri v+v)) ≤ 2^v := by
    clear hk k
    induction hi with
    | refl => decide
    | @step v bound ih =>
      change 64 ≤ v at bound
      rw [tri_succ,Nat.pow_succ]
      have twice : tri v+v+1+(v+1) ≤ (tri v+v)*2 := by have := tri_self v; omega
      calc
        _ ≤ 4*(2^44*((tri v+v)*2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ twice)
        _ = (4*(2^44*(tri v+v)))*2 := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have base : 1 ≤ v-1+k := by omega
  have mul := Nat.mul_le_mul_right (2^v) base
  simp only [Nat.one_mul] at mul
  simp only [distanceFormula,four,if_neg (show v ≠ 0 by omega)]
  omega

private theorem before_landing_size {lim : Limits n} {s t : Nat} (data : g.LandingData lim s)
    (rank : t ≤ lim.bottom.val) (pre rest : List (Move n 5))
    (legal : LegalPath (fun _ => g.A) (pre ++ rest))
    (budget : movesOf g.small (pre ++ rest) < lim.W)
    (outside : run (fun _ => g.A) pre lim.bottom ≠ g.P)
    (finalPeg : run (fun _ => g.A) (pre ++ rest) lim.bottom = g.P) :
    let y := (g.outer t (run (fun _ => g.A) pre)).length
    lim.W ≤ 6*(y*s) + 4*(t*(frameFive t+1)) := by
  rw [run_append] at finalPeg
  obtain ⟨next,tail,rfl⟩ := arrival_split _ _ _ rest outside finalPeg
  obtain ⟨below,groups⟩ := data.groups
  let c := run (fun _ => g.A) pre
  let y := (g.outer t c).length
  have sorted := data.sorted
  rw [groups] at sorted
  have before := g.before_landing_bound t lim.bottom below groups data.sorted rank g.A data.source
    pre next tail legal outside (lim.W-2*(y*s)) _ (data.floor y (List.length_filter_le ..))
    (g.kept_preparation t c below (List.pairwise_append.mp sorted).1)
  simp only [movesOf,List.countP_append] at budget before
  change lim.W ≤ 6*(y*s) + _
  omega

/-- Uniform count before landing. A block below the five-peg threshold
pays at least 2^44 y moves at y outside disks. The before-landing inequality
then makes its cost at least 2^40 W/s. -/
theorem before_landing_count (lim : Limits n) (s t G : Nat)
    (data : g.LandingData lim s) (rank : t ≤ lim.bottom.val)
    (prep : t*(frameFive t+1) ≤ 2*s) (scale : 32768*s ≤ lim.W)
    (five : EssentialLowerBound (g.low t).length 5 G)
    (four : ∀ v k, 64 ≤ v → k ≤ v → EssentialLowerBound (tri v+k) 4 (distanceFormula v k))
    (front : List (Move n 5)) (bs : List (ParkingBlock n))
    (legal : LegalPath (fun _ => g.A) (front ++ parkingMoves bs))
    (valid : LegalParking g.P g.big (run (fun _ => g.A) front) bs)
    (marks : g.Marked lim (movesOf g.small front) (run (fun _ => g.A) front) bs)
    (budget : movesOf g.small (front ++ parkingMoves bs) < lim.W)
    (land : run (fun _ => g.A) (front ++ parkingMoves bs) lim.bottom = g.P) :
    2^40 * g.countCompleted (g.beforeLanding lim G) (movesOf g.small front) (run (fun _ => g.A) front) bs ≤ s := by
  suffices paid : (2^40*lim.W) * g.countCompleted (g.beforeLanding lim G) (movesOf g.small front)
      (run (fun _ => g.A) front) bs ≤ s * movesOf g.small (parkingMoves bs) by
    simp only [movesOf,List.countP_append] at budget
    have upper := Nat.mul_le_mul_left s (show movesOf g.small (parkingMoves bs) ≤ lim.W by unfold movesOf; omega)
    apply Nat.le_of_mul_le_mul_right (c := lim.W) _ (by omega)
    exact (by simpa only [Nat.mul_right_comm (2^40) lim.W] using Nat.le_trans paid upper)
  induction bs generalizing front with
  | nil => simp [countCompleted,parkingMoves,movesOf]
  | cons b bs ih =>
    let u := run (fun _ => g.A) front
    let m := movesOf g.small b.moves
    have join : (front ++ b.moves) ++ parkingMoves bs = front ++ parkingMoves (b::bs) := List.append_assoc ..
    have total : movesOf g.small (front ++ b.moves) = movesOf g.small front + m := List.countP_append
    have next := ih (front ++ b.moves) (join ▸ legal)
      (by rw [run_append]; exact valid.2.2.2) (by rw [run_append,total]; exact marks.2.2.2.2)
      (join ▸ budget) (join ▸ land)
    rw [run_append,total] at next
    rw [show movesOf g.small (parkingMoves (b::bs)) = m+movesOf g.small (parkingMoves bs) from List.countP_append,
      countCompleted,Nat.mul_add,Nat.mul_add]
    split
    · rename_i yes
      obtain ⟨more,test⟩ := Bool.and_eq_true_iff.mp yes
      have nonempty : bs ≠ [] := by intro z; subst bs; simp at more
      obtain ⟨outside,cheap⟩ := of_decide_eq_true test
      let y := (g.outer t u).length
      have w := g.before_landing_size data rank front _ legal budget outside land
      change lim.W ≤ 6*(y*s) + _ at w
      have large : tri 64 ≤ y := by
        by_cases sm : y < 2080
        · have z := Nat.mul_le_mul_right s (show y ≤ 2080 by omega); omega
        · change 2080 ≤ y; omega
      obtain ⟨v,k,eq,hk,_⟩ := coordinates y
      have level : 64 ≤ v := by
        by_cases lo : v < 64
        · have mono (i j : Nat) (h : i ≤ j) : tri i ≤ tri j := by
            induction h with | refl => exact Nat.le_refl _ | step _ ih => rw [tri_succ]; omega
          have z := mono (v+1) 64 (by omega)
          rw [tri_succ] at z; omega
        · omega
      have lower := g.cheap_interval_four t G five u b.moves data.sorted valid.1
        (marks.2.2.2.1 nonempty) cheap _ (eq ▸ four v k level hk)
      have cost : 2^44*y ≤ m := Nat.le_trans (eq ▸ large_distance level hk) lower
      have sy := Nat.mul_le_mul_right s (show 1 ≤ y from Nat.le_trans (by decide : 1 ≤ tri 64) large)
      simp only [Nat.one_mul] at sy
      have factor : lim.W ≤ 16*(y*s) := by omega
      have head : 2^40*lim.W ≤ s*m := calc
        _ ≤ 2^40*(16*(y*s)) := Nat.mul_le_mul_left _ factor
        _ = s*(2^44*y) := by rw [show 2^44 = 2^40*16 by decide]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ cost
      simp only [Nat.mul_one]; exact Nat.add_le_add head next
    · simp only [Nat.mul_zero,Nat.zero_add]
      exact Nat.le_trans next (Nat.le_add_left ..)

theorem level_le_pow (L : Nat) (large : 4096 ≤ L) : L ≤ 2^(L/32) := by
  have growth (j : Nat) (hj : 16 ≤ j) : (j+1)*32 ≤ 2^j := by
    induction hj with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have le := growth (L/32) (by omega)
  omega

private theorem expensive_allowance {L s G W m : Nat} (step : 2*s=2^L)
    (total : W ≤ 2*(2^L)*L^2) (essential : 2^42*L^2 ≤ G) (paid : G*m ≤ W) :
    2^40*m ≤ s := by
  have mul := Nat.le_trans (Nat.mul_le_mul_right m essential) (Nat.le_trans paid total)
  rw [←step] at mul
  by_cases pos : 0 < L
  · apply Nat.le_of_mul_le_mul_right (c := 4*L^2) _ (Nat.mul_pos (by decide) (Nat.pow_pos pos))
    calc
      (2^40*m)*(4*L^2) = (2^42*L^2)*m := by rw [show 2^42 = 2^40*4 by decide]; ac_rfl
      _ ≤ _ := mul
      _ = s*(4*L^2) := by rw [show 4=2*2 by decide]; ac_rfl
  · have zero : L=0 := by omega
    simp [zero] at step; omega

/-- Constant choices in the two rows of the explicit cutoff. -/
inductive CutoffCase where
  | first | second

structure CountRow where
  towerSize : Nat
  denominator : Nat
  C : Nat
  pileSize : Nat
  level : Nat
  evacCost : Nat

def CutoffCase.row : CutoffCase → CountRow
  | .first => ⟨48,1,81,2000,17,2^27⟩
  | .second => ⟨176,24,256,7500,31,2^42⟩

private theorem combine_counts (case : CutoffCase) (s m expensiveN beforeN earlyN crowdedN : Nat)
    (scale : 2^40 ≤ s) (cover : m ≤ 1+expensiveN+beforeN+earlyN+crowdedN)
    (expBound : 2^40*expensiveN ≤ s) (beforeBound : 2^40*beforeN ≤ s)
    (earlyBound : 2^case.row.level*earlyN ≤ 2^case.row.level + 9*s)
    (lateBound : case.row.evacCost*crowdedN ≤ case.row.C*(2*s)) :
    case.row.denominator * ((m+10)*frameFour case.row.towerSize) ≤ 2*s := by
  cases case with
  | first =>
    have cost : frameFour 48 = 5633 := FrameLevels.four_level 9 3 (by decide)
    change 1*((m+10)*frameFour 48) ≤ _
    rw [Nat.one_mul]
    rw [cost]
    simp only [CutoffCase.row] at earlyBound lateBound
    omega
  | second =>
    have cost : frameFour 176 = 5767169 := FrameLevels.four_level 18 5 (by decide)
    change 24*((m+10)*frameFour 176) ≤ _
    rw [cost]
    simp only [CutoffCase.row] at earlyBound lateBound
    omega

/-- Equation (5) for either explicit row, on the generated shortest-path
schedule. The analytic estimates concern transfers and essential paths,
not the number of marks in any of the four classes. -/
theorem explicit_mark_budget (choice : CutoffCase) (lim : Limits n) (L s t G : Nat)
    (large : 4096 ≤ L) (step : 2*s=2^L)
    (late : lim.late=choice.row.C*(2*s)) (crowd : lim.K=2*choice.row.pileSize)
    (data : g.LandingData lim s) (rank : t ≤ lim.bottom.val)
    (prep : t*(frameFive t+1) ≤ 2*s) (scale : 32768*s ≤ lim.W) (total : lim.W ≤ 2*(2^L)*L^2)
    (five : EssentialLowerBound (g.low t).length 5 G) (essential : 2^42*L^2 ≤ G)
    (four : ∀ v k, k ≤ v → 3 ≤ tri v+k → EssentialLowerBound (tri v+k) 4 (distanceFormula v k))
    (pile : TowerLowerBound (choice.row.pileSize+1) 5 (2*choice.row.evacCost+1))
    (ms : List (Move n 5)) (shortest : Shortest (fun q => q ≠ g.A ∧ q ≠ g.X) (fun _ => g.A) ms)
    (distinct : g.A ≠ g.X) (order : g.Ordered) (budget : movesOf g.small ms < lim.W)
    (land : run (fun _ => g.A) ms lim.bottom = g.P) (bottom : LargerAvoid lim.bottom g.P (run (fun _ => g.A) ms)) :
    ∃ blocks, g.schedule lim g.A ms = some blocks ∧ parkingMoves blocks = ms ∧
      LegalParking g.P g.big (fun _ => g.A) blocks ∧
      choice.row.denominator * ((markCount .ordinary blocks + 10)*frameFour choice.row.towerSize) ≤ 2^L := by
  have usable := land ▸ shortest.evacuated lim.bottom
  obtain ⟨below,groups⟩ := data.groups
  have member : lim.bottom ∈ g.small := by simp [groups]
  have off := (larger_avoid_of_final_bottom shortest usable bottom).mono
    (B := OffPeg g.P g.big) (fun _ avoid d hd => avoid d (order _ member d hd))
  obtain ⟨front,bs,schedule,split,valid,marks,_⟩ := g.schedule_from_tower lim g.A ms order data.sorted distinct
    data.source data.source usable.2.symm shortest.legal off (fun d _ => shortest.evacuated d)
    (by simpa using data.floor 0 (Nat.zero_le _)) budget
  have le : movesOf g.small front + movesOf g.small (parkingMoves bs) ≤ lim.W := by
    rw [← split] at budget
    simp only [movesOf,List.countP_append] at budget ⊢; omega
  have paid := g.completed_charges lim 0 G (g.expensive G)
    (fun _ _ _ _ _ _ test => ⟨Nat.zero_le _,of_decide_eq_true test⟩) _ _ bs valid.2.2.2 marks
  simp only [Nat.max_zero] at paid
  have expCount := expensive_allowance step total essential
    (show G * g.countCompleted (g.expensive G) (movesOf g.small front) (run (fun _ => g.A) front) bs ≤ lim.W by omega)
  have preCount := g.before_landing_count lim s t G data rank prep scale five
    (fun v k hv hk => four v k hk (by have := tri_self v; omega))
    front bs (split ▸ shortest.legal) valid.2.2.2 marks (split ▸ budget) (split ▸ land)
  have sLarge : 2^40 ≤ s := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 41 ≤ L by omega)
    omega
  let start := 2*choice.row.C-2
  have startThree : 3 ≤ start := by cases choice <;> decide
  have early := g.early_landed_count lim s t G start choice.row.level (by omega) data five
    (fun v k hk lo => four v k hk (Nat.le_trans startThree lo))
    (by rw [late]; cases choice <;> dsimp [start,CutoffCase.row] <;> omega)
    (by cases choice <;> decide) (by cases choice <;> decide) front bs
    ((legalPath_append ..).mp (split ▸ shortest.legal)).1 valid.2.2.2 marks
  have last := g.late_crowded_count lim choice.row.pileSize choice.row.evacCost (by cases choice <;> decide)
    (by rw [crowd]; omega) pile data.sorted _ _ bs valid.2.2.2 marks le
  rw [late] at last
  have full := combine_counts choice s _ _ _ _ _ sLarge (g.ordinary_count_le lim G _ _ bs marks)
    expCount preCount early last
  refine ⟨_,schedule,split,valid,?_⟩
  simpa [markCount,List.countP_cons,←step] using full

open FrameLevels

/-- The canonical sorted disk list 0,...,r-1 in an n-disk board. -/
def diskPrefix (r : Nat) (le : r ≤ n) : List (Fin n) :=
  (List.finRange r).map (fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩)

theorem diskPrefix_succ (r : Nat) (le : r+1 ≤ n) :
    diskPrefix (r+1) le = diskPrefix r (by omega) ++ [⟨r,le⟩] := by
  simp [diskPrefix,List.finRange_succ_last,List.map_map,Function.comp_def]

theorem diskPrefix_cut (r t : Nat) (le : r ≤ n) :
    ((diskPrefix r le).filter (fun d => decide (d.val < t))).length = min r t := by
  induction r with
  | zero => simp [diskPrefix]
  | succ r ih =>
    rw [diskPrefix_succ,List.filter_append,List.length_append,ih]
    by_cases h : r < t <;> simp [h] <;> omega

theorem diskPrefix_sorted (r : Nat) (le : r ≤ n) : (diskPrefix r le).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa [diskPrefix] using lt

theorem diskPrefix_contains (r : Nat) (le : r ≤ n) (d : Fin n) (hd : d.val < r) : d ∈ diskPrefix r le := by
  have index : d.val < (diskPrefix r le).length := by simpa [diskPrefix] using hd
  have mem := List.getElem_mem index
  simpa [diskPrefix] using mem

/-- Half the level suffices for the two fixed J values in (5). This
choice is local to the final mark count and does not change the marks. -/
private theorem half_level_costs (L : Nat) (large : 4096 ≤ L) :
    let w := L/2
    tet w * (frameFive (tet w)+1) ≤ 2^L ∧ 2^42*L^2 ≤ 2^(w-7) := by
  let w := L/2
  have small : w ≤ L := by dsimp [w]; omega
  have entry : frameFive (tet w) = costFive w := by simpa using five_level w 0 (Nat.zero_le _)
  have c := contact_upper (j := w) (by dsimp [w]; omega)
  have le := level_le_pow L large
  change tet w * (frameFive (tet w)+1) ≤ 2^L ∧ _
  rw [entry]
  constructor
  · calc
      _ ≤ L^3*(L^2*2^w) := Nat.mul_le_mul (Nat.le_trans (tet_cube w) (Nat.pow_le_pow_left small _))
        (Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)))
      _ = L^5*2^w := by rw [show L^5=L^3*L^2 from Nat.pow_add L 3 2]; ac_rfl
      _ ≤ (2^(L/32))^5*2^w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
      _ = 2^((L/32)*5+w) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change L/32*5+L/2 ≤ L; omega)
  · calc
      _ ≤ 2^42*(2^(L/32))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
      _ = 2^(42+(L/32)*2) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The only distance inputs beyond smaller-tower induction are the two
essential-path lower bounds. The five-peg input is needed at one specific
size. Both follow on paper from Grosu, Theorem 5 and the proof of Theorem 3.
All level arithmetic, preparations, and mark counts are derived here. -/
theorem mark_budget_from_induction (choice : CutoffCase) (lim : Limits n) (L : Nat)
    (large : 4096 ≤ L)
    (disks : g.small = diskPrefix (lim.bottom.val+1) lim.bottom.isLt)
    (level : tet L ≤ lim.bottom.val) (levelEnd : lim.bottom.val < tet (L+1))
    (W : lim.W=frameFive (lim.bottom.val+1)) (late : lim.late=choice.row.C*2^L)
    (crowd : lim.K=2*choice.row.pileSize)
    (smaller : ∀ k, k ≤ lim.bottom.val+1 → TowerLowerBound k 5 (frameFive k))
    (five : EssentialLowerBound (tet (L/2)) 5 (2^(L/2-7)))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (ms : List (Move n 5)) (shortest : Shortest (fun q => q ≠ g.A ∧ q ≠ g.X) (fun _ => g.A) ms)
    (distinct : g.A ≠ g.X) (order : g.Ordered) (budget : movesOf g.small ms < lim.W)
    (land : run (fun _ => g.A) ms lim.bottom = g.P) (bottom : LargerAvoid lim.bottom g.P (run (fun _ => g.A) ms)) :
    ∃ blocks, g.schedule lim g.A ms = some blocks ∧ parkingMoves blocks = ms ∧
      LegalParking g.P g.big (fun _ => g.A) blocks ∧
      choice.row.denominator * ((markCount .ordinary blocks + 10)*frameFour choice.row.towerSize) ≤ 2^L := by
  let b := lim.bottom
  let s := 2^(L-1)
  let e := (b.val+1)-tet L
  have eq : b.val+1=tet L+e := by dsimp [b,e]; omega
  have room : e ≤ tri (L+1) := by rw [tet] at levelEnd; dsimp [e,b]; omega
  have step : 2*s=2^L := by
    calc
      2*s = 2^(L-1)*2 := Nat.mul_comm ..
      _ = 2^((L-1)+1) := (Nat.pow_succ ..).symm
      _ = _ := congrArg (fun j : Nat => (2:Nat)^j) (by omega)
  have sizes := level_sizes large room
  rw [←eq,←W] at sizes
  have len : g.small.length=b.val+1 := by simp [disks,diskPrefix,b]
  have usable := land ▸ shortest.evacuated lim.bottom
  have data : g.LandingData lim s := by
    refine ⟨usable.1.symm,⟨_,disks.trans (diskPrefix_succ b.val b.isLt)⟩,
      disks ▸ diskPrefix_sorted _ _,fun d hd => disks ▸ diskPrefix_contains _ _ d (by change d.val ≤ b.val at hd; omega),
      W ▸ smaller _ (Nat.le_refl _),?_⟩
    intro y hy
    rw [len] at hy ⊢
    intro src dst ne path legal full
    have lower := smaller (b.val+1-y) (Nat.sub_le ..) src dst ne path legal full
    have slope := five_slope eq room hy
    have prod : 2^L*y = 2*(y*s) := by rw [←step]; ac_rfl
    rw [prod] at slope
    rw [W]; change frameFive (b.val+1)-2*(y*s) ≤ _; omega
  let t := tet (L/2)
  have rank : t ≤ b.val := Nat.le_trans (tet_mono (show L/2 ≤ L by omega)) level
  have count : (g.low t).length=t := by
    simp only [low,disks,diskPrefix_cut]; exact Nat.min_eq_right (by change t ≤ b.val+1; omega)
  have powers := half_level_costs L large
  have pileSmall : choice.row.pileSize+1 ≤ b.val+1 := by
    have base := tet_mono (show 40 ≤ L by omega)
    have h : 11480 ≤ tet L := base
    cases choice <;> simp [CutoffCase.row] <;> dsimp [b] <;> omega
  apply g.explicit_mark_budget choice lim L s t (2^(L/2-7)) large step (by rwa [step]) crowd
    data rank (step ▸ powers.1) sizes.1 sizes.2 (by rw [count]; exact five) powers.2
    (fun v k hk minY => by simpa only [distanceFormula,←four_formula v k hk] using four _ minY)
    ?_ ms shortest distinct order budget land bottom
  intro src dst ne path legal full
  have lower := smaller _ pileSmall src dst ne path legal full
  cases choice with
  | first => change frameFive 2001 ≤ path.length at lower; rw [pile_values.1] at lower; exact Nat.le_trans (by decide) lower
  | second => change frameFive 7501 ≤ path.length at lower; rw [pile_values.2] at lower; exact Nat.le_trans (by decide) lower

end Hanoi.MarkProblem
