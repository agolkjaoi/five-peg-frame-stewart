import HanoiMarkBudget
import HanoiPreparation

/-! The final comparison between the price of a five-peg split and the
length of the candidate evacuation, in the two rows of the explicit cutoff. -/
namespace Hanoi.Endgame
open FrameLevels IntervalBound MarkProblem

/-- Removing z disks traverses at most one level boundary. -/
theorem recent_loss (v e z : Nat) (room : e ≤ tri (v+2)) (near : z ≤ tri (v+1)) :
    let r := tet (v+1)+e
    frameFive (r-z) + 2^v*(z+min e z) = frameFive r := by
  dsimp only
  rw [five_level (v+1) e room]
  by_cases h : z ≤ e
  · rw [Nat.min_eq_right h, show tet (v+1)+e-z = tet (v+1)+(e-z) by omega,
      five_level (v+1) (e-z) (Nat.le_trans (Nat.sub_le ..) room)]
    have sum := congrArg (fun t => 2^v*t) (Nat.sub_add_cancel h)
    simp only [Nat.mul_add] at sum
    simp only [Nat.pow_succ 2 v, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
    omega
  · have inside : tri (v+1)+e-z ≤ tri (v+1) := by omega
    have end₁ := five_level v (tri (v+1)) (Nat.le_refl _)
    have end₂ := five_level (v+1) 0 (Nat.zero_le _)
    simp only [Nat.add_zero, Nat.mul_zero] at end₂
    change frameFive (tet (v+1)) = _ at end₁
    rw [Nat.min_eq_left (by omega), show tet (v+1)+e-z = tet v+(tri (v+1)+e-z) by
      rw [tet]; omega, five_level v _ inside]
    have sum := congrArg (fun t => 2^v*t) (Nat.sub_add_cancel (show z ≤ tri (v+1)+e by omega))
    simp only [Nat.mul_add] at sum ⊢
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
    omega

private def gain (s e z : Nat) := s*(z+min e z)

private theorem gain_floor {s e z : Nat} (he : 0 < e) (hz : 0 < z) :
    (z+1)*s ≤ gain s e z := by
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left s (by omega)

private theorem gain_average {s e j y : Nat} (le : j ≤ y) :
    j*gain s e y ≤ y*gain s e j := by
  have h : j*min e y ≤ y*min e j := by
    by_cases low : j ≤ e
    · rw [Nat.min_eq_right low, Nat.mul_comm y j]
      exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)
    · rw [Nat.min_eq_left (by omega : e ≤ j)]
      exact Nat.mul_le_mul le (Nat.min_le_left ..)
  unfold gain
  rw [Nat.mul_left_comm j s, Nat.mul_left_comm y s]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm j y]
  omega

/-- The row hypothesis on the small-move deficit and the loss in preparation.
The first error cap is 21/50 of a level step. -/
def RowBounds (choice : CutoffCase) (a d E : Nat) : Prop :=
  match choice with
  | .first => d ≤ 8*a ∧ 50*E ≤ 21*a
  | .second => 8*a ≤ d ∧ d ≤ 40*a ∧ E ≤ 2*a

/-- The two close-to-the-top estimates after clearing denominators.
Here w=v+1 and the coefficient multiplies 2^w. -/
private theorem high_coefficients {v : Nat} (large : 3686 ≤ v) :
    50*81*(4000+8*(v+2)+1) ≤ 21*(tri v-4000) ∧
    256*(15000+8*(v+2)+1) ≤ 2*(tri v-15000) := by
  induction large with
  | refl => decide
  | step hv ih =>
    rename_i v
    change 3686 ≤ v at hv
    have floor := Nat.le_trans (show 15000 ≤ tri 3686 by decide) (tri_mono hv)
    have add (K : Nat) (hk : K ≤ tri v) : tri (v+1)-K=(tri v-K)+(v+1) := by rw [tri_succ]; omega
    rw [add 4000 (by omega),add 15000 floor]
    obtain ⟨first,second⟩ := ih
    constructor
    · rw [Nat.mul_add 21]
      omega
    · rw [Nat.mul_add 2]
      omega

def PreparationError (choice : CutoffCase) (a E : Nat) : Prop :=
  match choice with
  | .first => 50*E ≤ 21*a
  | .second => E ≤ 2*a

private theorem preparation_error (choice : CutoffCase) (L x w e B ev : Nat)
    (large : 4096 ≤ L) (level : x+1=tet w+e) (room : e ≤ tri (w+1))
    (prep : B ≤ frameFive (x+1)+8*(w+1)*2^w)
    (evac : frameFive (x-2*choice.row.pileSize+1) ≤ 2*ev+1)
    (cap : 2*ev ≤ choice.row.C*2^L) :
    PreparationError choice (2^L) (B-2*ev) := by
  let K := 2*choice.row.pileSize
  let t := min x K
  have slope := five_slope (y := t) level room (by dsimp [t]; omega)
  have cut : x+1-t=x-K+1 := by dsimp [t]; omega
  rw [cut] at slope
  have trunc := Nat.mul_le_mul_left (2^w) (Nat.min_le_right x K)
  change frameFive (x-K+1) ≤ 2*ev+1 at evac
  have unit := Nat.two_pow_pos w
  have raw : B-2*ev ≤ (K+8*(w+1)+1)*2^w := by
    change 2^w*t ≤ 2^w*K at trunc
    rw [Nat.mul_comm (2^w) K] at trunc
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  by_cases low : 10*w ≤ 9*L
  · have Kcap : K ≤ 15000 := by cases choice <;> decide
    have coeff : 100*(K+8*(w+1)+1) ≤ 2^11*L := by omega
    have grow := Nat.mul_le_mul_left (2^11) (level_le_pow L large)
    have powers : 2^11*2^(L/32)*2^w ≤ 2^L := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hundred := Nat.mul_le_mul_right (2^w) (Nat.le_trans coeff grow)
    rw [Nat.mul_assoc] at hundred
    cases choice <;> dsimp only [PreparationError] <;> omega
  · cases w with
    | zero => omega
    | succ v =>
      have big : 3686 ≤ v := by omega
      have contact := costFive_succ v
      have value := five_level (v+1) e room
      rw [←level] at value
      rw [Nat.add_mul,Nat.one_mul] at contact
      have scale : 2 ≤ 2^(v+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos v; omega
      have Kcap : K ≤ 15000 := by cases choice <;> decide
      have fits : K ≤ tri v := Nat.le_trans Kcap (Nat.le_trans (show 15000 ≤ tri 3686 by decide) (tri_mono big))
      have sub := congrArg (fun z => z*2^(v+1)) (Nat.sub_add_cancel fits)
      simp only [Nat.add_mul] at sub
      change 2^(v+1)*t ≤ 2^(v+1)*K at trunc
      rw [Nat.mul_comm (2^(v+1)) K] at trunc
      have price : (tri v-K)*2^(v+1) ≤ 2*ev := by omega
      have ⟨first,second⟩ := high_coefficients big
      cases choice with
      | first =>
        change (tri v-4000)*2^(v+1) ≤ 2*ev at price
        change B-2*ev ≤ (4000+8*(v+2)+1)*2^(v+1) at raw
        change 2*ev ≤ 81*2^L at cap
        have h := Nat.mul_le_mul_right (2^(v+1)) first
        simp only [Nat.mul_assoc] at h
        dsimp only [PreparationError]
        omega
      | second =>
        change (tri v-15000)*2^(v+1) ≤ 2*ev at price
        change B-2*ev ≤ (15000+8*(v+2)+1)*2^(v+1) at raw
        change 2*ev ≤ 256*2^L at cap
        have h := Nat.mul_le_mul_right (2^(v+1)) second
        simp only [Nat.mul_assoc] at h
        dsimp only [PreparationError]
        omega

/-- Construct the preparation path at a peg reuse and bound its excess
over the smaller disks' round trip, using smaller-tower optimality. -/
theorem pivot_preparation (choice : CutoffCase) (L x : Nat) (large : 4096 ≤ L)
    (P Q : Fin 5) (distinct : P ≠ Q) (c : Board (x+1) 5) (empty : TwoEmpty c)
    (smaller : TowerLowerBound (x-2*choice.row.pileSize+1) 5 (frameFive (x-2*choice.row.pileSize+1)))
    (cap : 2*evacuationDistance (x-2*choice.row.pileSize) P Q ≤ choice.row.C*2^L) :
    ∃ B, Reach c (fun _ => P) B ∧
      PreparationError choice (2^L) (B-2*evacuationDistance (x-2*choice.row.pileSize) P Q) := by
  have coords (n : Nat) : ∃ w e, n=tet w+e ∧ e ≤ tri (w+1) := by
    induction n with
    | zero => exact ⟨0,0,rfl,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨w,e,eq,le⟩ := ih
      by_cases right : e=tri (w+1)
      · exact ⟨w+1,1,by rw [tet,←right]; omega,by rw [tri_succ]; omega⟩
      · exact ⟨w,e+1,by omega,by omega⟩
  obtain ⟨w,e,level,room⟩ := coords (x+1)
  let B := frameFive (x+1)+8*(w+1)*2^w
  have prep : Reach c (fun _ => P) B := by
    dsimp only [B]
    revert c; rw [level]; exact fun u h => prepare_three_pegs w e room u h P
  obtain ⟨safe,sp,sq⟩ := spare_peg (by decide) P Q
  obtain ⟨ms,hl,doneEq,_⟩ := frameFive_transfer (x-2*choice.row.pileSize) P safe
  have feasible : EvacuationLength (x-2*choice.row.pileSize) P Q ms.length :=
    ⟨ms,hl,by rw [doneEq]; exact fun _ => ⟨sp,sq⟩,rfl⟩
  have lower := tower_bound_at_evacuation distinct (evacuationDistance_spec feasible).1 smaller
  exact ⟨B,prep,preparation_error choice L x w e B _ large level room (Nat.le_refl _) lower cap⟩

/-- At a designated pivot, derive the prefix bound, the local round-trip
charge, and (8) on the same full-board move list. All three charge small
disks only. The late-mark condition pays for the preparation error bound. -/
theorem reuse_estimates (choice : CutoffCase) (g : MarkProblem n) (L : Nat) (large : 4096 ≤ L)
    (b x : Fin n) (xb : x < b) (allSmall : ∀ d, d ≤ b → d ∈ g.small)
    (Q dst : Fin 5) (distinct : g.P ≠ Q) (d : Nat)
    (pre post lead left right trail : List (Move n 5)) (mark : Board n 5)
    (legal : LegalPath (fun _ => g.A) (pre ++ (b,g.P)::post))
    (atMark : mark=run (fun _ => g.A) (pre ++ (b,g.P)::post)) (clear : g.TwoClear mark)
    (windowLegal : LegalPath (run mark lead) (left++(x,dst)::right))
    (uses : (run (run mark lead) left x = g.P ∧ dst=Q) ∨ (run (run mark lead) left x=Q ∧ dst=g.P))
    (atLeft : outsideBelow x g.P (run mark lead) ≤ 2*choice.row.pileSize)
    (atRight : outsideBelow x g.P (run (run mark lead) (left++(x,dst)::right)) ≤ 2*choice.row.pileSize)
    (smaller : ∀ t, t ≤ b.val+1 → TowerLowerBound t 5 (frameFive t))
    (late : frameFive (b.val+1) ≤ movesOf g.small (pre++(b,g.P)::post)+choice.row.C*2^L)
    (budget : movesOf g.small (pre++(b,g.P)::post)+
      movesOf g.small (lead++left++(x,dst)::(right++trail))+d ≤ frameFive (b.val+1)) :
    let Y := outsideCandidates x b g.P mark
    let R := frameFive (b.val+1-Y.length)
    let W := frameFive (b.val+1)
    let ev := evacuationDistance (x.val-2*choice.row.pileSize) g.P Q
    ∃ B, PreparationError choice (2^L) (B-2*ev) ∧
      W+R ≤ 2*(movesOf g.small (pre++(b,g.P)::post)+B) ∧
      2*ev ≤ movesOf g.small (left++(x,dst)::right) ∧
      2*movesOf Y (lead++left++(x,dst)::(right++trail))+2*d+R ≤ W+2*(B-2*ev) := by
  let K := 2*choice.row.pileSize
  let W := frameFive (b.val+1)
  let ev := evacuationDistance (x.val-K) g.P Q
  let paid := fun i : Fin n => decide (i ∈ g.small)
  have covers : ∀ i, i ≤ b → paid i = true := fun i h => decide_eq_true (allSmall i h)
  have below : ∀ i, i < x → paid i = true := fun i h => covers i (Nat.le_of_lt (Nat.lt_trans h xb))
  have localCost := peg_reuse_charged x g.P Q dst K (run mark lead) [] left right [] windowLegal uses atLeft
    atRight (fun _ => false) paid (by simp) (fun i h => below i (by simpa using h))
  have localPaid : 2*ev ≤ movesOf g.small (left++(x,dst)::right) := by
    simpa [ev,movesOf,paid,run] using localCost
  have total := budget
  simp only [movesOf,List.countP_append,List.countP_cons] at total localPaid
  have cap : 2*ev ≤ choice.row.C*2^L := by
    unfold movesOf at late
    simp only [List.countP_append,List.countP_cons] at late
    omega
  have empty : TwoEmpty (throughBoard x mark) := by
    obtain ⟨u,v,uv,_,_,holes⟩ := clear
    refine ⟨u,v,uv,fun i => holes _ (allSmall _ ?_)⟩
    change i.val ≤ b.val
    have hi := i.isLt; omega
  obtain ⟨B,prep,error⟩ := pivot_preparation choice L x.val large g.P Q distinct (throughBoard x mark) empty
    (smaller _ (by omega)) cap
  obtain ⟨ms,hl,he,hc⟩ := prep
  let Y := outsideCandidates x b g.P mark
  let R := frameFive (b.val+1-Y.length)
  obtain ⟨_,hlen,_,hm⟩ := outsideCandidates_spec x b g.P mark (lead++left++(x,dst)::(right++trail))
  have count : countBelow b (largerOutside x b g.P mark) ≤ b.val := by
    unfold countBelow; simpa using (List.countP_le_length (l := List.finRange b.val)
      (p := largerOutside x b g.P mark ∘ belowIndex b))
  have eq : b.val-countBelow b (largerOutside x b g.P mark)+1=b.val+1-Y.length := by
    change Y.length=_ at hlen; omega
  have lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b g.P mark)+1) 5 R := by
    rw [eq]; exact smaller _ (Nat.sub_le ..)
  have lowerW := smaller _ (Nat.le_refl _)
  have prefixCost := marked_prefix_cost_charged b x g.A g.P W R pre post legal mark atMark ms hl he
    lowerW lowerR paid covers
  have both := marked_interval_charged b x g.A g.P Q dst K W R d pre post lead left right trail
    legal mark atMark ms hl he windowLegal uses atLeft atRight lowerW lowerR paid covers below budget
  rw [← hm] at both
  refine ⟨B,error,?_,?_,?_⟩
  · change W+R ≤ 2*(movesOf g.small (pre++(b,g.P)::post)+B)
    change W+R ≤ 2*(movesOf g.small (pre++(b,g.P)::post)+ms.length) at prefixCost
    omega
  · simpa only [movesOf,List.countP_append,List.countP_cons] using localPaid
  · change 2*movesOf Y _+2*d+R+4*ev ≤ W+2*ms.length at both
    change 2*movesOf Y _+2*d+R ≤ W+2*(B-2*ev)
    omega

private theorem margin_all (choice : CutoffCase) {s d E m e j : Nat}
    (pos : 0 < j) (epos : 0 < e) (fit : j ≤ choice.row.towerSize)
    (row : RowBounds choice (2*s) d E)
    (budget : choice.row.denominator*((m+10)*frameFour choice.row.towerSize) ≤ 2*s)
    (deficit : 2*d ≤ gain s e j+2*E) :
    2*((m+10)*frameFour j+E) ≤ gain s e j := by
  have floor := gain_floor (s := s) epos pos
  have cost := Nat.mul_le_mul_left (m+10) (frameFour_mono fit)
  cases choice with
  | first =>
    change d ≤ 8*(2*s) ∧ 50*E ≤ 21*(2*s) at row
    change 1*((m+10)*frameFour 48) ≤ 2*s at budget
    change (m+10)*frameFour j ≤ (m+10)*frameFour 48 at cost
    by_cases few : j ≤ 4
    · have small := Nat.mul_le_mul_left (m+10) (frameFour_mono few)
      have one := Nat.mul_le_mul_right s (show 2 ≤ j+1 by omega)
      rw [show frameFour 4 = 9 from four_level 2 1 (by decide)] at small
      rw [show frameFour 48 = 5633 from four_level 9 3 (by decide)] at budget
      omega
    · have six := Nat.mul_le_mul_right s (show 6 ≤ j+1 by omega)
      omega
  | second =>
    change 8*(2*s) ≤ d ∧ d ≤ 40*(2*s) ∧ E ≤ 2*(2*s) at row
    change 24*((m+10)*frameFour 176) ≤ 2*s at budget
    change (m+10)*frameFour j ≤ (m+10)*frameFour 176 at cost
    omega

private theorem margin_capped (choice : CutoffCase) {s d E m e : Nat} (epos : 0 < e)
    (row : RowBounds choice (2*s) d E)
    (budget : choice.row.denominator*((m+10)*frameFour choice.row.towerSize) ≤ 2*s) :
    let J := choice.row.towerSize
    2*(d+(m+10)*frameFour J+E) ≤ gain s e J := by
  cases choice <;> dsimp [CutoffCase.row, RowBounds] at *
  · have floor := gain_floor (s := s) (z := 48) epos (by decide)
    omega
  · have floor := gain_floor (s := s) (z := 176) epos (by decide)
    omega

private theorem compare_tracking {W Fj Dj Dy j y d E ℓ N M V c : Nat}
    (positive : 0 < y) (le : j ≤ y) (spent : ℓ+d=W) (loss : Fj+Dj=W)
    (roundTrip : 2*M+2*d ≤ Dy+2*E) (tracking : y*V ≤ y*(N+c)+j*M)
    (avg : j*Dy ≤ y*Dj)
    (margin : (j=y ∧ Dj=Dy ∧ 2*(c+E) ≤ Dj) ∨ 2*(d+c+E) ≤ Dj) :
    Fj+V ≤ ℓ+N := by
  rcases margin with ⟨rfl,rfl,good⟩ | good
  · rw [← Nat.mul_add] at tracking
    have := Nat.le_of_mul_le_mul_left tracking positive
    omega
  · by_cases h : Fj+V ≤ ℓ+N
    · exact h
    exfalso
    have step := Nat.mul_lt_mul_of_pos_left (show Dj+N < d+V by omega) positive
    simp only [Nat.mul_add] at tracking step
    have small := Nat.mul_le_mul_left j (show M+M ≤ Dy+(E+E) by omega)
    have err := Nat.mul_le_mul_right E le
    have floor := Nat.mul_le_mul_left y (show (d+c+E)+(d+c+E) ≤ Dj by omega)
    simp only [Nat.mul_add] at small floor
    omega

/-- For positive y, equations (8) and (9) imply the split is affordable.
This includes y=1 and equality at the cap y=J. -/
theorem positive_tracking (choice : CutoffCase) (v e y m d E ℓ N M V : Nat)
    (epos : 0 < e) (room : e ≤ tri (v+2)) (positive : 0 < y) (near : y ≤ tri (v+1))
    (row : RowBounds choice (2^(v+1)) d E)
    (budget : choice.row.denominator*((m+10)*frameFour choice.row.towerSize) ≤ 2^(v+1))
    (spent : ℓ+d=frameFive (tet (v+1)+e))
    (roundTrip : 2*M+2*d+frameFive (tet (v+1)+e-y) ≤ frameFive (tet (v+1)+e)+2*E)
    (tracking : let j := min y choice.row.towerSize
      y*V ≤ y*(N+(m+10)*frameFour j)+j*M) :
    frameFive (tet (v+1)+e-min y choice.row.towerSize)+V ≤ ℓ+N := by
  let j := min y choice.row.towerSize
  have le : j ≤ y := Nat.min_le_left ..
  have yloss := recent_loss v e y room near
  have jloss := recent_loss v e j room (Nat.le_trans le near)
  change frameFive _ + gain (2^v) e y = _ at yloss
  change frameFive _ + gain (2^v) e j = _ at jloss
  have rt : 2*M+2*d ≤ gain (2^v) e y+2*E := by omega
  rw [Nat.pow_succ, Nat.mul_comm (2^v) 2] at row budget
  apply compare_tracking positive le spent jloss rt tracking (gain_average le)
  change (j=y ∧ gain (2^v) e j = gain (2^v) e y ∧
    2*((m+10)*frameFour j+E) ≤ gain (2^v) e j) ∨
    2*(d+(m+10)*frameFour j+E) ≤ gain (2^v) e j
  by_cases h : y ≤ choice.row.towerSize
  · have eq : j=y := Nat.min_eq_left h
    rw [eq]
    exact Or.inl ⟨rfl,rfl,margin_all choice positive epos h row budget (by omega)⟩
  · have eq : j=choice.row.towerSize := Nat.min_eq_right (by omega)
    rw [eq]
    exact Or.inr (margin_capped choice epos row budget)

private theorem marked_parts {g : MarkProblem n} {lim : Limits n} (pre post : List (ParkingBlock n))
    {spent : Nat} {c : Board n 5} (marks : g.Marked lim spent c (pre++post)) :
    g.Marked lim spent c pre ∧ ∃ s u, g.Marked lim s u post := by
  induction pre generalizing spent c with
  | nil => exact ⟨True.intro,_,_,marks⟩
  | cons b bs ih =>
    obtain ⟨label,clear,out,sweep,rest⟩ := marks
    obtain ⟨left,right⟩ := ih rest
    exact ⟨⟨label,clear,out,fun h => sweep (fun eq => h (List.append_eq_nil_iff.mp eq).1),left⟩,right⟩

theorem no_auxiliary {g : MarkProblem n} {lim : Limits n} (bs : List (ParkingBlock n))
    {s : Nat} {u : Board n 5} (marks : g.Marked lim s u bs) : markCount .auxiliary bs = 0 := by
  induction bs generalizing s u with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨label,_,_,_,rest⟩ := marks
    have ne : b.kind ≠ .auxiliary := by rw [label,MarkProblem.label]; split <;> decide
    simpa [markCount,List.countP_cons,ne] using ih rest

/-- Each completed block clears a peg occupied by a small disk when the
block began. Only its last block can escape that charge. -/
private theorem marked_length {g : MarkProblem n} {lim : Limits n} (bs : List (ParkingBlock n))
    {s : Nat} {u : Board n 5} (marks : g.Marked lim s u bs) :
    bs.length ≤ movesOf g.small (parkingMoves bs)+1 := by
  induction bs generalizing s u with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨_,_,⟨i,mem,out,_⟩,sweep,rest⟩ := marks
    by_cases empty : bs=[]
    · subst bs; simp
    · obtain ⟨m,hm,eq⟩ := (sweep empty).moved i mem out
      have moved : 0 < movesOf g.small b.moves :=
        List.countP_pos_iff.mpr ⟨m,hm,decide_eq_true (eq ▸ mem)⟩
      have tail := ih rest
      simp only [parkingMoves,List.length_cons,movesOf,List.countP_append] at moved tail ⊢
      omega

/-- The blocks before the first designated mark have no such mark. The
pivot window contains at most its left designated endpoint. Charge all
other designated marks to small moves in the two exterior pieces. -/
theorem designated_at_pivot {g : MarkProblem n} {lim : Limits n}
    (pre lead window trail : List (ParkingBlock n)) {s : Nat} {u : Board n 5}
    (marks : g.Marked lim s u (pre++(lead++(window++trail))))
    (first : ∀ b ∈ pre, b.kind ≠ .designated)
    (consecutive : ∀ b ∈ window.drop 1, b.kind ≠ .designated) :
    markCount .designated (pre++(lead++(window++trail))) ≤
      movesOf g.small (parkingMoves lead)+movesOf g.small (parkingMoves trail)+3 := by
  obtain ⟨_,s₁,u₁,tail⟩ := marked_parts pre _ marks
  obtain ⟨left,s₂,u₂,tail⟩ := marked_parts lead _ tail
  obtain ⟨_,s₃,u₃,right⟩ := marked_parts window trail tail
  have llen := marked_length lead left
  have rlen := marked_length trail right
  have lcount := partition_marks lead
  have rcount := partition_marks trail
  have front := no_designated pre first
  have mid : markCount .designated window ≤ 1 := by
    cases window with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      have h := no_designated bs consecutive
      simp only [markCount,List.countP_cons] at h ⊢
      split <;> omega
  simp only [markCount,List.countP_append] at *
  omega

private theorem scheduled_distance {g : MarkProblem n} {lim : Limits n}
    (A X : Fin 4) (early : ParkingBlock n) (bs : List (ParkingBlock n)) (c : Board n 5)
    {s : Nat} {u : Board n 5} (marks : g.Marked lim s u bs) (sorted : g.big.Pairwise (· < ·))
    (valid : LegalParking g.P g.big c (early::bs))
    (start : onFour g.P g.big c = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour g.P g.big (run c (parkingMoves (early::bs)))))
    (j : Nat) :
    evacuationDistance (j+g.big.length) A X ≤ movesOf g.big (parkingMoves (early::bs))+
      (markCount .ordinary bs+markCount .designated bs+2)*frameFour j := by
  obtain ⟨safe,sa,sx⟩ := spare_peg (by decide) A X
  have dist := parking_evacuation j _ (frameFour_costs j) g.P A X safe sa sx g.big sorted
    c (early::bs) valid start finish
  have cnt := partition_marks bs
  rw [no_auxiliary bs marks,Nat.add_zero] at cnt
  simpa only [List.length_cons,cnt,Nat.add_assoc] using dist

/-- Without designated marks the virtual tower can use the full cap J. -/
theorem no_designated_split (choice : CutoffCase) {g : MarkProblem n} {lim : Limits n}
    (A X : Fin 4) (early : ParkingBlock n) (bs : List (ParkingBlock n)) (c : Board n 5)
    {s : Nat} {u : Board n 5} (marks : g.Marked lim s u bs) (sorted : g.big.Pairwise (· < ·))
    (valid : LegalParking g.P g.big c (early::bs)) (start : onFour g.P g.big c = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour g.P g.big (run c (parkingMoves (early::bs)))))
    (none : ∀ b ∈ bs, b.kind ≠ .designated) (v e d ℓ : Nat)
    (epos : 0 < e) (room : e ≤ tri (v+2)) (near : choice.row.towerSize ≤ tri (v+1))
    (row : RowBounds choice (2^(v+1)) d 0)
    (budget : choice.row.denominator*((markCount .ordinary bs+10)*frameFour choice.row.towerSize) ≤ 2^(v+1))
    (spent : ℓ+d=frameFive (tet (v+1)+e)) :
    let J := choice.row.towerSize
    frameFive (tet (v+1)+e-J)+evacuationDistance (J+g.big.length) A X ≤
      ℓ+movesOf g.big (parkingMoves (early::bs)) := by
  dsimp only
  have dist := scheduled_distance A X early bs c marks sorted valid start finish choice.row.towerSize
  simp only [no_designated bs none,Nat.add_zero] at dist
  have loss := recent_loss v e choice.row.towerSize room near
  rw [Nat.pow_succ, Nat.mul_comm (2^v) 2] at row budget
  have margin := margin_capped choice epos row budget
  dsimp only [gain] at margin
  have price := Nat.mul_le_mul_right (frameFour choice.row.towerSize)
    (show markCount .ordinary bs+2 ≤ markCount .ordinary bs+10 by omega)
  omega

/-- With y=0, the prefix and the round trip already pay for W-E small
moves. Count the designated marks outside that round trip and park one disk. -/
theorem zero_tracking (choice : CutoffCase) {g : MarkProblem n} {lim : Limits n}
    (A X : Fin 4) (early : ParkingBlock n) (pre lead window trail : List (ParkingBlock n))
    (c : Board n 5) (v e d ℓ B ev before : Nat)
    (epos : 0 < e) (room : e ≤ tri (v+2))
    (first : ∀ b ∈ pre, b.kind ≠ .designated) (consecutive : ∀ b ∈ window.drop 1, b.kind ≠ .designated)
    (row : RowBounds choice (2^(v+1)) d (B-2*ev))
    (prefixCost : frameFive (tet (v+1)+e) ≤ before+B)
    (roundTrip : 2*ev ≤ movesOf g.small (parkingMoves window))
    (account : before+movesOf g.small (parkingMoves lead)+movesOf g.small (parkingMoves window)+
      movesOf g.small (parkingMoves trail) ≤ ℓ)
    (spent : ℓ+d=frameFive (tet (v+1)+e))
    (sorted : g.big.Pairwise (· < ·)) (start : onFour g.P g.big c = fun _ => A)
    (bs : List (ParkingBlock n)) (pieces : bs=pre++(lead++(window++trail)))
    {s : Nat} {u : Board n 5} (marks : g.Marked lim s u bs)
    (valid : LegalParking g.P g.big c (early::bs))
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour g.P g.big (run c (parkingMoves (early::bs)))))
    (budget : choice.row.denominator*((markCount .ordinary bs+10)*frameFour choice.row.towerSize) ≤ 2^(v+1)) :
    frameFive (tet (v+1)+e-1)+evacuationDistance (1+g.big.length) A X ≤
      ℓ+movesOf g.big (parkingMoves (early::bs)) := by
  have outside : d + movesOf g.small (parkingMoves lead) + movesOf g.small (parkingMoves trail) ≤ B-2*ev := by omega
  have hcount := designated_at_pivot pre lead window trail (pieces ▸ marks) first consecutive
  rw [← pieces] at hcount
  have dist := scheduled_distance A X early bs c marks sorted valid start finish 1
  rw [show frameFour 1 = 1 from four_level 0 1 (by decide),Nat.mul_one] at dist
  have loss := recent_loss v e 1 room (show 1 ≤ tri (v+1) by rw [tri_succ]; omega)
  have firstLoss : frameFive (tet (v+1)+e-1) + 2^(v+1) = frameFive (tet (v+1)+e) := by
    simpa only [Nat.min_eq_right epos,Nat.pow_succ] using loss
  have scale : 2^(v+1) = 2^v+2^v := by rw [Nat.pow_succ,Nat.mul_two]
  have pos := Nat.two_pow_pos v
  cases choice with
  | first =>
    change 1*((markCount .ordinary bs+10)*frameFour 48) ≤ _ at budget
    rw [show frameFour 48 = 5633 from four_level 9 3 (by decide)] at budget
    change _ ∧ 50*(B-2*ev) ≤ 21*2^(v+1) at row
    omega
  | second =>
    change 8*2^(v+1) ≤ d ∧ _ ∧ B-2*ev ≤ 2*2^(v+1) at row
    omega

/-- If the peg was never reused and no disk remained outside, (8) gives
zero deficit even before tracking. -/
theorem zero_without_reuse {W M d : Nat} (roundTrip : 2*M+2*d+W ≤ W) : d=0 := by omega

/-- Turn the final evacuation estimate into the five-peg tower inequality.
The sole four-peg lower bound here concerns the specific split j+k+1. -/
theorem split_lower_bound {r k j ℓ N : Nat} (A X : Fin 4) (distinct : A ≠ X) (fit : j ≤ r)
    (four : TowerLowerBound (j+k+1) 4 (frameFour (j+k+1)))
    (evac : frameFive (r-j)+evacuationDistance (j+k) A X ≤ ℓ+N) :
    frameFive (r+k+1) ≤ 2*(ℓ+N)+1 := by
  obtain ⟨safe,sa,sx⟩ := spare_peg (by decide) A X
  obtain ⟨ms,legal,endEq,_⟩ := (frameFour_costs (j+k)).transfer A safe
  have path : EvacuationLength (j+k) A X ms.length := ⟨ms,legal,by rw [endEq]; exact fun _ => ⟨sa,sx⟩,rfl⟩
  have price := tower_bound_at_evacuation distinct (evacuationDistance_spec path).1 four
  have plan := FiveSplitPlan.split (j+k) (frameFive_spec (r-j)).1
  rw [show r-j+(j+k+1)=r+k+1 by omega] at plan
  have best := (frameFive_spec _).2 _ plan
  omega

/-- Combine the full-board form of (8) with the actual four-peg tracking
path (9) and close the tower lower bound in the positive-y branch. -/
theorem positive_marked_split (choice : CutoffCase) (v e d E ℓ : Nat)
    (large : 4096 ≤ v+1) (epos : 0 < e) (room : e ≤ tri (v+2))
    (P : Fin 5) (A X : Fin 4) (distinct : A ≠ X) (Y big : List (Fin n))
    (positive : 0 < Y.length) (crowd : Y.length ≤ 2*choice.row.pileSize)
    (unique : Y.Nodup) (sorted : big.Pairwise (· < ·)) (cross : ∀ i ∈ Y, ∀ h ∈ big, i < h)
    (pre mid post : List (ParkingBlock n)) (c mark₀ mark₁ : Board n 5)
    (start : onFour P big c = fun _ => A)
    (first : mark₀ = run c (parkingMoves pre)) (last : mark₁ = run mark₀ (parkingMoves mid))
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ (parkingMoves mid))
    (off : Throughout (OffPeg P (Y++big)) mark₀ (parkingMoves mid)) (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnFour P Y mark₀) (empty₁ : VacantOnFour P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour P big (run mark₁ (parkingMoves post))))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated) (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2)
    (budget : choice.row.denominator*((markCount .ordinary (pre++mid++post)+10)*frameFour choice.row.towerSize) ≤ 2^(v+1))
    (row : RowBounds choice (2^(v+1)) d E) (spent : ℓ+d=frameFive (tet (v+1)+e))
    (roundTrip : 2*movesOf Y (parkingMoves mid)+2*d+frameFive (tet (v+1)+e-Y.length) ≤
      frameFive (tet (v+1)+e)+2*E)
    (four : let j := min Y.length choice.row.towerSize
      TowerLowerBound (j+big.length+1) 4 (frameFour (j+big.length+1))) :
    frameFive (tet (v+1)+e+big.length+1) ≤
      2*(ℓ+movesOf big (parkingMoves pre++parkingMoves mid++parkingMoves post))+1 := by
  have Kcap : 2*choice.row.pileSize ≤ 15000 := by cases choice <;> decide
  have near := Nat.le_trans crowd (Nat.le_trans Kcap (Nat.le_trans (show 15000 ≤ tri 4096 by decide) (tri_mono large)))
  have tracking := marked_tracking_cost P A X Y big unique sorted cross choice.row.towerSize
    pre mid post c mark₀ mark₁ start first last prefixValid middleLegal off suffixValid empty₀ empty₁
    finish beforeFirst afterLast ends
  have estimate := positive_tracking choice v e Y.length _ d E ℓ _ _ _ epos room positive near row budget
    spent roundTrip tracking
  apply split_lower_bound A X distinct _ four estimate
  have le := Nat.min_le_left Y.length choice.row.towerSize
  rw [tet]; omega

end Hanoi.Endgame
