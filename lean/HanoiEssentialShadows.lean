import HanoiShortTrips
import HanoiMoveCapacity

/-! Pass a bound on move counts from p pegs to p+1 by summing the
projections obtained by omitting one peg. -/
namespace Hanoi.EssentialShadows
open ShortTrips

variable {n p : Nat}

private def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_const {α : Type} (xs : List α) (k : Nat) :
    total xs (fun _ => k)=xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.add_mul] at ih ⊢; omega

private theorem total_mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)))

private theorem switch_sums {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  have add (g h : β → Nat) : total ys (fun y => g y+h y) = total ys g+total ys h := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [total] at ih ⊢; omega
  induction xs with
  | nil => change 0=total ys (fun _ => 0); rw [total_const,Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x)+total xs (fun a => total ys (f a)) =
      total ys (fun y => f x y+total xs (fun a => f a y))
    rw [add,ih]

private theorem map_get {α : Type} (xs : List α) : (List.finRange xs.length).map xs.get=xs := by
  apply List.ext_getElem
  · simp
  · intro i h h'; simp

private theorem sum_get {α : Type} (xs : List α) (f : α → Nat) :
    ((List.finRange xs.length).map (fun i => f (xs.get i))).sum=total xs f := by
  change ((List.finRange xs.length).map (f ∘ xs.get)).sum=_
  rw [← List.map_map,map_get]; rfl

private theorem total_counts (ds : List (Fin n)) (ms : List (Move n p)) (nd : ds.Nodup) :
    total ds (fun d => movesOf [d] ms) = movesOf ds ms := by
  induction ds with
  | nil => simp [total,movesOf]
  | cons d ds ih => rw [movesOf_cons ms d ds nd]; exact congrArg (_+·) (ih (List.nodup_cons.mp nd).2)

private theorem full_counts (ms : List (Move n p)) :
    total (List.finRange n) (fun d => movesOf [d] ms)=ms.length := by
  rw [total_counts _ ms ((Grosu.ranks_sorted n).imp (fun h => Fin.ne_of_lt h))]
  have all (d : Fin n) : d ∈ List.finRange n := List.mem_iff_get.mpr ⟨⟨d.val,by simp⟩,by simp⟩
  simp [movesOf,all]

theorem sum_frequencies (ms : List (Move n p)) :
    ((List.finRange n).map (fun d => movesOf [d] ms)).sum = ms.length := full_counts ms

/-- An individual disk with m moves contributes w(m) to the sum. -/
def WeightBound (p : Nat) (w : Nat → Nat) (K : Nat) := ∀ {n : Nat}
    (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
    (∀ d : Fin n, 0 < movesOf [d] ms) → ((List.finRange n).map (fun d => w (movesOf [d] ms))).sum ≤ K

private theorem project_weight {q : Nat} {w : Nat → Nat} {K : Nat} (bound : WeightBound q w K)
    (c : Board n p) (ms : List (Move n p)) (leg : LegalPath c ms) (ds : List (Fin n))
    (ord : ds.Pairwise (· < ·)) (vis : ∀ d ∈ ds, 0 < movesOf [d] ms)
    (S : Fin p → Prop) (name : Fin p → Fin q) (inj : ∀ a b, S a → S b → name a=name b → a=b)
    (safe : ∀ d ∈ ds, ∀ v ∈ itinerary d c ms, S v) :
    total ds (fun d => w (movesOf [d] ms)) ≤ K := by
  have valid : Throughout (fun u => ∀ i, S (u (ds.get i))) c ms := by
    apply throughout_of_prefixes
    intro xs ys eq i
    exact safe _ (List.get_mem ds i) _ (eq ▸ at_cut_mem _ c xs ys)
  obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts ds.get (Essential.order_get ds ord) S name inj c ms leg valid
  have b := bound _ zs lz (fun i => counts i ▸ vis _ (List.get_mem ds i))
  change total (List.finRange ds.length) (fun i => w (movesOf [i] zs)) ≤ K at b
  simp only [total,counts] at b
  rw [sum_get ds (fun d => w (movesOf [d] ms))] at b
  exact b

private theorem absent_weight {m : Nat} (pegs : List (Fin p)) (v : Fin p → Bool) :
    total pegs (fun a => if v a then m else 0) = (pegs.filter v).length*m := by
  induction pegs with
  | nil => simp [total]
  | cons a pegs ih => cases h : v a <;> simp [total,List.filter_cons,h,Nat.add_mul] at ih ⊢ <;> omega

private theorem one_omission (p : Nat) {w : Nat → Nat} {K : Nat} (bound : WeightBound (p+1) w K)
    (c : Board n (p+2)) (ms : List (Move n (p+2))) (leg : LegalPath c ms)
    (vis : ∀ d, 0 < movesOf [d] ms) (Q : Fin (p+2)) :
    total (List.finRange n) (fun d => if Q ∈ itinerary d c ms then 0 else w (movesOf [d] ms)) ≤ K := by
  let keep (d : Fin n) := decide (Q ∉ itinerary d c ms)
  have price := project_weight bound c ms leg ((List.finRange n).filter keep) ((Grosu.ranks_sorted n).filter keep)
    (fun d _ => vis d) (fun a => a ≠ Q) (omitPeg Q) (fun _ _ ha hb eq => omit_inj ha hb eq)
    (fun d hd v mem eq => of_decide_eq_true (List.mem_filter.mp hd).2 (eq ▸ mem))
  have account (ds : List (Fin n)) : total ds (fun d => if Q ∈ itinerary d c ms then 0 else w (movesOf [d] ms))
      = total (ds.filter keep) (fun d => w (movesOf [d] ms)) := by
    induction ds with
    | nil => rfl
    | cons d ds ih => by_cases e : Q ∈ itinerary d c ms <;> simp [total,keep,e] at ih ⊢ <;> omega
  rwa [account]

/-- An m-move disk visits at most m+1 pegs. Its weight is counted on
at least p+1-m projections when the original board has p+2 pegs. -/
theorem lift_weight (p : Nat) {w : Nat → Nat} {K : Nat} (bound : WeightBound (p+1) w K) :
    WeightBound (p+2) (fun m => (p+1-m)*w m) ((p+2)*K) := by
  intro n c ms leg vis
  let pegs := List.finRange (p+2)
  let ds := List.finRange n
  let reward (d : Fin n) (Q : Fin (p+2)) := if Q ∈ itinerary d c ms then 0 else w (movesOf [d] ms)
  have lower (d : Fin n) : (p+1-movesOf [d] ms)*w (movesOf [d] ms) ≤ total pegs (reward d) := by
    let seen (Q : Fin (p+2)) := decide (Q ∈ itinerary d c ms)
    have nd := ((Grosu.ranks_sorted (p+2)).filter seen).imp (fun h => Fin.ne_of_lt h)
    have used := Grosu.distinct_count (pegs.filter seen) (itinerary d c ms) nd
      (fun a h => of_decide_eq_true (List.mem_filter.mp h).2)
    rw [itinerary_length] at used
    have split := List.length_eq_countP_add_countP seen (l := pegs)
    simp only [List.countP_eq_length_filter] at split
    have eq : total pegs (reward d) = (pegs.filter (fun q => decide (¬seen q=true))).length*w (movesOf [d] ms) := by
      have h := absent_weight (m := w (movesOf [d] ms)) pegs (fun q => decide (¬seen q=true))
      simpa [reward,seen,ite_not] using h
    rw [eq]
    apply Nat.mul_le_mul_right
    have sz : pegs.length=p+2 := List.length_finRange
    omega
  have low := total_mono ds _ _ (fun d _ => lower d)
  rw [switch_sums ds pegs reward] at low
  have high := total_mono pegs _ (fun _ => K) (fun Q _ => one_omission p bound c ms leg vis Q)
  have sum : total pegs (fun _ => K) = (p+2)*K := by rw [total_const]; simp [pegs]
  exact Nat.le_trans low (sum ▸ high)

/-- Obtain a nonnegative per-disk weight from any supporting line of
slope a: delete all disks with count at least a before using the line. -/
theorem weight_of_line {a K : Nat} (line : ∀ h, EssentialLowerBound h p (a*h-K)) :
    WeightBound p (fun m => a-m) K := by
  intro n c ms leg vis
  let keep (d : Fin n) := decide (movesOf [d] ms < a)
  let ds := (List.finRange n).filter keep
  obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts ds.get
    (Essential.order_get ds ((Grosu.ranks_sorted n).filter _)) (fun _ => True) id (fun _ _ _ _ eq => eq)
    c ms leg (Essential.everywhere _ _ (fun _ _ => trivial))
  have low := line ds.length _ zs lz (fun i => by
    obtain ⟨m,mem,e⟩ := List.countP_pos_iff.mp (show 0 < movesOf [i] zs from counts i ▸ vis _)
    exact ⟨m,mem,by simpa using e⟩)
  have count := full_counts zs
  simp only [total,counts] at count
  rw [sum_get ds (fun d => movesOf [d] ms)] at count
  have account (xs : List (Fin n)) :
      total xs (fun d => a-movesOf [d] ms) + total (xs.filter keep) (fun d => movesOf [d] ms)
        = a * (xs.filter keep).length := by
    induction xs with
    | nil => simp [total]
    | cons d xs ih =>
      by_cases e : movesOf [d] ms<a
      · simp [keep,e,total,Nat.mul_add] at ih ⊢; omega
      · simp [keep,e,total,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt e)] at ih ⊢; omega
  have paid := account (List.finRange n)
  change total (List.finRange n) _+total ds _=a*ds.length at paid
  change total ds _=zs.length at count
  change total (List.finRange n) (fun d => a-movesOf [d] ms) ≤ K
  omega

theorem four_weight (metric : Grosu.BouschDistance) : WeightBound 4 (fun m => 4-m) 26 := by
  apply weight_of_line
  intro h c ms leg all
  by_cases room : 3 ≤ h
  · have lower := Grosu.four_essential_of_bousch metric h room c ms leg all
    have support := FrameLevels.four_support 4 h
    change 49+16*h ≤ frameFour h+160 at support
    omega
  · omega

theorem five_shadow (metric : Grosu.BouschDistance) :
    WeightBound 5 (fun m => (4-m)*(4-m)) 130 := lift_weight 3 (four_weight metric)


open FrameLevels IntervalBound

private def projectedWeight : Nat → Nat → Nat
  | 0, m => 4-m
  | r+1, m => (r+4-m)*projectedWeight r m

private theorem pairs_lift (r : Nat) : tri (r+4)*(r+3)=(r+5)*tri (r+3) := by
  have twice := twice_tri (r+3)
  rw [tri_succ (r+3)]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at twice ⊢
  rw [Nat.mul_comm (tri (r+3)) r]
  omega

private theorem triple_size (j : Nat) : 3*tet j=tri (j+1)*j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have twice := twice_tri (j+1)
    rw [tet,tri_succ (j+1)]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at twice ih ⊢
    omega

private theorem triples_lift (r : Nat) : tet (r+3)*(r+2)=(r+5)*tet (r+2) := by
  have three := triple_size (r+2)
  rw [tet]
  simp only [Nat.add_mul,Nat.mul_add] at three ⊢
  rw [Nat.mul_comm (tet (r+2)) r]
  omega

private theorem projected_bound (metric : Grosu.BouschDistance) (r : Nat) :
    WeightBound (r+4) (projectedWeight r)
      (tri (r+3)*projectedWeight r 1 + tet (r+2)*projectedWeight r 2) := by
  induction r with
  | zero => exact four_weight metric
  | succ r ih =>
    have eq : tri (r+4)*projectedWeight (r+1) 1 + tet (r+3)*projectedWeight (r+1) 2 =
        (r+5)*(tri (r+3)*projectedWeight r 1 + tet (r+2)*projectedWeight r 2) := by
      rw [Nat.mul_add (r+5)]
      simp only [projectedWeight,show r+4-1=r+3 by omega,show r+4-2=r+2 by omega,
        ←Nat.mul_assoc,pairs_lift,triples_lift]
    rw [show r+1+3=r+4 by omega,show r+1+2=r+3 by omega,eq]
    intro n c ms leg vis
    exact lift_weight (r+3) ih c ms leg vis

private theorem third_weight (r : Nat) : 0 < projectedWeight r 3 := by
  induction r with
  | zero => decide
  | succ r ih => exact Nat.mul_pos (by omega) ih

private def onePrice (r : Nat) := 3*tri (r+1)
private def twoPrice (r : Nat) := 2*(r+1)

/-- The four-peg projection coefficients on r+4 pegs, with the common
factor r! removed. -/
private def price (r m : Nat) :=
  if m=1 then onePrice r else if m=2 then twoPrice r else if m=3 then 1 else 0

private theorem normalized_prices (r : Nat) :
    projectedWeight r 1 = onePrice r*projectedWeight r 3 ∧
    projectedWeight r 2 = twoPrice r*projectedWeight r 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have step : tri (r+2)*(r+1)=(r+3)*tri (r+1) := by
      have h := twice_tri (r+1)
      rw [tri_succ (r+1)]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
      rw [Nat.mul_comm (tri (r+1)) r]; omega
    simp only [projectedWeight,show r+4-1=r+3 by omega,show r+4-2=r+2 by omega,
      show r+4-3=r+1 by omega,ih.1,ih.2,onePrice,twoPrice]
    constructor
    · calc
        _ = 3*((r+3)*tri (r+1))*projectedWeight r 3 := by ac_rfl
        _ = _ := by rw [←step]; ac_rfl
    · ac_rfl

private theorem normalized_weight (metric : Grosu.BouschDistance) (r : Nat) :
    WeightBound (r+4) (price r) (tri (r+3)*onePrice r+tet (r+2)*twoPrice r) := by
  intro n board ms legal pos
  let z := projectedWeight r 3
  have prev := projected_bound metric r board ms legal pos
  have terms (m : Nat) : price r m*z ≤ projectedWeight r m := by
    by_cases one : m=1
    · subst m; exact Nat.le_of_eq (normalized_prices r).1.symm
    by_cases two : m=2
    · subst m; exact Nat.le_of_eq (normalized_prices r).2.symm
    by_cases three : m=3 <;> simp [price,one,two,three,z]
  let ds := List.finRange n
  let w (d : Fin n) := price r (movesOf [d] ms)
  have scale (xs : List (Fin n)) : total xs w*z=total xs (fun d => w d*z) := by
    induction xs with
    | nil => simp [total]
    | cons d xs ih => simp [total,Nat.add_mul] at ih ⊢; omega
  have atMost := total_mono ds _ _ (fun d _ => terms (movesOf [d] ms))
  change total ds (fun d => w d*z) ≤ _ at atMost
  rw [←scale] at atMost
  have paid := Nat.le_trans atMost prev
  simp only [(normalized_prices r).1,(normalized_prices r).2,←Nat.mul_assoc,←Nat.add_mul] at paid
  exact Nat.le_of_mul_le_mul_right paid (third_weight r)

/-- For p=r+4 this is 3 choose(p-2,2) - 2(p-3). -/
def correction (r : Nat) := onePrice r-twoPrice r

private theorem correction_spec (r : Nat) :
    correction r + twoPrice r = onePrice r ∧ twoPrice r ≤ correction r+1 ∧ 0 < correction r := by
  have gap : 4*(r+1) ≤ 3*tri (r+1)+1 := by
    induction r with
    | zero => decide
    | succ r ih => rw [tri_succ (r+1)]; omega
  unfold correction onePrice twoPrice
  omega

private theorem price_sum {α : Type} (ds : List α) (m : α → Nat) (pos : ∀ d ∈ ds, 0 < m d) (r : Nat) :
    let k := correction r
    (3*k+1)*ds.length ≤ k*total ds m + total ds (fun d => price r (m d)) +
      (k+1-twoPrice r)*(ds.filter (fun d => decide (m d≤2))).length := by
  let k := correction r
  have spec := correction_spec r
  change k+twoPrice r=onePrice r ∧ twoPrice r≤k+1 ∧ 0<k at spec
  have unit (v : Nat) (positive : 0<v) :
      3*k+1 ≤ k*v+price r v+(if v≤2 then k+1-twoPrice r else 0) := by
    by_cases one : v=1
    · subst v; simp [price]; omega
    by_cases two : v=2
    · subst v; simp [price]; omega
    by_cases three : v=3
    · subst v; simp [price]; omega
    have high : 4≤v := by omega
    have bigger := Nat.mul_le_mul_left k high
    simp [price,one,two,three,show ¬v≤2 by omega]; omega
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have rest := ih (fun i hi => pos i (List.mem_cons_of_mem _ hi))
    have here := unit (m d) (pos d List.mem_cons_self)
    dsimp only at rest ⊢
    change 3*correction r+1 ≤ correction r*m d+price r (m d)+_ at here
    by_cases cheap : m d≤2 <;> simp [List.filter_cons,cheap,total,Nat.mul_add,k] at here rest ⊢ <;> omega

/-- On p=r+4 pegs, every essential path with N disks and L moves
satisfies (3k+1)N ≤ k L + (k+1)J + k E. -/
theorem all_peg_line (metric : Grosu.BouschDistance) (r n : Nat)
    (board : Board n (r+4)) (ms : List (Move n (r+4))) (leg : LegalPath board ms)
    (all : ∀ d : Fin n, ∃ m ∈ ms, m.1=d) :
    let k := correction r
    (3*k+1)*n ≤ k*ms.length+(k+1)*tet (r+3)+k*tri (r+3) := by
  have pos (d : Fin n) : 0 < movesOf [d] ms := by
    obtain ⟨v,mem,eq⟩ := all d
    exact List.countP_pos_iff.mpr ⟨v,mem,by simp [eq]⟩
  let cheap := (List.finRange n).filter (fun d => decide (movesOf [d] ms≤2))
  have cap : cheap.length ≤ tet (r+3) := capacity (r+3) board ms leg _ ((Grosu.ranks_sorted n).filter _)
    (fun d hd => ⟨pos d,of_decide_eq_true (List.mem_filter.mp hd).2⟩)
  have sh := normalized_weight metric r board ms leg pos
  have pay := price_sum (List.finRange n) (fun d => movesOf [d] ms) (fun d _ => pos d) r
  dsimp only at pay ⊢
  rw [List.length_finRange,full_counts] at pay
  let k := correction r
  change (3*k+1)*n ≤ k*ms.length+total _ (fun d => price r (movesOf [d] ms))+(k+1-twoPrice r)*cheap.length at pay
  change total _ (fun d => price r (movesOf [d] ms)) ≤ _ at sh
  have priceBound := Nat.add_le_add (Nat.add_le_add_left sh (k*ms.length)) (Nat.mul_le_mul_left (k+1-twoPrice r) cap)
  have h := Nat.le_trans pay priceBound
  obtain ⟨left,right,_⟩ := correction_spec r
  change k+twoPrice r=onePrice r at left
  change twoPrice r ≤ k+1 at right
  have balance : (k+1-twoPrice r)+twoPrice r=k+1 := Nat.sub_add_cancel right
  rw [←left,Nat.mul_add] at h
  change (3*k+1)*n ≤ k*ms.length+(k+1)*tet (r+3)+k*tri (r+3)
  rw [←balance,Nat.add_mul,show tet (r+3)=tet (r+2)+tri (r+3) by rfl]
  rw [show tet (r+3)=tet (r+2)+tri (r+3) by rfl] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm (tri (r+3)) k,Nat.mul_comm (tri (r+3)) (twoPrice r),
    Nat.mul_comm (tet (r+2)) (twoPrice r)] at h ⊢
  omega

/-- At J+t disks the gain over the supporting line of slope three is
at least the ceiling of t/k, where k=3 choose(p-2,2)-2(p-3). -/
theorem offset_bound (metric : Grosu.BouschDistance) (r t : Nat) :
    let J := tet (r+3)
    let k := correction r
    EssentialLowerBound (J+t) (r+4) (2*J-tri (r+3)+3*t+(t+(k-1))/k) := by
  let J := tet (r+3)
  let E := tri (r+3)
  let k := correction r
  let base := 2*J-E+3*t
  change EssentialLowerBound (J+t) (r+4) (base+(t+(k-1))/k)
  have fit : E ≤ J := Nat.le_add_left _ _
  have positive : 0 < k := (correction_spec r).2.2
  intro c ms leg all
  have line := all_peg_line metric r (J+t) c ms leg all
  change (3*k+1)*(J+t) ≤ k*ms.length+(k+1)*J+k*E at line
  have balance : base+E=2*J+3*t := by dsimp [base]; omega
  have scaled := congrArg (k*·) balance
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,
    show ∀ a, k*(2*a)=2*k*a by intro a; ac_rfl,
    show ∀ a, k*(3*a)=3*k*a by intro a; ac_rfl,
    show ∀ a, 2*k*a=k*a+k*a by intro a; rw [Nat.mul_assoc]; omega,
    show ∀ a, 3*k*a=k*a+k*a+k*a by intro a; rw [Nat.mul_assoc]; omega] at line scaled
  have charged : k*base+t ≤ k*ms.length := by omega
  have room := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) charged) positive
  have split : k*(ms.length-base)+k*base=k*ms.length := by rw [←Nat.mul_add,Nat.sub_add_cancel room]
  have enough : (t+(k-1))/k < ms.length-base+1 := by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (ms.length-base) k]
    omega
  change base+(t+(k-1))/k ≤ ms.length
  omega

/-- Beyond the last size attained with one- and two-move disks, the
slope-three line must be missed by at least one full move. -/
theorem beyond_capacity (metric : Grosu.BouschDistance) (r n : Nat) (above : tet (r+3)<n) :
    EssentialLowerBound n (r+4) (3*n+1-tri (r+3)-tet (r+3)) := by
  let J := tet (r+3)
  let k := correction r
  let t := n-J
  have pos : 0<k := (correction_spec r).2.2
  have room : J+t=n := by dsimp [J,t]; omega
  have extra : 1 ≤ (t+(k-1))/k := by
    apply Nat.le_of_not_gt; intro small
    have := (Nat.div_lt_iff_lt_mul pos).mp small
    dsimp [t,J] at this
    simp only [Nat.one_mul] at this
    omega
  have lower := offset_bound metric r t
  change EssentialLowerBound (J+t) (r+4) (2*J-tri (r+3)+3*t+(t+(k-1))/k) at lower
  rw [room] at lower
  intro c ms leg all
  have h := lower c ms leg all
  change 3*n+1-tri (r+3)-J ≤ ms.length
  omega

theorem five_line (metric : Grosu.BouschDistance) (n : Nat) :
    EssentialLowerBound n 5 ((16*n+4-170)/5) := by
  intro c ms leg all
  have bound := all_peg_line metric 1 n c ms leg all
  change 16*n ≤ 5*ms.length+120+50 at bound
  omega

theorem five_peg_42 (metric : Grosu.BouschDistance) : EssentialLowerBound 42 5 101 :=
  five_line metric 42

theorem fourth_intercept (i : Nat) :
    Propagation.base i 4+2*(i+3)+4*tri (i+2) = 8*tet (i+2)+1 := by
  induction i with
  | zero => simp [Propagation.base,tet,tri]
  | succ i ih =>
    obtain ⟨_,_,_,_,s,b⟩ := Propagation.early_levels (i+1)
    rw [s] at b
    rw [Propagation.base]
    change 2*Propagation.base (i+1) 3+Propagation.base i 4+2*(i+4)+4*tri (i+3) =
      8*(tet (i+2)+tri (i+3))+1
    change Propagation.base (i+1) 3+2*(i+4)=4*tri (i+3)+1 at b
    have tr : tri (i+3)=tri (i+2)+(i+3) := by rw [tri_succ (i+2)]; omega
    omega

/-- The constructive upper bound on the whole next linear piece. -/
theorem offset_upper (r t : Nat) (room : t ≤ Propagation.width (r+1) 4) :
    ChangingPath (tet (r+3)+t) (r+4) (2*tet (r+3)+4*t-tri (r+3)) := by
  let J := tet (r+3)
  obtain ⟨f,path,price⟩ := Propagation.essential_frame_upper (r+1) 2 t room
  have start : Propagation.start (r+1) 4=J := Propagation.cubic_start (r+1)
  change ChangingPath (Propagation.start (r+1) 4+t) (r+4) f at path
  rw [start] at path
  change 4*f+1 ≤ Propagation.base (r+1) 4+16*t+2*(r+4) at price
  have base := fourth_intercept (r+1)
  change Propagation.base (r+1) 4+2*(r+4)+4*tri (r+3)=8*J+1 at base
  intro hole
  obtain ⟨c,d,empty,moved,reach⟩ := path hole
  exact ⟨c,d,empty,moved,reach.weaken (by change f ≤ 2*J+4*t-tri (r+3); omega)⟩

/-- The first disk past J=choose(p+1,3) costs four additional moves. -/
theorem first_after_capacity (metric : Grosu.BouschDistance) (r : Nat) :
    let J := tet (r+3)
    let G := 2*J+4-tri (r+3)
    EssentialLowerBound (J+1) (r+4) G ∧ ChangingPath (J+1) (r+4) G := by
  let J := tet (r+3)
  let G := 2*J+4-tri (r+3)
  have low := beyond_capacity metric r (J+1) (Nat.lt_succ_self J)
  rw [show 3*(J+1)+1-tri (r+3)-tet (r+3)=G by dsimp [J,G]; omega] at low
  exact ⟨low,offset_upper r 1 (Propagation.width_pos _ _)⟩

theorem five_peg_21 (metric : Grosu.BouschDistance) :
    EssentialLowerBound 21 5 34 ∧ ChangingPath 21 5 34 := first_after_capacity metric 1

open Essential in
private theorem has_move (d : Fin n) (ms : List (Move n p)) :
    0 < movesOf [d] ms ↔ Visits ms d := by
  constructor
  · intro h; obtain ⟨m,hm,e⟩ := List.countP_pos_iff.mp h
    exact ⟨m,hm,by simpa using e⟩
  · rintro ⟨m,hm,e⟩; exact List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩

private theorem stack_with_visit {a K h : Nat} (bound : MoveCapacity.Capacity p a K)
    (board : Board n p) (ms : List (Move n p)) (leg : LegalPath board ms)
    (f : Fin (h+1) → Fin n) (ord : ∀ i j, i<j → f i<f j) (A : Fin p) (onA : ∀ i, board (f i)=A)
    (cap : ∀ i, movesOf [f i] ms≤a) (hit : 0<movesOf [f (Fin.last h)] ms) : h ≤ K := by
  obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts f ord (fun _ => True) id
    (fun _ _ _ _ eq => eq) board ms leg (Essential.everywhere _ _ (by intros; trivial))
  rw [show id ∘ board ∘ f=fun _ => A by funext i; exact onA i] at lz
  let b := Fin.last h
  have visits := (has_move b zs).mp ((counts b).symm ▸ hit)
  obtain ⟨pre,X,post,rfl,idle⟩ := first_disk_move b zs visits
  obtain ⟨left,right⟩ := (legalPath_append ..).mp lz
  have src := run_stationary (fun _ => A) b pre idle
  apply MoveCapacity.project_bound bound A X (by simpa [src] using right.1.1) pre left
    (fun i : Fin h => i.castSucc) (fun _ _ lt => lt)
  · intro i; simpa [src] using right.1.2 i.castSucc (Fin.castSucc_lt_last i)
  · intro i
    have full := cap i.castSucc
    rw [←counts] at full
    rw [movesOf_append] at full; omega

/-- Transfer any per-disk cap for a two-empty-peg evacuation to a
free-endpoint essential path. At a largest-disk move the other disks
form at most k piles. The bottom of each pile moves on some side. -/
theorem capacity_from_evacuation {k a K : Nat} (bound : MoveCapacity.Capacity (k+2) a K)
    (board : Board n (k+2)) (ms : List (Move n (k+2))) (leg : LegalPath board ms)
    (all : ∀ d, Essential.Visits ms d) (cap : ∀ d, movesOf [d] ms≤a) : n≤1+k*(K+1) := by
  cases n with
  | zero => omega
  | succ h =>
    let b := Fin.last h
    obtain ⟨xs,X,ys,rfl,_⟩ := first_disk_move b ms (all b)
    let cut := run board xs
    let right := (b,X)::ys
    obtain ⟨ll,lr⟩ := (legalPath_append ..).mp leg
    obtain ⟨back,lb,_,_,rev⟩ := path_backwards_counts board xs ll
    have counts (d) : movesOf [d] back=movesOf [d] xs := by simpa only [MoveCapacity.count_as_beq] using rev d
    have split (d) : movesOf [d] back + movesOf [d] right = movesOf [d] (xs++right) := by rw [counts,movesOf_append]
    have joint (d) : movesOf [d] back+movesOf [d] right≤a := (split d).symm ▸ cap d
    have ax : cut b ≠ X := lr.1.1
    obtain ⟨pegs,size,_,_,spec⟩ := MoveCapacity.other_pegs _ _ ax
    let group (P : Fin (k+2)) := (List.finRange h).filter (fun d => cut d.castSucc == P)
    have each (P : Fin (k+2)) : (group P).length ≤ K+1 := by
      let ds := group P
      let f (i : Fin ds.length) := (ds.get i).castSucc
      have ord : ∀ i j, i<j → f i<f j := Essential.order_get ds ((Grosu.ranks_sorted h).filter _)
      have onP (i) : cut (f i)=P := beq_iff_eq.mp (List.mem_filter.mp (List.get_mem ds i)).2
      suffices general : ∀ s (g : Fin s → Fin (h+1)), (∀ i j, i<j → g i<g j) →
          (∀ i, cut (g i)=P) → s≤K+1 from general _ f ord onP
      intro s g order same
      cases s with
      | zero => omega
      | succ s =>
        let d := g (Fin.last s)
        have total := (has_move d (xs++right)).mpr (all d)
        by_cases moved : 0<movesOf [d] back
        · have lo := stack_with_visit bound cut back lb g order P same
              (fun i => by have := joint (g i); omega) moved
          omega
        · have other : 0<movesOf [d] right := by have := split d; omega
          have lo := stack_with_visit bound cut right lr g order P same
              (fun i => by have := joint (g i); omega) other
          omega
    have cover := Grosu.distinct_count (List.finRange h) (pegs.flatMap group) ((Grosu.ranks_sorted h).imp Fin.ne_of_lt)
      (fun d hd => List.mem_flatMap.mpr ⟨_,(spec _).mpr (lr.1.2 d.castSucc (Fin.castSucc_lt_last d)),
        List.mem_filter.mpr ⟨hd,beq_self_eq_true _⟩⟩)
    have total := MoveCapacity.flat_bound group pegs (K+1) (fun P _ => each P)
    rw [List.length_finRange] at cover
    rw [size] at total
    omega

/-- Other disks may have any move counts, including zero. -/
theorem count_with_cap {k a K : Nat} (bound : MoveCapacity.Capacity (k+2) a K)
    (board : Board n (k+2)) (ms : List (Move n (k+2))) (leg : LegalPath board ms)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (cap : ∀ d ∈ ds, 0 < movesOf [d] ms ∧ movesOf [d] ms≤a) : ds.length≤1+k*(K+1) := by
  obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts ds.get (Essential.order_get ds sorted)
    (fun _ => True) id (fun _ _ _ _ eq => eq) board ms leg (Essential.everywhere _ _ (by intros; trivial))
  exact capacity_from_evacuation bound _ zs lz
    (fun i => (has_move i zs).mp ((counts i).symm ▸ (cap _ (List.get_mem ds i)).1))
    (fun i => (counts i).symm ▸ (cap _ (List.get_mem ds i)).2)

theorem pay_if_heavy {p a H G : Nat} (lower : EssentialLowerBound H p G)
    (c : Board (H+1) p) (ms : List (Move (H+1) p)) (leg : LegalPath c ms)
    (all : ∀ d, Essential.Visits ms d) (large : ∃ d, a ≤ movesOf [d] ms) :
    G+a ≤ ms.length := by
  let n := H+1
  obtain ⟨d,paid⟩ := large
  let ds := (List.finRange n).erase d
  have nd : (List.finRange n).Nodup := (Grosu.ranks_sorted n).imp Fin.ne_of_lt
  have mem : d ∈ List.finRange n := List.mem_iff_get.mpr ⟨⟨d.val,by simp [n]⟩,by simp [n]⟩
  have size : ds.length=H := by simp only [ds,List.length_erase_of_mem mem,List.length_finRange,n]; omega
  obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts ds.get
    (Essential.order_get ds ((Grosu.ranks_sorted n).sublist (List.erase_sublist ..))) (fun _ => True) id
    (fun _ _ _ _ eq => eq) c ms leg (Essential.everywhere _ _ (by intros; trivial))
  have lo : EssentialLowerBound ds.length p G := size.symm ▸ lower
  have price := lo _ zs lz (fun i => (has_move i zs).mp ((counts i).symm ▸ (has_move _ ms).mpr (all _)))
  have sum := full_counts zs
  simp only [total,counts] at sum
  rw [sum_get ds (fun j => movesOf [j] ms),total_counts _ ms (nd.erase d)] at sum
  change movesOf ds ms=zs.length at sum
  have room : movesOf (d::ds) ms ≤ ms.length := List.countP_le_length
  have gone : d ∉ ds := fun h => (nd.mem_erase_iff.mp h).1 rfl
  rw [movesOf_cons ms d ds (List.nodup_cons.mpr ⟨gone,nd.erase d⟩)] at room
  omega

/-- If the lower bound is known one disk earlier, only the paths with
every frequency below the proposed increment need testing. -/
theorem step_under_cap {p a H G : Nat} (lower : EssentialLowerBound H p G)
    (test : ∀ (c : Board (H+1) p) (ms : List (Move (H+1) p)), LegalPath c ms →
      (∀ d, Essential.Visits ms d) → (∀ d, movesOf [d] ms < a) → G+a ≤ ms.length) :
    EssentialLowerBound (H+1) p (G+a) := by
  intro c ms leg all
  let n := H+1
  by_cases small : ∀ d, movesOf [d] ms < a
  · exact test c ms leg all small
  have large : ∃ d : Fin n, a ≤ movesOf [d] ms := by
    apply Classical.byContradiction
    exact fun no => small (fun d => Nat.lt_of_not_ge (fun h => no ⟨d,h⟩))
  exact pay_if_heavy lower c ms leg all large

/-- After this capacity is exhausted, each additional disk costs at
least a+1 moves. Delete a disk exceeding the cap and replay all others. -/
theorem continue_after_cap {p a H G : Nat}
    (capacity : ∀ {n} (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
      (∀ d, Essential.Visits ms d) → (∀ d, movesOf [d] ms≤a) → n≤H)
    (lower : EssentialLowerBound H p G) (t : Nat) : EssentialLowerBound (H+t) p (G+(a+1)*t) := by
  induction t with
  | zero => simpa using lower
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc G]
    apply step_under_cap ih
    intro c ms leg all small
    have := capacity c ms leg all (fun d => Nat.le_of_lt_succ (small d))
    omega

/-- Every disk beyond the pair-and-triple capacity costs at least three
additional moves, given any lower bound at or beyond the boundary. -/
theorem three_moves_after_boundary {k H G : Nat} (room : tet k ≤ H)
    (lower : EssentialLowerBound H (k+1) G) (t : Nat) : EssentialLowerBound (H+t) (k+1) (G+3*t) := by
  apply continue_after_cap (a := 2) _ lower t
  intro n c ms leg all cheap
  have cap := ShortTrips.capacity k c ms leg (List.finRange n) (Grosu.ranks_sorted n)
    (fun d _ => ⟨(has_move _ ms).mpr (all d),cheap d⟩)
  rw [List.length_finRange] at cap
  exact Nat.le_trans cap room

/-- On p=k+2 pegs the increment is at least four after
1+(p-2) choose(p,2) disks. -/
theorem four_moves_after_stack_bound {k H G : Nat} (room : 1+k*tri (k+1) ≤ H)
    (lower : EssentialLowerBound H (k+2) G) (t : Nat) : EssentialLowerBound (H+t) (k+2) (G+4*t) := by
  have bound : MoveCapacity.Capacity (k+2) 3 (tri (k+1)-1) := by
    intro n; exact MoveCapacity.dyadic_capacity k 0
  apply continue_after_cap (a := 3) _ lower t
  intro n c ms leg all cap
  have size := capacity_from_evacuation bound c ms leg all cap
  have pos : 1 ≤ tri (k+1) := by rw [IntervalBound.tri_succ]; omega
  rw [Nat.sub_add_cancel pos] at size
  exact Nat.le_trans size room

theorem five_peg_42_without_metric : EssentialLowerBound 42 5 107 :=
  four_moves_after_stack_bound (k := 3) (by decide) (ShortTrips.three_move_line 31 4) 11

theorem five_peg_42_stack (metric : Grosu.BouschDistance) : EssentialLowerBound 42 5 110 :=
  four_moves_after_stack_bound (k := 3) (by decide) (five_line metric 31) 11

/-- A finite alternative to the four-peg metric input for the same
110-move bound. Each of the eight disks from 23 to 31 costs at least
three, and each of the eleven from 31 to 42 costs at least four. -/
theorem five_peg_42_from_23 (lower : EssentialLowerBound 23 5 42) : EssentialLowerBound 42 5 110 :=
  four_moves_after_stack_bound (k := 3) (H := 31) (by decide)
    (three_moves_after_boundary (k := 4) (by decide) lower 8) 11

/-- A bound on the sum of the truncated savings gives a supporting
line at every disk count, including counts below its intercept. -/
theorem line_of_weight {a K : Nat} (bound : WeightBound p (fun m => a-m) K) (n : Nat) :
    EssentialLowerBound n p (a*n-K) := by
  intro c ms leg all
  have high := bound c ms leg (fun d => (has_move d ms).mpr (all d))
  change total (List.finRange n) (fun d => a-movesOf [d] ms) ≤ K at high
  have count (ds : List (Fin n)) : a*ds.length ≤
      total ds (fun d => movesOf [d] ms) + total ds (fun d => a-movesOf [d] ms) := by
    induction ds with
    | nil => simp [total]
    | cons d xs ih =>
      change a*(xs.length+1) ≤ (movesOf [d] ms+total xs _) + ((a-movesOf [d] ms)+total xs _)
      rw [Nat.mul_succ]
      omega
  have low := count (List.finRange n)
  rw [List.length_finRange,full_counts] at low
  omega

/-- A cap of ten disks with at most three moves on four pegs would
give the whole next linear piece on five pegs by one-peg omission. -/
theorem five_fourth_level_of_four_cap
    (cap : WeightBound 4 (fun m => if m ≤ 3 then 1 else 0) 10) (t : Nat) (room : t ≤ 15) :
    EssentialLowerBound (20+t) 5 (30+4*t) ∧ ChangingPath (20+t) 5 (30+4*t) := by
  have bound : WeightBound 5 (fun m => (4-m)*(if m ≤ 3 then 1 else 0)) 50 :=
    lift_weight 3 (w := fun m => if m ≤ 3 then 1 else 0) (K := 10) cap
  have eq (m : Nat) : (4-m)*(if m ≤ 3 then 1 else 0) = 4-m := by
    by_cases h : m ≤ 3
    · simp [h]
    · simp [h]; omega
  simp only [eq] at bound
  have low := line_of_weight (a := 4) (K := 50) (p := 5) bound (20+t)
  rw [show 4*(20+t)-50=30+4*t by omega] at low
  have fit : t ≤ Propagation.width 2 4 := by simpa [Propagation.width] using room
  have up := offset_upper 1 t fit
  change ChangingPath (20+t) 5 (40+4*t-10) at up
  rw [show 40+4*t-10=30+4*t by omega] at up
  exact ⟨low,up⟩

/-- Finite question on exactly b+1 disks. Initial and final boards
are arbitrary. Only the number of moves of each disk is bounded. -/
def Excluded (p a b : Nat) : Prop :=
  ∀ (c : Board (b+1) p) (ms : List (Move (b+1) p)), LegalPath c ms →
    (∀ d, 0 < movesOf [d] ms) → (∀ d, movesOf [d] ms ≤ a) → False

theorem Excluded.bound {a b : Nat} (cap : Excluded p a b) :
    WeightBound p (fun m => if m ≤ a then 1 else 0) b := by
  intro n c ms leg vis
  let keep (d : Fin n) := decide (movesOf [d] ms ≤ a)
  let ds := (List.finRange n).filter keep
  have len : ds.length ≤ b := by
    apply Classical.byContradiction
    intro many
    let f : Fin (b+1) → Fin n := fun i => ds.get (Fin.castLE (by omega) i)
    have good (i) : movesOf [f i] ms ≤ a :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem ds _)).2
    have order (i j) (lt : i < j) : f i < f j :=
      Essential.order_get ds ((Grosu.ranks_sorted n).filter _) _ _ lt
    obtain ⟨zs,lz,_,_,counts⟩ := Essential.replay_counts f order (fun _ => True)
      id (fun _ _ _ _ eq => eq) c ms leg (Essential.everywhere _ _ (by intros; trivial))
    exact cap _ zs lz (fun i => (counts i).symm ▸ vis (f i)) (fun i => (counts i).symm ▸ good i)
  have eq := absent_weight (m := 1) (List.finRange n) keep
  simpa [ds,total,keep] using Nat.le_trans (Nat.le_of_eq eq) (by simpa using len : ds.length*1 ≤ b)

/-- A cap on one fewer peg suffices even though the lifted weights
are no longer proportional to the savings. Mix in the single-move bound. -/
theorem fourth_weight_of_cap (r : Nat) (cap : Excluded (r+4) 3 (tet (r+3))) :
    WeightBound (r+5) (fun m => 4-m) (2*tet (r+4)+tri (r+4)) := by
  let w (m : Nat) := (r+4-m)*(if m ≤ 3 then 1 else 0)
  have lifted : WeightBound (r+5) w ((r+5)*tet (r+3)) :=
    lift_weight (r+3) (w := fun m => if m ≤ 3 then 1 else 0) (K := tet (r+3)) cap.bound
  have single : WeightBound (r+5) (fun m => 2-m) (tri (r+4)) :=
    weight_of_line (a := 2) (K := tri (r+4)) (fun n => Grosu.twice_minus_pairs n (r+4))
  have price (m : Nat) (pos : 0 < m) : (r+2)*(4-m) ≤ 2*w m + r*(2-m) := by
    rcases (show m=1 ∨ m=2 ∨ m=3 ∨ 4 ≤ m by omega) with rfl|rfl|rfl|h
    · simp [w]; omega
    · simp [w]; omega
    · simp [w]; omega
    · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]; exact Nat.zero_le _
  have eq : (r+2)*(2*tet (r+4)+tri (r+4)) = 2*((r+5)*tet (r+3))+r*tri (r+4) := by
    have triple : 3*tet (r+3)=tri (r+4)*(r+3) := triple_size (r+3)
    rw [show tet (r+4)=tet (r+3)+tri (r+4) from rfl]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at triple ⊢
    rw [Nat.mul_comm (tri (r+4)) r] at triple
    simp only [← Nat.mul_assoc r 2,Nat.mul_comm r 2,Nat.mul_assoc 2 r]
    omega
  intro n c ms leg vis
  let m (d : Fin n) := movesOf [d] ms
  have sum (ds : List (Fin n)) :
      (r+2)*total ds (fun d => 4-m d) ≤ 2*total ds (fun d => w (m d)) + r*total ds (fun d => 2-m d) := by
    induction ds with
    | nil => simp [total]
    | cons d ds ih =>
      have point := price (m d) (vis d)
      simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r+2 by omega)
  rw [eq]
  exact Nat.le_trans (sum _) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (lifted c ms leg vis)) (Nat.mul_le_mul_left _ (single c ms leg vis)))

/-- Count the same disk family over all omissions of one peg within B.
Unlike lift_weight, disk properties here refer to the original path. -/
theorem sum_omit_in_place (c : Board n p) (ms : List (Move n p))
    (B : List (Fin p)) (nd : B.Nodup) (ds : List (Fin n)) (w : Fin n → Nat) (K : Nat)
    (bound : ∀ a ∈ B, ((ds.filter (fun d => decide (a ∉ itinerary d c ms))).map w).sum ≤ K) :
    (ds.map (fun d => (B.length - (movesOf [d] ms + 1)) * w d)).sum ≤ B.length * K := by
  let reward (d : Fin n) (a : Fin p) := if a ∉ itinerary d c ms then w d else 0
  have low (d : Fin n) : (B.length - (movesOf [d] ms + 1)) * w d ≤ total B (reward d) := by
    let seen (a : Fin p) := decide (a ∈ itinerary d c ms)
    have used := Grosu.distinct_count (B.filter seen) (itinerary d c ms) (nd.filter _)
      (fun a h => of_decide_eq_true (List.mem_filter.mp h).2)
    rw [itinerary_length] at used
    have split := List.length_eq_countP_add_countP seen (l := B)
    simp only [List.countP_eq_length_filter] at split
    have eq : total B (reward d) = (B.filter (fun a => decide (¬seen a=true))).length * w d := by
      simpa [reward,seen] using absent_weight (m := w d) B (fun a => decide (¬seen a=true))
    rw [eq]
    exact Nat.mul_le_mul_right _ (by omega)
  have high (a : Fin p) (ha : a ∈ B) : total ds (fun d => reward d a) ≤ K := by
    have eq (xs : List (Fin n)) : total xs (fun d => reward d a) =
        ((xs.filter (fun d => decide (a ∉ itinerary d c ms))).map w).sum := by
      induction xs with
      | nil => rfl
      | cons d xs ih => by_cases h : a ∈ itinerary d c ms <;>
          simp [total,reward,List.filter_cons,h] at ih ⊢ <;> omega
    rw [eq]
    exact bound a ha
  have h := total_mono B _ (fun _ => K) high
  rw [total_const, ← switch_sums ds B reward] at h
  exact Nat.le_trans (total_mono ds _ _ (fun d _ => low d)) h

end Hanoi.EssentialShadows
