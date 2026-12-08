import HanoiSaturated

/-! Parking fees at an interior deficit cut. Time is measured in moves of
the small disks, including at the first and the last block. -/
namespace Hanoi.Interior
open FrameLevels IntervalBound

private def TailBudget (z j : Nat) := ∀ (weight : Nat → Nat → Nat) (Q len : Nat),
  (∀ v k, k ≤ v → distanceFormula v k * weight v k ≤ Q) →
  4*frameFour j*sumFrom (block weight (2*z-3)) 0 (40+len)+Q ≤ 4*(j-z)*Q

/-- A single extra disk suffices from 400 on. The level v lies below the
start of the reciprocal sum, while its power of two covers 12 split costs. -/
private theorem large_tail (z : Nat) (large : 400 ≤ z) : TailBudget z (z+1) := by
  obtain ⟨w,k,coord,hk,_⟩ := coordinates (z+1)
  have wl : 27 ≤ w := by
    by_cases h : w < 27
    · have a := tri_mono (show w+1 ≤ 27 by omega)
      rw [tri_succ] at a
      change _ ≤ 378 at a
      omega
    · omega
  let v := w+w/3+1
  have cut : tri v ≤ 2*z-3 := by
    have prod := Nat.mul_le_mul (show 3*v ≤ 4*w+3 by dsimp [v]; omega)
      (show 3*(v+1) ≤ 4*w+6 by dsimp [v]; omega)
    have eq : 3*v*(3*(v+1))=9*(v*(v+1)) := by change _=(3*3)*_; ac_rfl
    rw [eq] at prod
    have sq := Nat.mul_le_mul_right w wl
    simp only [tri,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc 4] at coord prod ⊢
    rw [Nat.mul_left_comm w 4 w] at prod
    omega
  have grow (i : Nat) (enough : 9 ≤ i) : 12*(6*i+6) ≤ 2^(i+1) := by
    induction enough with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have g := grow (w/3) (by omega)
  have coeff : 12*(w-1+k+1) ≤ 2^(w/3+1) := by omega
  have mul := Nat.mul_le_mul_right (2^w) coeff
  have price := four_formula w k hk
  rw [coord] at price
  simp only [four,if_neg (show w ≠ 0 by omega)] at price
  have pow : 2^v=2^(w/3+1)*2^w := by dsimp [v]; rw [show w+w/3+1=(w/3+1)+w by omega,Nat.pow_add]
  rw [←pow,Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at mul
  have pos := Nat.two_pow_pos w
  have saves : 12*frameFour (z+1) ≤ 2^v := by omega
  intro weight Q len bounded
  have tail := cutoff_tail (v := v) (by dsimp [v]; omega) (2*z-3) (40+len) cut bounded
  have fees := Nat.mul_le_mul_right (sumFrom (block weight (2*z-3)) 0 (40+len)) saves
  rw [Nat.mul_assoc] at fees
  rw [show z+1-z=1 by omega,Nat.mul_one,Nat.mul_assoc]
  omega

private theorem cancel_table (S F x C Q d : Nat) (pos : 0 < S)
    (paid : S*x ≤ Q*C) (margin : 4*F*C+S ≤ 4*d*S) : 4*F*x+Q ≤ 4*d*Q := by
  apply Nat.le_of_mul_le_mul_left (c := S) _ pos
  calc
    _ = 4*F*(S*x)+S*Q := by rw [Nat.mul_add]; ac_rfl
    _ ≤ 4*F*(Q*C)+S*Q := Nat.add_le_add_right (Nat.mul_le_mul_left _ paid) _
    _ = (4*F*C+S)*Q := by rw [Nat.add_mul]; ac_rfl
    _ ≤ (4*d*S)*Q := Nat.mul_le_mul_right _ margin
    _ = _ := by ac_rfl

/-- The finite certificate and the geometric tail leave the same quarter
of a time bin available for the remaining blocks. -/
private theorem select_split (z : Nat) (lo : 41 ≤ z) :
    ∃ j, z < j ∧ (j ≤ 430 ∨ j=z+1) ∧ TailBudget z j := by
  by_cases finite : z < 400
  · obtain ⟨v,k,C,hk,lt,_,small,margin,cap⟩ := interval_certificate_bounded z lo finite
    let j := tri v+k
    have price : frameFour j = four v k := four_formula v k hk
    refine ⟨j,lt,Or.inl small,?_⟩
    intro weight Q len bounded
    have paid := cap weight Q len bounded
    rw [← sumFrom_split] at paid
    rw [←price] at margin
    exact cancel_table scale (frameFour j) _ C Q (j-z) (by decide) paid (Nat.le_of_lt margin)
  · exact ⟨z+1,by omega,Or.inr rfl,large_tail z (by omega)⟩


private theorem growth (L : Nat) (large : 4096 ≤ L) : L ≤ 2^(L/256) := by
  have base (v : Nat) (h : 16 ≤ v) : 256*(v+1) ≤ 2^v := by
    induction h with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have := base (L/256) (by omega)
  omega

private theorem price_at_level (w k : Nat) (slot : k ≤ w) :
    frameFour (tri w+k) ≤ (2*w+1)*2^w := by
  rw [four_formula w k slot]
  cases w with
  | zero => simp [four]
  | succ w =>
    have h := Nat.mul_le_mul_right (2^(w+1)) (show w+k+1 ≤ 2*(w+1)+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have p := Nat.two_pow_pos (w+1)
    simpa only [four,if_neg (Nat.succ_ne_zero w),Nat.succ_sub_one] using
      (show (w+k)*2^(w+1)+1 ≤ (2*(w+1)+1)*2^(w+1) by omega)

private theorem levels_for_split (L j z : Nat) (large : 4096 ≤ L)
    (fit : z ≤ Saturated.witness L) (choice : j ≤ 430 ∨ j=z+1) :
    j ≤ tri (L-2*(L/32)) := by
  let v := L-2*(L/32)
  have ratio : 15*L ≤ 16*v := by dsimp [v]; omega
  have prod := Nat.mul_le_mul ratio ratio
  have times (a x : Nat) : (a*x)*(a*x)=(a*a)*(x*x) := by ac_rfl
  rw [times,times] at prod
  have sq := Nat.mul_le_mul_right L large
  change j ≤ tri v
  simp only [Saturated.witness,Nat.pow_two,tri,Nat.mul_add,Nat.mul_one] at fit ⊢
  omega

/-- The first two classes of intervals can each pay this price. -/
noncomputable def feeThreshold (L j : Nat) := 256*L^2*frameFour j

private theorem setup_costs (L j : Nat) (large : 4096 ≤ L) (fit : j ≤ tri (L-2*(L/32))) :
    let v := L-L/32
    tet v*(frameFive (tet v)+1) ≤ 2^(L-2) ∧ feeThreshold L j ≤ 2^(v-7) := by
  let v := L-L/32
  let u := L-2*(L/32)
  have vu : v ≤ L := Nat.sub_le ..
  have grow := growth L large
  have contact : frameFive (tet v)=costFive v := by simpa using five_level v 0 (Nat.zero_le _)
  have top := contact_upper (j := v) (by dsimp [v]; omega)
  constructor
  · change tet v*(frameFive (tet v)+1) ≤ _
    rw [contact]
    calc
      _ ≤ L^3*(L^2*2^v) := Nat.mul_le_mul (Nat.le_trans (tet_cube _) (Nat.pow_le_pow_left vu _))
        (Nat.le_trans top (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left vu _)))
      _ = L^5*2^v := by rw [show L^5=L^3*L^2 from Nat.pow_add L 3 2]; ac_rfl
      _ ≤ (2^(L/256))^5*2^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left grow _)
      _ = 2^((L/256)*5+v) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega)
  · have uc : 0 < u := by dsimp [u]; omega
    have four := four_level u 0 (Nat.zero_le _)
    simp only [Nat.add_zero,Nat.mul_zero] at four
    obtain ⟨w,uw⟩ : ∃ w, u=w+1 := ⟨u-1,by omega⟩
    have fee := frameFour_mono fit
    change frameFour j ≤ frameFour (tri u) at fee
    rw [four,uw,costFour_succ] at fee
    have p := Nat.two_pow_pos u
    have less := Nat.mul_le_mul_right (2^u) (show w+1 ≤ L by dsimp [u] at uw; omega)
    rw [Nat.add_mul,Nat.one_mul] at less
    rw [←uw] at fee
    have prior : frameFour j ≤ L*2^u := by omega
    calc
      feeThreshold L j ≤ 256*L^2*(L*2^u) := Nat.mul_le_mul_left _ prior
      _ = 2^8*L^3*2^u := by rw [Nat.pow_succ L 2]; change 256*L^2*(L*2^u)=256*(L^2*L)*2^u; ac_rfl
      _ ≤ 2^8*(2^(L/256))^3*2^u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _))
      _ = 2^(8+L/256*3+u) := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [v,u]; omega)

private theorem four_gap (L j y : Nat) (large : 4096 ≤ L) (fit : j ≤ tri L)
    (gap : j+L^2/24 ≤ y) : feeThreshold L j ≤ (frameFour y+7)/4 := by
  obtain ⟨w,k,coord,slot,_⟩ := coordinates j
  have wl : w ≤ L := by
    by_cases h : w ≤ L
    · exact h
    · have le := tri_mono (show L+1 ≤ w by omega)
      rw [tri_succ] at le; omega
  let m := L/32
  have high : tri (w+m+1) ≤ y := by
    have prod := Nat.mul_le_mul (show 32*(m+1) ≤ L+32 by dsimp [m]; omega)
      (show 32*(2*w+m+2) ≤ 65*L+64 by dsimp [m]; omega)
    have eq : (32*(m+1))*(32*(2*w+m+2))=1024*((m+1)*(2*w+m+2)) := by
      change _=(32*32)*_; ac_rfl
    rw [eq] at prod
    have square := Nat.mul_le_mul_right L large
    simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
      Nat.mul_left_comm L 65, Nat.mul_left_comm m 2] at prod gap coord ⊢
    rw [Nat.mul_comm w m]
    omega
  have upper := price_at_level w k slot
  rw [coord] at upper
  have coeff := Nat.mul_le_mul_right (2^w) (show 2*w+1 ≤ 4*L by omega)
  have total := Nat.mul_le_mul_left (4*(256*L^2)) (Nat.le_trans upper coeff)
  have balance : 4*(256*L^2)*(4*L*2^w) = (2^12*L^3)*2^w := by
    change _=(4*256*4*L^3)*2^w; rw [Nat.pow_succ L 2]; ac_rfl
  rw [balance] at total
  have width : 2^12*L^3 ≤ 2^m := by
    calc
      _ ≤ 2^12*(2^(L/256))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (growth L large) _)
      _ = 2^(12+(L/256)*3) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
  have scaled := Nat.mul_le_mul_right (2^w) width
  rw [←Nat.pow_add, Nat.add_comm m w] at scaled
  have low := frameFour_mono high
  have value := four_level (w+m+1) 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero,costFour_succ] at value
  rw [value] at low
  have enough := Nat.mul_le_mul_right (2^(w+m+1)) (show 1 ≤ w+m by dsimp [m]; omega)
  rw [Nat.one_mul,Nat.pow_succ] at enough
  unfold feeThreshold
  rw [Nat.mul_assoc 4] at total
  rw [Nat.pow_succ] at low
  omega


/-- At rank r-u the supporting slope is either 2^L or 2^(L-1).
Its half h gives the width of the time bins. The lower affine bound
holds even for y on the other side of the breakpoint. -/
private theorem anchor (L r u : Nat) (large : 4096 ≤ L) (lo : tet L ≤ r) (hi : r ≤ tet (L+1))
    (cut : u ≤ tri L) :
    ∃ h, 2^(L-2) ≤ h ∧ h ≤ 2^(L-1) ∧ 2*h ≤ 2^L ∧
      2^L*L^2 ≤ 6*frameFive (r-u) ∧
      ∀ y, y ≤ r → frameFive (r-u)+2*h*u ≤ frameFive (r-y)+2*h*y := by
  let x := r-u
  obtain ⟨v,lv⟩ : ∃ v, L=v+2 := ⟨L-2,by omega⟩
  have t : tet L=tet (v+1)+tri L := lv ▸ rfl
  have start : tet (v+1) ≤ x := by dsimp [x]; omega
  have ur : u ≤ r := by omega
  have support (j : Nat) (a : tet j ≤ x) (b : x ≤ tet (j+1)) :
      ∀ k, frameFive x+2^j*k ≤ frameFive k+2^j*x := by
    let e := x-tet j
    have ce : x=tet j+e := by dsimp [e]; omega
    have re : e ≤ tri (j+1) := by change x ≤ tet j+tri (j+1) at b; omega
    intro k
    have h := five_support j k
    rw [ce,five_level j e re,Nat.mul_add]; omega
  have floor := five_support (v+1) x
  have mul := Nat.mul_le_mul_left (2^(v+1)) start
  have value := costFive_succ v
  have sq := Nat.mul_le_mul_right v (show 4094 ≤ v by omega)
  have scalar : 2*L^2+6 ≤ 6*(1+tri v) := by
    rw [lv]; simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
  have scaled := Nat.mul_le_mul_right (2^(v+1)) scalar
  have eq : 2*L^2*2^(v+1)=2^L*L^2 := by rw [lv,Nat.pow_succ 2 (v+1)]; ac_rfl
  rw [Nat.add_mul,eq,Nat.mul_assoc,←value] at scaled
  have positive := Nat.two_pow_pos (v+1)
  have price : 2^L*L^2 ≤ 6*frameFive (r-u) := by change _ ≤ 6*frameFive x; omega
  have atSlope (j h : Nat) (a : tet j ≤ x) (b : x ≤ tet (j+1)) (dbl : 2*h=2^j)
      (hw : 2^(L-2) ≤ h) (wh : h ≤ 2^(L-1)) (jl : j ≤ L) :
      ∃ h, 2^(L-2) ≤ h ∧ h ≤ 2^(L-1) ∧ 2*h ≤ 2^L ∧ 2^L*L^2 ≤ 6*frameFive (r-u) ∧
        ∀ y, y ≤ r → frameFive (r-u)+2*h*u ≤ frameFive (r-y)+2*h*y := by
    refine ⟨h,hw,wh,dbl ▸ Nat.pow_le_pow_right (by decide) jl,price,?_⟩
    intro y hy
    have sup := support j a b (r-y)
    have ex := congrArg (fun k => 2^j*k) (show (r-y)+y=x+u by dsimp [x]; omega)
    change 2^j*((r-y)+y)=2^j*(x+u) at ex
    rw [Nat.mul_add,Nat.mul_add] at ex
    rw [dbl]; change frameFive x+_ ≤ _; omega
  by_cases now : tet L ≤ x
  · apply atSlope L (2^(v+1)) now (Nat.le_trans (Nat.sub_le ..) hi)
      (by rw [lv,Nat.pow_succ 2 (v+1)]; ac_rfl) _ _ (Nat.le_refl _)
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [show L-1=v+1 by omega]
  · apply atSlope (v+1) (2^v) start (by change x ≤ tet (v+2); rw [←lv]; omega)
      (by rw [Nat.pow_succ]; ac_rfl) _ _ (by omega)
    · simp [show L-2=v by omega]
    · exact Nat.pow_le_pow_right (by decide) (by omega)


/-- Purely numerical estimates used on a real path. The predecessor of the
first successful cut still costs more than the entire small-move budget. -/
structure Estimates (L r z ℓ j : Nat) where
  t : Nat
  G : Nat
  h : Nat
  D : Nat
  rank : t ≤ r-1
  smallSize : t=tet (L-L/32)
  fiveCost : G=2^((L-L/32)-7)
  width : 0 < h
  width_le : h ≤ 2^(L-1)
  lastBin : ℓ+(2*z-3)*h ≤ D
  smallFee : 24*frameFour j ≤ 2^(L-1)
  expensive : feeThreshold L j ≤ G
  before : ∀ y, y ≤ r → 3*frameFive (r-y) ≤ 2*ℓ+4*(t*(frameFive t+1))+1 →
    3 ≤ y ∧ feeThreshold L j ≤ (frameFour y+7)/4
  after : ∀ i y, y ≤ r → frameFive r+frameFive (r-y) ≤ 2*(i+t*(frameFive t+1)) → D ≤ i+y*h

theorem estimates (L r z ℓ : Nat) (large : 4096 ≤ L) (lo : tet L < r) (hi : r ≤ tet (L+1))
    (first : 41 ≤ z) (upper : z ≤ Saturated.witness L) (prev : ℓ < frameFive (r-(z-1))) :
    ∃ j, z < j ∧ j ≤ tri L ∧ Nonempty (Estimates L r z ℓ j) ∧
      ∀ (weight : Nat → Nat → Nat) (Q len : Nat), (∀ v k, k ≤ v → distanceFormula v k*weight v k ≤ Q) →
        4*frameFour j*sumFrom (block weight (2*z-3)) 0 (40+len)+Q ≤ 4*(j-z)*Q := by
  obtain ⟨j,zj,choice,cert⟩ := select_split z first
  have fits := levels_for_split L j z large upper choice
  have jfit := Nat.le_trans fits (tri_mono (Nat.sub_le ..))
  let u := z-1
  let F := frameFive (r-u)
  let v := L-L/32
  let t := tet v
  let B := t*(frameFive t+1)
  let s := 2^(L-1)
  have P := setup_costs L j large fits
  obtain ⟨h,bh,hs,ha,price,support⟩ := anchor L r u large (by omega) hi (by dsimp [u]; omega)
  have tiny : B ≤ h := Nat.le_trans P.1 bh
  have hp : 0 < h := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) bh
  have step : 2*u*h = (2*z-3)*h+h := by
    rw [←Nat.succ_mul]; congr 1; dsimp [u]; omega
  let D := F+2*u*h-B
  have last : ℓ+(2*z-3)*h ≤ D := by dsimp only [D]; change ℓ < F at prev; omega
  have lowFee : 24*frameFour j ≤ s := by
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show v-7 ≤ L-1 by dsimp [v]; omega)
    have cap : 256*L^2*frameFour j ≤ 2^(v-7) := P.2
    have scale : 24 ≤ 256*L^2 := by have := Nat.pow_le_pow_left large 2; omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ scale) (Nat.le_trans cap pow)
  refine ⟨j,zj,jfit,⟨⟨t,2^(v-7),h,D,?_,rfl,rfl,hp,hs,last,lowFee,P.2,?_,?_⟩⟩,cert⟩
  · have size := tet_mono (show v ≤ L by dsimp [v]; omega)
    dsimp [t]; omega
  · intro y yr short
    change 3*frameFive (r-y) ≤ 2*ℓ+4*B+1 at short
    have gap : j+L^2/24 ≤ y := by
      apply Nat.le_of_not_gt
      intro few
      have close : y ≤ u+(L^2/24+432) := by dsimp [u]; omega
      have mul := Nat.mul_le_mul_left (2*h) close
      rw [Nat.mul_add] at mul
      have supportY := support y yr
      have wide := Nat.mul_le_mul_right (L^2/24+432) ha
      have sq := Nat.mul_le_mul_right L large
      have coef : 6*(3*(L^2/24+432)+5) < L^2 := by rw [Nat.pow_two]; omega
      have amp := Nat.mul_lt_mul_of_pos_left coef (Nat.two_pow_pos L)
      rw [Nat.mul_left_comm (2^L) 6, Nat.mul_add, Nat.mul_left_comm (2^L) 3] at amp
      have ap := Nat.two_pow_pos L
      change 2^L*L^2 ≤ 6*F at price
      change ℓ < F at prev
      change F+2*h*u ≤ frameFive (r-y)+2*h*y at supportY
      omega
    exact ⟨by omega,four_gap L j y large jfit gap⟩
  · intro i y yr charged
    have full := support 0 (Nat.zero_le _)
    simp only [Nat.sub_zero,Nat.mul_zero,Nat.add_zero] at full
    have kept := support y yr
    change F+2*h*u ≤ frameFive r at full
    change F+2*h*u ≤ frameFive (r-y)+2*h*y at kept
    change frameFive r+frameFive (r-y) ≤ 2*(i+B) at charged
    dsimp only [D]
    rw [Nat.mul_right_comm 2 u h,Nat.mul_comm y h]
    rw [Nat.mul_assoc 2 h y] at kept
    omega

end Hanoi.Interior
