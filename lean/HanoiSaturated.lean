import HanoiEssential
import HanoiMarkBudget

/-! Direct exclusion of the saturated deficit cut by a third essential-path
estimate. All budgets and the logarithmic cut use natural numbers. -/
namespace Hanoi.Saturated
open FrameLevels IntervalBound

/-- Budget tested at L=v+5, rounded up in units of 2^v. -/
private def budget (v : Nat) := 2^v*(8*(v+5)^2/3+1)

private theorem contact_bound (j w e : Nat) (fits : tet j+e ≤ w) :
    costFive j+2^j*e ≤ frameFive w := by
  have lower := five_support j w
  have mul := Nat.mul_le_mul_left (2^j) fits
  rw [Nat.mul_add] at mul
  omega

private theorem prep_bound (v : Nat) (pos : 0 < v) :
    frameFive (tet v)+8*(v+1)*2^v ≤ 2^v*(1+tri v+8*(v+1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have contact := five_level (j+1) 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  have mono := Nat.mul_le_mul_right (2^(j+1)) (tri_mono (Nat.le_succ j))
  have base := costFive_succ j
  rw [Nat.add_mul,Nat.one_mul] at base
  rw [contact,Nat.mul_comm (2^(j+1)),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  simp only [Nat.succ_eq_add_one] at *
  omega

private theorem retained_price (v n y : Nat) (large : 4091 ≤ v) (level : tet (v+5) ≤ n)
    (few : y ≤ tri (v+5+8)) :
    let w := n-(v+5)^2/6-y
    0 < w ∧ 2*(budget v+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive w+1 := by
  let L := v+5
  let w := n-L^2/6-y
  let e := L^2/3-10*L
  have square := Nat.mul_le_mul_right v large
  have geometry : tet (v+3)+e ≤ w := by
    have gap : tet (v+5)=tet (v+3)+(v+5)^2 := two_level_difference (v+3)
    dsimp [e,w,L]
    simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at few gap ⊢
    omega
  have pos := tet_mono (show 1 ≤ v+3 by omega)
  change 1 ≤ tet (v+3) at pos
  refine ⟨by change 0 < w; omega,?_⟩
  have low := contact_bound (v+3) w e geometry
  have contact := costFive_succ (v+2)
  have scale : 2*((8*L^2/3+1)+(1+tri v+8*(v+1))) < 8*(1+tri (v+2)+e) := by
    dsimp [L,e]; simp only [L,tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have scaled := Nat.mul_lt_mul_of_pos_right scale (Nat.two_pow_pos v)
  have prep := prep_bound v (by omega)
  have upper : 2*(budget v+(frameFive (tet v)+8*(v+1)*2^v)) ≤
      (2*((8*L^2/3+1)+(1+tri v+8*(v+1))))*2^v := by
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left prep (budget v)))
    dsimp [budget,L]
    rw [← Nat.mul_add, Nat.mul_comm (2^v)]
    exact Nat.le_of_eq (by ac_rfl)
  have endEq : (8*(1+tri (v+2)+e))*2^v =
      (1+tri (v+2))*2^(v+3)+2^(v+3)*e := by
    rw [Nat.pow_add]; change _ = (1+tri (v+2))*(2^v*8)+(2^v*8)*e
    rw [Nat.mul_add 8,Nat.add_mul]; congr 1 <;> ac_rfl
  change costFive (v+3)+1 = (1+tri (v+2))*2^(v+3) at contact
  have key := Nat.lt_of_le_of_lt upper scaled
  rw [endEq,←contact] at key
  change _ < frameFive w+1
  exact Nat.lt_of_lt_of_le key (by omega)

private theorem blocks_fit (v : Nat) (large : 4091 ≤ v) :
    budget v ≤ ((v+5)/7)*(21*2^v*v) := by
  have rounded := Nat.mul_le_mul_right v (show v+5 ≤ 7*((v+5)/7)+6 by omega)
  have square := Nat.mul_le_mul_right v large
  have coefficient : 8*(v+5)^2/3+1 ≤ 21*(((v+5)/7)*v) := by
    simp only [Nat.add_mul,Nat.mul_assoc 7] at rounded
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left (2^v) coefficient)
  exact Nat.le_of_eq (by ac_rfl)

private theorem blocks_miss (L : Nat) (large : 4096 ≤ L) :
    (L/7)*(L+L/10) < L^2/6 := by
  have product := Nat.mul_le_mul (show 7*(L/7) ≤ L by omega) (show 10*(L+L/10) ≤ 11*L by omega)
  have left : 7*(L/7)*(10*(L+L/10)) = 70*((L/7)*(L+L/10)) := by
    change _ = (7*10)*_; ac_rfl
  have right : L*(11*L) = 11*L^2 := by rw [Nat.pow_two]; ac_rfl
  rw [left,right] at product
  have sq := Nat.mul_le_mul_right L large
  rw [← Nat.pow_two] at sq
  omega

/-- A third application of the block count. The five-peg seed is exactly
the Grosu bound at T_(L-11). -/
theorem quadratic_essential (L n : Nat) (large : 4096 ≤ L) (level : tet L ≤ n)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-11)) 5 ((L-12)*2^(L-17))) :
    EssentialLowerBound n 5 (2^L*L^2/12+1) := by
  let v := L-5
  have lv : L=v+5 := by dsimp [v]; omega
  have largev : 4091 ≤ v := by omega
  have tv := tet_mono (show v ≤ L by omega)
  have mid := Essential.two_stage_essential v (tet v) (by omega) (Nat.le_refl _)
    (fun k hk => smaller k (by omega)) four (by
      rwa [show v-6=L-11 by omega,show v-7=L-12 by omega,show v-12=L-17 by omega])
  have pow : 2^L = 2^v*32 := by rw [lv,Nat.pow_add]
  have fraction : 2^L*L^2/12 ≤ budget v := by
    have mul := Nat.mul_le_mul_left (2^v) (show 8*L^2 ≤ 3*(8*L^2/3+1) by omega)
    have eq : 2^L*L^2 = 4*(2^v*(8*L^2)) := by rw [pow]; change (2^v*(4*8))*L^2=_; ac_rfl
    have rhs : 2^v*(3*(8*L^2/3+1))=3*budget v := by dsimp [budget]; rw [lv]; ac_rfl
    rw [rhs] at mul; omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ L by omega)
  have cheap := Nat.mul_le_mul (Nat.mul_le_mul_left 21 powers) (show v ≤ L by omega)
  have diff : tet L = tet (v+3)+L^2 := lv ▸ two_level_difference (v+3)
  have room := tet_mono (show v ≤ v+3 by omega)
  have positive : 0 < tet v := by have h := tet_mono (show 1 ≤ v by omega); exact h
  have sq := Nat.mul_le_mul_right L large
  intro c ms legal vis
  apply Nat.le_of_not_gt
  intro short
  have cap : ms.length ≤ budget v := by omega
  have count := Essential.phase_count_of_cost L v n (L^2/6) (budget v) (21*2^v*v) (L/7)
    (by omega) positive (by rw [Nat.pow_two]; omega) (by omega)
    (by intro y hy; rw [lv] at level hy ⊢; exact retained_price v n y largev level hy)
    cheap mid four smaller c ms legal vis cap
    (by rw [lv]; exact Nat.le_trans cap (blocks_fit v largev))
  have miss := blocks_miss L large
  omega


/-- The exact ceiling of 24 log₂(L+2) in the manuscript. For a positive
integer N>1, ceil(log₂ N) = 1+floor(log₂(N-1)). -/
def logShift (L : Nat) := ((L+2)^24-1).log2+1

def cap (L : Nat) := 49*tri (L-logShift L)/50

def witness (L : Nat) := 5*L^2/12+L+2

set_option exponentiation.threshold 320 in
private theorem shift_bound (L : Nat) (large : 4096 ≤ L) : 40*logShift L ≤ 3*L := by
  have expbound : (L+2)^24 ≤ 2^(3*L/40) := by
    by_cases small : L < 4160
    · calc
        (L+2)^24 ≤ 4161^24 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2^300 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    · have grows (j : Nat) (hj : 13 ≤ j) : 320*(j+1)+2 ≤ 2^j := by
        induction hj with
        | refl => decide
        | step _ ih => rw [Nat.pow_succ]; omega
      have le := grows (L/320) (by omega)
      have raised := Nat.pow_le_pow_left (show L+2 ≤ 2^(L/320) by omega) 24
      rw [← Nat.pow_mul] at raised
      exact Nat.le_trans raised (Nat.pow_le_pow_right (by decide) (by omega))
  have pos := Nat.pow_le_pow_left (show 2 ≤ L+2 by omega) 24
  have nonzero : (L+2)^24-1 ≠ 0 := by omega
  have log := (Nat.log2_lt nonzero).mpr (show (L+2)^24-1 < 2^(3*L/40) by omega)
  unfold logShift; omega

theorem witness_lt_cap (L : Nat) (large : 4096 ≤ L) : witness L < cap L := by
  have shift := shift_bound L large
  let j := L-logShift L
  have ratio : 37*L ≤ 40*j := by dsimp [j]; omega
  have product := Nat.mul_le_mul ratio ratio
  have pattern (a x : Nat) : (a*x)*(a*x) = (a*a)*(x*x) := by ac_rfl
  rw [pattern,pattern] at product
  have square := Nat.mul_le_mul_right L large
  change 5*L^2/12+L+2 < 49*tri j/50
  simp only [Nat.pow_two,tri,Nat.mul_add,Nat.mul_one]
  omega

/-- Definition of z as the first successful loss of disks, clipped at Z.
The cut exists even when the budget is zero. -/
private theorem cut_exists (L r moves : Nat) :
    ∃ z, (z=cap L ∨ frameFive (r-z) ≤ moves) ∧
      ∀ y, y=cap L ∨ frameFive (r-y) ≤ moves → z ≤ y :=
  least_witness ⟨cap L,Or.inl rfl⟩

noncomputable def deficitCut (L r moves : Nat) := Classical.choose (cut_exists L r moves)

theorem deficitCut_spec (L r moves : Nat) :
    (deficitCut L r moves=cap L ∨ frameFive (r-deficitCut L r moves) ≤ moves) ∧
    ∀ y, y=cap L ∨ frameFive (r-y) ≤ moves → deficitCut L r moves ≤ y :=
  Classical.choose_spec (cut_exists L r moves)

private theorem transfer_at_witness (L r : Nat) (large : 4096 ≤ L)
    (level : tet L ≤ r) (endLevel : r ≤ tet (L+1)) :
    2*frameFive (r-witness L) ≤ frameFive r+2*(2^L*(L^2/12)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  let L := j+1
  let e := r-tet L
  let s := witness L
  change tet L ≤ r at level
  have coord : r=tet L+e := by dsimp [e]; omega
  have room : e ≤ tri (L+1) := by change r ≤ tet L+tri (L+1) at endLevel; omega
  have sq := Nat.mul_le_mul_right j (show 4095 ≤ j by omega)
  have value : frameFive r=costFive L+2^L*e := coord ▸ five_level L e room
  change 2*frameFive (r-s) ≤ frameFive r + 2*(2^L*(L^2/12))
  rw [value]
  by_cases here : s ≤ e
  · have coord' : r-s=tet L+(e-s) := by omega
    rw [coord',five_level L (e-s) (by omega)]
    have contact : costFive L+1=(1+tri j)*2^L := costFive_succ j
    have scalar : 1+tri j+2*(e-s) ≤ e+2*(L^2/12) := by
      simp only [s,witness,L,tri,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at room here ⊢
      omega
    have mul := Nat.mul_le_mul_left (2^L) scalar
    rw [Nat.mul_comm (1+tri j)] at contact
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^L) 2] at mul contact
    omega
  · have fits : s ≤ tri L := by
      dsimp [s,witness,L]; simp only [tri,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    have prev : tet L=tet j+tri L := rfl
    have coord' : r-s=tet j+(tri L+e-s) := by omega
    have prevRoom : tri L+e-s ≤ tri L := by omega
    rw [coord',five_level j (tri L+e-s) prevRoom,Nat.mul_add]
    have dbl : 2*2^j=2^L := by change _=2^(j+1); rw [Nat.pow_succ]; ac_rfl
    rw [←Nat.mul_assoc,dbl]
    have scalar : tri L+e-s ≤ e+2*(L^2/12) := by
      simp only [s,witness,L,tri,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at fits ⊢
      omega
    have mul := Nat.mul_le_mul_left (2^L) scalar
    rw [Nat.mul_add,Nat.mul_left_comm (2^L) 2] at mul
    have recur : costFive L=2*costFive j+costFour L := rfl
    omega


private theorem below_charged {n : Nat} (b : Fin n) (ys : List (Move n 5)) :
    (belowMoves b ys).length ≤ movesOf (MarkProblem.diskPrefix (b.val+1) b.isLt) ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons m ys ih =>
    obtain ⟨d,dst⟩ := m
    by_cases low : d.val < b.val
    · have mem := MarkProblem.diskPrefix_contains (b.val+1) b.isLt d (by omega)
      simpa [belowMoves,low,movesOf,List.countP_cons,mem] using Nat.succ_le_succ ih
    · simp only [belowMoves,low,↓reduceDIte,movesOf,List.countP_cons] at ih ⊢
      split <;> omega

/-- For the smallest final bottom, the pre-departure evacuation and the
strict suffix charge disjoint small moves. Even the manuscript's capped
index is unreachable, without any assumption on the number of large disks
or on mark costs. -/
theorem deficitCut_le_witness {n : Nat} (L : Nat) (large : 4096 ≤ L) (b : Fin n)
    (level : tet L ≤ b.val) (endLevel : b.val < tet (L+1))
    (smaller : ∀ k, k ≤ b.val+1 → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-11)) 5 ((L-12)*2^(L-17)))
    (src : Fin 5) (ms : List (Move n 5)) (legal : LegalPath (fun _ => src) ms)
    (cleared : run (fun _ => src) ms b ≠ src)
    (bottom : ∀ i, ∃ d, b ≤ d ∧ run (fun _ => src) ms d = run (fun _ => src) ms i) :
    deficitCut L (b.val+1) (movesOf (MarkProblem.diskPrefix (b.val+1) b.isLt) ms) ≤ witness L := by
  let small := MarkProblem.diskPrefix (b.val+1) b.isLt
  have visits : Essential.Visits ms b := by
    apply Classical.byContradiction
    intro no
    exact cleared (run_stationary _ b ms (fun a ha e => no ⟨a,ha,e⟩))
  obtain ⟨xs,dst,ys,rfl,first⟩ := first_disk_move b ms visits
  have tail := after_departure_lower_bound src dst b xs ys _
    (quadratic_essential L _ large level (fun k hk => smaller k (by omega)) four seed) first legal bottom
  have tcost : (belowMoves b ys).length ≤ movesOf small ys := below_charged b ys
  have pieces := (legalPath_append ..).mp legal
  have start : LegalPath (fun _ => src) (xs++[(b,dst)]) :=
    (legalPath_append ..).mpr ⟨pieces.1,pieces.2.1,trivial⟩
  have selected (d : Fin n) (le : d ≤ b) : decide (d ∈ small)=true :=
    decide_eq_true (MarkProblem.diskPrefix_contains _ _ d (show d.val < b.val+1 by omega))
  obtain ⟨Q,l,ne,path,cost⟩ := first_departure_charged b src _ start ⟨(b,dst),by simp,rfl⟩ _ selected
  have tower := tower_bound_at_evacuation ne path (smaller _ (Nat.le_refl _))
  change l+1 ≤ movesOf small (xs++[(b,dst)]) at cost
  have total : movesOf small (xs++[(b,dst)])+movesOf small ys=movesOf small (xs++(b,dst)::ys) := by
    calc
      _ = movesOf small ((xs++[(b,dst)])++ys) := (List.countP_append ..).symm
      _ = _ := by rw [List.append_assoc]; rfl
  have compare := transfer_at_witness L (b.val+1) large (by omega) (by omega)
  have mul := Nat.mul_le_mul_left (2^L) (show 12*(L^2/12) ≤ L^2 by omega)
  rw [Nat.mul_left_comm (2^L) 12] at mul
  have paid : frameFive (b.val+1-witness L) ≤ movesOf small (xs++(b,dst)::ys) := by omega
  exact (deficitCut_spec L _ _).2 _ (Or.inr paid)



theorem deficitCut_lt_cap {n : Nat} (L : Nat) (large : 4096 ≤ L) (b : Fin n)
    (level : tet L ≤ b.val) (endLevel : b.val < tet (L+1))
    (smaller : ∀ k, k ≤ b.val+1 → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-11)) 5 ((L-12)*2^(L-17)))
    (src : Fin 5) (ms : List (Move n 5)) (legal : LegalPath (fun _ => src) ms)
    (cleared : run (fun _ => src) ms b ≠ src)
    (bottom : ∀ i, ∃ d, b ≤ d ∧ run (fun _ => src) ms d = run (fun _ => src) ms i) :
    deficitCut L (b.val+1) (movesOf (MarkProblem.diskPrefix (b.val+1) b.isLt) ms) < cap L := by
  exact Nat.lt_of_le_of_lt (deficitCut_le_witness L large b level endLevel smaller four seed src ms legal cleared bottom)
    (witness_lt_cap L large)


/-- Every removed disk among the first U_L losses saves at least 2^(L-1)
moves. This is the allowance available to pay for parking j virtual disks. -/
theorem saving_between_cuts (L r z j : Nat) (pos : 0 < L) (lo : tet L ≤ r) (hi : r ≤ tet (L+1))
    (order : z ≤ j) (fits : j ≤ tri L) :
    frameFive (r-j)+(j-z)*2^(L-1) ≤ frameFive (r-z) := by
  have gain (w x e h : Nat) (atLevel : x=tet w+e) (room : e ≤ tri (w+1)) :
      frameFive x+h*2^w ≤ frameFive (x+h) := by
    have lower := contact_bound w (x+h) (e+h) (by omega)
    rw [atLevel,five_level w e room,Nat.mul_comm h,Nat.mul_add] at *
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have base : tet (v+1) = tet v+tri (v+1) := rfl
  change tet (v+1) ≤ r at lo
  change j ≤ tri (v+1) at fits
  have jr : j ≤ r := by omega
  have get (w : Nat) (start : tet w ≤ r-j) (stop : r-j ≤ tet (w+1)) :
      frameFive (r-j)+(j-z)*2^w ≤ frameFive (r-z) := by
    change r-j ≤ tet w+tri (w+1) at stop
    have g := gain w (r-j) (r-j-tet w) (j-z) (by omega) (by omega)
    rwa [show r-j+(j-z)=r-z by omega] at g
  change frameFive (r-j)+(j-z)*2^v ≤ _
  by_cases current : tet (v+1) ≤ r-j
  · have g := get (v+1) current (by exact Nat.le_trans (Nat.sub_le ..) hi)
    have mul := Nat.mul_le_mul_left (j-z) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ v))
    exact Nat.le_trans (Nat.add_le_add_left mul _) g
  · exact get v (by omega) (by omega)

end Hanoi.Saturated
