import HanoiTowerClip
import HanoiEssentialShadows

/-! A finite input from one fewer peg, followed by same-size clipping.
The Excluded hypothesis is checked externally by checks/free-slots.c
and checks/free-slots-alt.c. Neither program is invoked as a Lean axiom. -/
namespace Hanoi.SlotCapacity
open EssentialShadows FrameLevels IntervalBound Replay Propagation

/-- At any peg count p=r+5, the single cap-three question at p-1
suffices for the fourth cell of both problems at p. -/
theorem fourth_cell (r : Nat) (cap : Excluded (r+4) 3 (tet (r+3)))
    (e : Nat) (room : e ≤ width (r+2) 4) :
    let n := tet (r+4)+e
    let g := 2*tet (r+4)+4*e-tri (r+4)
    EssentialLowerBound n (r+5) g ∧ ChangingPath n (r+5) g ∧
    distance (r+2) n = cost (r+2) 4 e := by
  have low := line_of_weight (a := 4) (K := 2*tet (r+4)+tri (r+4))
    (fourth_weight_of_cap r cap) (tet (r+4)+e)
  rw [show 4*(tet (r+4)+e)-(2*tet (r+4)+tri (r+4))=2*tet (r+4)+4*e-tri (r+4) by omega] at low
  refine ⟨low,offset_upper (r+1) e room,?_⟩
  have id : start (r+2) 4 = tet (r+4) := cubic_start (r+2)
  have baseEq : base (r+2) 4+2*(r+5)+4*tri (r+4)=8*tet (r+4)+1 := fourth_intercept (r+2)
  have eq := same_cell (r+2) 4 e (2*tet (r+4)+4*e-tri (r+4)) room
    (by rw [id]; exact low) (by
      change base (r+2) 4 + 16*e + 2*(r+5) ≤ _
      omega)
  rw [id] at eq
  exact eq

/-- Lean's sole external premise for the six-peg result. -/
abbrev FiveCap := Excluded 5 3 20

theorem six_cell (cap : FiveCap) (e : Nat) (room : e ≤ 35) :
    EssentialLowerBound (35+e) 6 (55+4*e) ∧ ChangingPath (35+e) 6 (55+4*e) ∧
    distance 3 (35+e) = 209+16*e := by
  have result := fourth_cell 1 cap e (by simpa [width] using room)
  simp [cost,base,tet,tri] at result
  rwa [show 70+4*e-15=55+4*e by omega] at result

theorem six_through_70 (cap : FiveCap) (n : Nat) (room : n ≤ 70) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
    TowerLowerBound n 6 (distance 3 n) := by
  refine ⟨?_,fun f plan => (distance_spec 3 n).2 _ plan.transfer,tower_lower 3 n⟩
  by_cases h : n ≤ 35
  · obtain ⟨l,e,rfl,fit,eq⟩ := optimal_through_cubic 3 n h
    rw [eq]
    exact cell_plan 3 l e fit
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ n by omega)
  rw [(six_cell cap e (by omega)).2.2]
  simpa [start,cost,base] using cell_plan 3 4 e (by simp [width]; omega)

open Replay.General

/-- A finite budget test on a single board size. Paths at or above
the target length are allowed, even when every disk is cheap. -/
def Budget (p n a G : Nat) : Prop :=
  ∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
    (∀ d, Essential.Visits ms d) → (∀ d, movesOf [d] ms < a) → G ≤ ms.length

def price (i t : Nat) := (base i (t+3) + 2*i+5)/4

theorem price_eq (i t e : Nat) :
    4*(price i t + 2^(t+1)*e) = cost i (t+3) e + 2*i+5 := by
  have h := exact_constant i t
  rw [General.scale] at h
  rw [price,cost,General.scale]
  omega

/-- For one slope, each offset has its own budget. -/
def Test (i t : Nat) : Prop :=
  ∀ e, 0 < e → e ≤ width i (t+4) →
    Budget (i+3) (start i (t+4)+e) (2^(t+2)) (price i (t+1)+2^(t+2)*e)

/-- The previous endpoint and only the tests up through the requested
offset are needed. One expensive disk pays for the induction step. -/
theorem extend {p B G a e : Nat} (prev : EssentialLowerBound B p G)
    (tests : ∀ j, 0 < j → j ≤ e → Budget p (B+j) a (G+a*j)) :
    EssentialLowerBound (B+e) p (G+a*e) := by
  induction e with
  | zero => simpa using prev
  | succ e ih =>
    have test := tests (e+1) (by omega) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc G] at test ⊢
    exact step_under_cap (ih (fun j h r => tests j h (by omega))) test

theorem cell_of_tests (i t e : Nat) (room : e ≤ width i (t+3))
    (tests : ∀ j, j < t → Test i j) :
    EssentialLowerBound (start i (t+3)+e) (i+3) (price i t + 2^(t+1)*e) := by
  induction t generalizing e with
  | zero =>
    intro c ms leg live
    have h := General.line i 0 (fun _ h => by omega) c ms leg live
    have eq := exact_constant i 0
    rw [General.scale] at eq
    rw [Nat.mul_add] at h
    unfold price
    omega
  | succ t ih =>
    have prev := ih (width i (t+3)) (Nat.le_refl _) (fun j h => tests j (by omega))
    have eq : price i t + 2^(t+1)*width i (t+3) = price i (t+1) := by
      have h := price_eq i t (width i (t+3))
      rw [price.eq_def i (t+1),show t+1+3=t+3+1 by omega,adjacent]
      omega
    rw [eq,← next_start] at prev
    exact extend prev (fun j h r => tests t (by omega) j h (Nat.le_trans r room))

/-- Three to five pegs pass every budget test by the existing proofs. -/
theorem tests_of_prices (i : Nat) (prices : AllPrices i) (t : Nat) : Test i t := by
  intro e _ _ c ms leg live _
  have h := General.cell i (t+1) e (fun j _ => prices j) c ms leg live
  have eq := price_eq i (t+1) e
  rw [show t+1+1=t+2 by omega] at eq
  omega

/-- One finite question per index suffices. There are infinitely
many indices. This theorem does not assert the tests. -/
theorem optimal_of_tests (i n : Nat) (tests : ∀ t, Test i t) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
    TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,fun f plan => (distance_spec i n).2 _ plan.transfer,tower_lower i n⟩
  by_cases low : n ≤ tri (i+2)
  · obtain ⟨l,e,rfl,room,eq⟩ := optimal_through_pairs i n low
    rw [eq]
    exact cell_plan _ _ _ room
  obtain ⟨_,_,_,_,size,_⟩ := early_levels i
  have up : start i 3 = start i 2 + width i 2 := next_start i 2
  obtain ⟨t,e,rfl,fit⟩ := cell_exists i n (by omega)
  cases t with
  | zero => simp only [Nat.zero_add] at *; omega
  | succ t =>
    have lower := cell_of_tests i t e (Nat.le_of_lt fit) (fun j _ => tests j)
    have eq := same_cell i (t+3) e _ (Nat.le_of_lt fit) lower (by
      have := price_eq i t e
      omega)
    rw [eq]
    exact cell_plan i (t+3) e (Nat.le_of_lt fit)

/-- The next 56 offsets can be treated separately, starting at 71. -/
theorem six_next (cap : FiveCap) (e : Nat) (room : e ≤ 56)
    (tests : ∀ j, 0 < j → j ≤ e → Budget 6 (70+j) 8 (195+8*j)) :
    EssentialLowerBound (70+e) 6 (195+8*e) ∧ distance 3 (70+e) = 769+32*e := by
  have old : EssentialLowerBound 70 6 195 := (six_cell cap 35 (by decide)).1
  have low := extend old tests
  have eq := same_cell 3 5 e (195+8*e) (by simpa [width] using room) (by
    simpa [start] using low) (by simp [cost,base]; omega)
  exact ⟨low,by simpa [start,cost,base] using eq⟩

/-- Sum a function of the move frequency on each disk. -/
def countBy {n p : Nat} (ms : List (Move n p)) (f : Nat → Nat) :=
  ((List.finRange n).map (fun d => f (movesOf [d] ms))).sum

def credit (m : Nat) := (5-m)*(if m ≤ 3 then 1 else 0)

/-- Keep the slack lost in the projection. An essential path at most
k above 4n-85 has only k moves in total above four per disk. -/
theorem six_slack (cap : FiveCap) {n k : Nat} (c : Board n 6) (ms : List (Move n 6))
    (leg : LegalPath c ms) (live : ∀ d, Essential.Visits ms d)
    (short : ms.length + 85 ≤ 4*n + k) :
    let S := countBy ms (fun m => 2-m)
    let V := countBy ms credit
    let R := countBy ms (fun m => if m=3 then 1 else 0)
    let X := countBy ms (fun m => m-4)
    S ≤ 15 ∧ V ≤ 120 ∧ (15-S) + 2*(120-V) + R + 3*X ≤ 3*k ∧ X ≤ k := by
  have pos (d) : 0 < movesOf [d] ms := by
    obtain ⟨m,hm,e⟩ := live d
    exact List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
  have single : WeightBound 6 (fun m => 2-m) 15 :=
    weight_of_line (a := 2) (K := tri 5) (fun j => Grosu.twice_minus_pairs j 5)
  have projected : WeightBound 6 credit 120 :=
    lift_weight 4 (w := fun m => if m ≤ 3 then 1 else 0) (K := 20) cap.bound
  have s : countBy ms (fun m => 2-m) ≤ 15 := single c ms leg pos
  have v : countBy ms credit ≤ 120 := projected c ms leg pos
  let sum (ds : List (Fin n)) (f : Nat → Nat) := (ds.map (fun d => f (movesOf [d] ms))).sum
  have total (ds : List (Fin n)) :
      12*ds.length + sum ds (fun m => if m=3 then 1 else 0) + 3*sum ds (fun m => m-4) =
      3*sum ds id + 2*sum ds credit + sum ds (fun m => 2-m) := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have one (m : Nat) (h : 0 < m) :
          12 + (if m=3 then 1 else 0) + 3*(m-4) = 3*m + 2*credit m + (2-m) := by
        unfold credit
        split <;> split <;> omega
      have pt := one _ (pos d)
      simp only [sum,List.length_cons,List.map_cons,List.sum_cons,id_eq] at ih ⊢
      omega
  have eq := total (List.finRange n)
  simp only [sum,List.length_finRange,id_eq,sum_frequencies] at eq
  dsimp only [countBy] at s v ⊢
  omega

abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def profiles : List Profile :=
  (List.range 4).flatMap fun a =>
  (List.range (2*a+1)).flatMap fun s =>
  (List.range (2*a+1-s)).flatMap fun h =>
  if a ≤ s+2*h then
    (List.range (4-a)).flatMap fun u =>
    (List.range ((3-a-u)/2+1)).flatMap fun v =>
    (List.range ((3-a-u-2*v)/3+1)).map fun w =>
    (15-s,20+s-h,s+2*h-a,36+a-s-h-u-v-w,u,v,w)
  else []

theorem profile_count : profiles.length = 77 := by decide

def profile (ms : List (Move 71 6)) : Profile :=
  let f := fun j => countBy ms (fun m => if m=j then 1 else 0)
  (f 1,f 2,f 3,f 4,f 5,f 6,f 7)

private theorem profile_arith (s d t f u v w : Nat)
    (one : s ≤ 15) (two : s+d ≤ 35) (omitted : 4*s+3*d+2*t ≤ 120)
    (size : s+d+t+f+u+v+w = 71)
    (len : s+2*d+3*t+4*f+5*u+6*v+7*w ≤ 202) :
    (s,d,t,f,u,v,w) ∈ profiles ∧ 33 ≤ f ∧ f ≤ 37 := by
  refine ⟨?_,by omega,by omega⟩
  let a := 85-(3*s+2*d+t)
  let x := 15-s
  let y := 35-s-d
  have ha : a < 4 := by omega
  have xy : x+y ≤ 2*a := by omega
  have ht : a ≤ x+2*y := by omega
  have he : a+u+2*v+3*w ≤ 3 := by omega
  simp only [profiles,List.mem_flatMap,List.mem_range]
  refine ⟨a,ha,x,by omega,y,by omega,?_⟩
  rw [if_pos ht]
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  exact ⟨u,by omega,v,by omega,w,by omega,by omega⟩

private theorem distribute (g : Nat → Nat) (ds : List Nat)
    (range : ∀ m ∈ ds, 0 < m ∧ m < 8) :
    let f := fun j => (ds.map (fun m => if m=j then 1 else 0)).sum
    (ds.map g).sum = g 1*f 1+g 2*f 2+g 3*f 3+g 4*f 4+g 5*f 5+g 6*f 6+g 7*f 7 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have ⟨p,q⟩ := range d List.mem_cons_self
    specialize ih (fun m h => range m (List.mem_cons_of_mem _ h))
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
    rcases cases with h|h|h|h|h|h|h <;> simp [h] <;> omega

theorem six_profiles (cap : FiveCap) (c : Board 71 6) (ms : List (Move 71 6))
    (leg : LegalPath c ms) (live : ∀ d, Essential.Visits ms d)
    (few : ∀ d, movesOf [d] ms < 8) (short : ms.length ≤ 202) :
    profile ms ∈ profiles ∧ 33 ≤ countBy ms (fun m => if m=4 then 1 else 0) ∧
    countBy ms (fun m => if m=4 then 1 else 0) ≤ 37 := by
  have pos (d) : 0 < movesOf [d] ms := by
    obtain ⟨m,hm,e⟩ := live d
    exact List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
  have two : Excluded 6 2 35 := by
    intro b xs ok seen cost
    have h := ShortTrips.capacity 5 b xs ok (List.finRange 36) (Grosu.ranks_sorted 36)
      (fun i _ => ⟨seen i,cost i⟩)
    rw [List.length_finRange] at h
    exact (by decide : ¬36 ≤ tet 5) h
  have b : countBy ms (fun m => if m ≤ 2 then 1 else 0) ≤ 35 := two.bound c ms leg pos
  have ⟨one,omitted,_⟩ := six_slack cap (k := 3) c ms leg live (by omega)
  let f := fun j => countBy ms (fun m => if m=j then 1 else 0)
  have dist (g : Nat → Nat) :
      countBy ms g = g 1*f 1+g 2*f 2+g 3*f 3+g 4*f 4+g 5*f 5+g 6*f 6+g 7*f 7 := by
    have h := distribute g ((List.finRange 71).map (fun d => movesOf [d] ms)) (by
      intro m hm
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
      exact ⟨pos d,few d⟩)
    simpa only [f,countBy,List.map_map,Function.comp_def] using h
  have size : countBy ms (fun _ => 1) = 71 := by
    have aux (ds : List (Fin 71)) : (ds.map (fun _ => (1 : Nat))).sum = ds.length := by
      induction ds with
      | nil => rfl
      | cons d ds ih => simp [ih,Nat.add_comm]
    rw [countBy,aux,List.length_finRange]
  have len : countBy ms id ≤ 202 := by
    simp only [countBy,id_eq,sum_frequencies]; exact short
  rw [dist] at b one omitted size len
  simp [credit] at b one omitted size len
  exact profile_arith (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
    one b omitted size len

/-- With free endpoints, testing the exact length one below the
desired cost suffices. Padding can only use the smallest disk.
Deletion bounds apply again after padding. -/
theorem step_at_length {p H G a : Nat} (prev : EssentialLowerBound H (p+2) G)
    (exclude : ∀ (c : Board (H+1) (p+2)) (xs : List (Move (H+1) (p+2))), LegalPath c xs →
      (∀ d, Essential.Visits xs d) → (∀ d, movesOf [d] xs < a) → xs.length+1 = G+a → False) :
    EssentialLowerBound (H+1) (p+2) (G+a) := by
  intro c ms leg live
  apply Nat.le_of_not_gt
  intro short
  have pad (k : Nat) : ∃ xs : List (Move (H+1) (p+2)), LegalPath c xs ∧
      (∀ d, Essential.Visits xs d) ∧ xs.length = ms.length+k := by
    induction k with
    | zero => exact ⟨ms,leg,live,rfl⟩
    | succ k ih =>
      obtain ⟨xs,l,v,len⟩ := ih
      let y : Fin (p+2) := if run c xs 0 = 0 then ⟨1,by omega⟩ else 0
      have ne : run c xs 0 ≠ y := by
        unfold y
        split
        next h => rw [h]; intro eq; have := congrArg Fin.val eq; simp at this
        next h => exact h
      refine ⟨xs++[(0,y)],(legalPath_append ..).mpr ⟨l,⟨⟨ne,?_⟩,trivial⟩⟩,?_,?_⟩
      · intro i h
        change i.val < 0 at h
        omega
      · intro d
        obtain ⟨m,h,e⟩ := v d
        exact ⟨m,List.mem_append_left _ h,e⟩
      · simp [len,Nat.add_assoc]
  obtain ⟨xs,l,v,len⟩ := pad (G+a-ms.length-1)
  apply exclude c xs l v _ (by omega)
  intro d
  apply Nat.lt_of_not_ge
  intro cost
  have h := pay_if_heavy (a := a) prev c xs l v ⟨d,cost⟩
  omega

def profileLength : Profile → Nat
  | (s,d,t,f,u,v,w) => s+2*d+3*t+4*f+5*u+6*v+7*w

def tightProfiles := profiles.filter (fun r => profileLength r == 202)

theorem tight_count : tightProfiles.length = 50 := by decide

theorem profile_length (ms : List (Move 71 6)) (live : ∀ d, Essential.Visits ms d)
    (few : ∀ d, movesOf [d] ms < 8) : profileLength (profile ms) = ms.length := by
  have eq := distribute id ((List.finRange 71).map (fun d => movesOf [d] ms)) (by
    intro m hm
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨m,hm,e⟩ := live d
    exact ⟨List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩,few d⟩)
  simpa only [profile,profileLength,countBy,List.map_map,Function.comp_def,id_eq,
    Nat.one_mul,sum_frequencies] using eq.symm

/-- Excluding the fifty profiles at exactly 202 moves suffices. -/
theorem six_first (cap : FiveCap)
    (exclude : ∀ (c : Board 71 6) (ms : List (Move 71 6)), LegalPath c ms →
      (∀ d, Essential.Visits ms d) → (∀ d, movesOf [d] ms < 8) →
      ms.length = 202 → profile ms ∈ tightProfiles → False) :
    EssentialLowerBound 71 6 203 ∧ distance 3 71 = 801 := by
  have old : EssentialLowerBound 70 6 195 := (six_cell cap 35 (by decide)).1
  have low : EssentialLowerBound 71 6 203 := by
    apply step_at_length (a := 8) (p := 4) old
    intro c ms leg live few len
    apply exclude c ms leg live few (by omega)
    apply List.mem_filter.mpr
    exact ⟨(six_profiles cap c ms leg live few (by omega)).1,
      beq_iff_eq.mpr (by rw [profile_length ms live few]; omega)⟩
  have eq := same_cell 3 5 1 203 (by simp [width]) (by simpa [start] using low)
    (by simp [cost,base])
  exact ⟨low,by simpa [start,cost,base] using eq⟩

end Hanoi.SlotCapacity
