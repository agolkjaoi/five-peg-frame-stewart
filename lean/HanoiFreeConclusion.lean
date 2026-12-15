import HanoiFreeFour
import HanoiFreeFiveCheck
import HanoiReplaySwitchComplete
import HanoiReplaySlopes
import HanoiReplayCoverCredit

/-! Close the five-peg capacity input of the six-peg argument.
Only the finite five-peg calculation depends on native evaluation.
The two all-size theorems below use all positive-index replay prices. -/
namespace Hanoi.FreeSlots
open Propagation Replay.Switch

theorem five : SlotCapacity.FiveCap :=
  five_of_certificate four certificate checked_five

theorem six_cell (e : Nat) (room : e ≤ 35) :
    EssentialLowerBound (35+e) 6 (55+4*e) ∧ ChangingPath (35+e) 6 (55+4*e) ∧
      distance 3 (35+e) = 209+16*e :=
  SlotCapacity.six_cell five e room

theorem six_through_70 (n : Nat) (room : n ≤ 70) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  SlotCapacity.six_through_70 five n room

/-- The unrestricted price at index one doubles the slope-four
line. Only its starting line needs the five-peg capacity input. -/
theorem six_eight : Replay.Support 6 8 365 := by
  have old : Replay.Support 6 4 85 := by
    intro n c xs leg all
    have low := EssentialShadows.line_of_weight (a := 4) (K := 85)
      (EssentialShadows.fourth_weight_of_cap 1 five) n c xs leg all
    omega
  have prev : Replay.Support 6 (2^(1+1)) (Replay.General.K 3 1) := by
    rw [Replay.General.first_constant]
    exact old
  rw [← Replay.General.sixth_constant,Replay.General.step]
  intro n c xs leg all
  exact prev.double (by decide) level_five_price c xs leg all

theorem six_fifth_cell (e : Nat) (room : e ≤ 56) :
    EssentialLowerBound (70+e) 6 (195+8*e) ∧ ChangingPath (70+e) 6 (195+8*e) ∧
      distance 3 (70+e) = 769+32*e := by
  have lower : EssentialLowerBound (70+e) 6 (195+8*e) := by
    intro c xs leg all
    have := six_eight c xs leg all
    omega
  have fit : e ≤ width 3 5 := by simpa [width] using room
  obtain ⟨f,path,up⟩ := essential_frame_upper 3 3 e fit
  simp only [show 3+2=5 by rfl,show 3+3=6 by rfl,
    show start 3 5 = 70 by simp [start]] at path
  have low := path.lower_le (⟨0,by decide⟩ : Fin 6) lower
  simp [Propagation.cost,Propagation.base] at up
  have eq : f = 195+8*e := by omega
  have exactDist := Replay.same_cell 3 5 e (195+8*e) fit (by
    simpa [start] using lower) (by simp [Propagation.cost,Propagation.base]; omega)
  exact ⟨lower,eq ▸ path,by simpa [start,Propagation.cost,Propagation.base] using exactDist⟩

theorem six_through_126 (n : Nat) (room : n ≤ 126) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  by_cases small : n ≤ 70
  · exact six_through_70 n small
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 70 ≤ n by omega)
  refine ⟨?_,fun f plan => (distance_spec 3 _).2 _ plan.transfer,tower_lower _ _⟩
  rw [(six_fifth_cell e (by omega)).2.2]
  simpa [start,Propagation.cost,Propagation.base] using cell_plan 3 5 e (by simp [width]; omega)

/-- The unrestricted level-six price supplies the next supporting line. -/
theorem six_sixteen : Replay.Support 6 16 1373 := by
  have prev : Replay.Support 6 (2^(2+1)) (Replay.General.K 3 2) := by
    rw [Replay.General.sixth_constant]
    exact six_eight
  rw [← Replay.General.seven_constant,Replay.General.step]
  intro n c xs leg all
  exact prev.double (by decide) level_six_price c xs leg all

theorem six_sixth_cell (e : Nat) (room : e ≤ 84) :
    EssentialLowerBound (126+e) 6 (643+16*e) ∧ ChangingPath (126+e) 6 (643+16*e) ∧
      distance 3 (126+e) = 2561+64*e := by
  have lower : EssentialLowerBound (126+e) 6 (643+16*e) := by
    intro c xs leg all
    have := six_sixteen c xs leg all
    omega
  have fit : e ≤ width 3 6 := by simpa [width] using room
  obtain ⟨f,path,up⟩ := essential_frame_upper 3 4 e fit
  simp only [show 4+2=6 by rfl,show 3+3=6 by rfl,
    show start 3 6 = 126 by simp [start]] at path
  have low := path.lower_le (⟨0,by decide⟩ : Fin 6) lower
  simp [Propagation.cost,Propagation.base] at up
  have eq : f = 643+16*e := by omega
  have exactDist := Replay.same_cell 3 6 e (643+16*e) fit (by
    simpa [start] using lower) (by simp [Propagation.cost,Propagation.base]; omega)
  exact ⟨lower,eq ▸ path,by simpa [start,Propagation.cost,Propagation.base] using exactDist⟩

theorem six_through_210 (n : Nat) (room : n ≤ 210) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  by_cases small : n ≤ 126
  · exact six_through_126 n small
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 126 ≤ n by omega)
  refine ⟨?_,fun f plan => (distance_spec 3 _).2 _ plan.transfer,tower_lower _ _⟩
  rw [(six_sixth_cell e (by omega)).2.2]
  simpa [start,Propagation.cost,Propagation.base] using cell_plan 3 6 e (by simp [width]; omega)

/-- The unrestricted level-seven price supplies the next supporting line. -/
theorem six_thirty_two : Replay.Support 6 32 4733 := by
  have prev : Replay.Support 6 (2^(3+1)) (Replay.General.K 3 3) := by
    rw [Replay.General.seven_constant]
    exact six_sixteen
  rw [← Replay.General.slopes_constant,Replay.General.step]
  intro n c xs leg all
  exact prev.double (by decide) level_seven_price c xs leg all

theorem six_seventh_cell (e : Nat) (room : e ≤ 120) :
    EssentialLowerBound (210+e) 6 (1987+32*e) ∧ ChangingPath (210+e) 6 (1987+32*e) ∧
      distance 3 (210+e) = 7937+128*e := by
  have lower : EssentialLowerBound (210+e) 6 (1987+32*e) := by
    intro c xs leg all
    have := six_thirty_two c xs leg all
    omega
  have fit : e ≤ width 3 7 := by simpa [width] using room
  obtain ⟨f,path,up⟩ := essential_frame_upper 3 5 e fit
  simp only [show 5+2=7 by rfl,show 3+3=6 by rfl,
    show start 3 7 = 210 by simp [start]] at path
  have low := path.lower_le (⟨0,by decide⟩ : Fin 6) lower
  simp [Propagation.cost,Propagation.base] at up
  have eq : f = 1987+32*e := by omega
  have exactDist := Replay.same_cell 3 7 e (1987+32*e) fit (by
    simpa [start] using lower) (by simp [Propagation.cost,Propagation.base]; omega)
  exact ⟨lower,eq ▸ path,by simpa [start,Propagation.cost,Propagation.base] using exactDist⟩

theorem six_through_330 (n : Nat) (room : n ≤ 330) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  by_cases small : n ≤ 210
  · exact six_through_210 n small
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 210 ≤ n by omega)
  refine ⟨?_,fun f plan => (distance_spec 3 _).2 _ plan.transfer,tower_lower _ _⟩
  rw [(six_seventh_cell e (by omega)).2.2]
  simpa [start,Propagation.cost,Propagation.base] using cell_plan 3 7 e (by simp [width]; omega)

/-- At any later level the new line determines both distances
through the right endpoint of the same cell. -/
theorem six_exact_cell {t e f : Nat}
    (line : Replay.Support 6 (2^(t+1)) (Replay.General.K 3 t))
    (room : e ≤ width 3 (t+3)) (price : 4*f = Propagation.cost 3 (t+3) e + 11) :
    EssentialLowerBound (start 3 (t+3)+e) 6 f ∧ ChangingPath (start 3 (t+3)+e) 6 f ∧
      distance 3 (start 3 (t+3)+e) = Propagation.cost 3 (t+3) e := by
  have lower : EssentialLowerBound (start 3 (t+3)+e) 6 f := by
    intro c xs leg all
    have h := line c xs leg all
    have eq := Replay.General.exact_constant 3 t
    rw [Nat.mul_add] at h
    rw [Replay.General.scale] at eq
    rw [Propagation.cost,Replay.General.scale] at price
    omega
  obtain ⟨d,path,up⟩ := essential_frame_upper 3 (t+1) e room
  have := path.lower_le (⟨0,by decide⟩ : Fin 6) lower
  change 4*d+1 ≤ Propagation.cost 3 (t+3) e + 2*6 at up
  have eq : d = f := by omega
  exact ⟨lower,eq ▸ path,Replay.same_cell _ _ _ _ room lower (by omega)⟩

theorem six_sixty_four : Replay.Support 6 64 15293 := by
  have prev : Replay.Support 6 (2^(4+1)) (Replay.General.K 3 4) := by
    rw [Replay.General.slopes_constant]
    exact six_thirty_two
  rw [← Replay.General.credit_constant,Replay.General.step]
  intro n c xs leg all
  exact prev.double (by decide) level_eight_price c xs leg all

theorem six_eighth_cell (e : Nat) (room : e ≤ 165) :
    EssentialLowerBound (330+e) 6 (5827+64*e) ∧ ChangingPath (330+e) 6 (5827+64*e) ∧
      distance 3 (330+e) = 23297+256*e := by
  have line : Replay.Support 6 (2^(5+1)) (Replay.General.K 3 5) := by
    rw [Replay.General.credit_constant]
    exact six_sixty_four
  have result := six_exact_cell (t := 5) (e := e) (f := 5827+64*e) line
    (by simpa [width] using room) (by simp [Propagation.cost,Propagation.base]; omega)
  simpa [start,Propagation.cost,Propagation.base] using result

theorem six_through_495 (n : Nat) (room : n ≤ 495) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  by_cases small : n ≤ 330
  · exact six_through_330 n small
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 330 ≤ n by omega)
  refine ⟨?_,fun f plan => (distance_spec 3 _).2 _ plan.transfer,tower_lower _ _⟩
  rw [(six_eighth_cell e (by omega)).2.2]
  simpa [start,Propagation.cost,Propagation.base] using cell_plan 3 8 e (by simp [width]; omega)

/-- The initial supporting line and a finite prefix of the prices
give the corresponding prefix of supporting lines. -/
theorem six_verified_line (t : Nat) (up : t ≤ 11) :
    Replay.Support 6 (2^(t+1)) (Replay.General.K 3 t) := by
  induction t with
  | zero => exact Replay.General.line 3 0 (by intro j h; omega)
  | succ t ih =>
    intro n
    by_cases first : t = 0
    · subst t
      rw [Replay.General.first_constant]
      intro c xs leg all
      have low := EssentialShadows.line_of_weight (a := 4) (K := 85)
        (EssentialShadows.fourth_weight_of_cap 1 five) n c xs leg all
      change 4*n ≤ xs.length + 85
      omega
    have old : Replay.Support 6 (2^(t+1)) (Replay.General.K 3 t) := ih (by omega)
    have price : Replay.General.Price 3 t := price_of_bounded (t := t) (by omega) (checked_schedules t (by omega) (by omega))
    rw [Replay.General.step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro c xs leg all
    exact old.double (by decide) price c xs leg all

theorem six_through_knot (t : Nat) (up : t ≤ 11) (n : Nat)
    (room : n ≤ start 3 (t+4)) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) := by
  induction t with
  | zero =>
    simp [start] at room
    exact six_through_70 n (by omega)
  | succ t ih =>
    by_cases small : n ≤ start 3 (t+4)
    · exact ih (by omega) small
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show start 3 (t+4) ≤ n by omega)
    rw [show t+1+4=t+4+1 by omega,next_start 3 (t+4)] at room
    have fit : e ≤ width 3 (t+4) := by omega
    refine ⟨?_,fun f plan => (distance_spec 3 _).2 _ plan.transfer,tower_lower _ _⟩
    have eq := Replay.General.cell_from_support (i := 3) (t := t+1) (e := e)
      (six_verified_line _ up) fit
    rw [show t+1+3=t+4 by omega] at eq
    rw [eq]
    exact cell_plan _ _ _ fit

theorem six_fourteenth_cell (e : Nat) (room : e ≤ 680) :
    EssentialLowerBound (2380+e) 6 (1916931+4096*e) ∧
      ChangingPath (2380+e) 6 (1916931+4096*e) ∧
      distance 3 (2380+e) = 7667713+16384*e := by
  have result := six_exact_cell (t := 11) (e := e) (f := 1916931+4096*e)
    (six_verified_line 11 (by decide)) (by simpa [width] using room)
    (by simp [Propagation.cost,Propagation.base]; omega)
  simpa [start,Propagation.cost,Propagation.base] using result

theorem six_through_3060 (n : Nat) (room : n ≤ 3060) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_through_knot 11 (by decide) n (by simpa [start] using room)

theorem six_fs (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  Replay.General.six_fs_of_positive five six_positive_prices n

theorem six_essential
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = Propagation.cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  Replay.General.six_essential_of_positive five six_positive_prices t e room

/-- Grosu's equality, directly in terms of the six-peg tower distance. -/
theorem six_grosu_of_cap (cap : SlotCapacity.FiveCap) (n : Nat) (size : 5 ≤ n) :
    ∃ f, ChangingPath n 6 f ∧ 4*f = distance 3 n + 11 ∧ EssentialLowerBound n 6 f := by
  obtain ⟨t,e,rfl,fit⟩ := Replay.General.cell_exists 3 n (by simpa [start] using size)
  have room := Nat.le_of_lt fit
  cases t with
  | zero =>
    obtain ⟨low,path⟩ := essential_level_two 3 e room
    have cost : Propagation.cost 3 2 e + 11 = 4*(start 3 2+e) := by
      simp [Propagation.cost,Propagation.base,start]; omega
    have eq := Replay.same_cell 3 2 e _ room low (by omega)
    exact ⟨_,path,by rw [eq]; exact cost.symm,low⟩
  | succ t =>
    obtain ⟨f,path,price,low⟩ := Replay.General.six_essential_of_positive cap six_positive_prices t e room
    have eq := Replay.same_cell 3 (t+3) e f room low (by omega)
    exact ⟨f,path,by rw [eq]; exact price,low⟩

private theorem changing_few (n p : Nat) (lt : n < p) : ChangingPath n p n := by
  induction n generalizing p with
  | zero =>
    intro hole
    let c : Board 0 p := fun i => Fin.elim0 i
    exact ⟨c,c,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Reach.refl _⟩
  | succ n ih =>
    cases p with
    | zero => omega
    | succ p =>
      let A : Fin (p+1) := ⟨0,by omega⟩
      let B : Fin (p+1) := ⟨1,by omega⟩
      have diff : A ≠ B := by simp [A,B]
      have ev : EvacuationLength 0 A B 0 := ⟨[],trivial,fun i => Fin.elim0 i,rfl⟩
      simpa [Nat.one_add] using changing_extend (ih p (by omega)) diff ev

/-- There is a legal essential path of the stated length, and all
essential paths have at least this length, with no endpoint constraints. -/
theorem six_grosu_all_of_cap (cap : SlotCapacity.FiveCap) (n : Nat) :
    ∃ f, (if n < 5 then f=n else 4*f = distance 3 n + 11) ∧
      EssentialLowerBound n 6 f ∧
      ∃ (c : Board n 6) (xs : List (Move n 6)), LegalPath c xs ∧
        (∀ i, Essential.Visits xs i) ∧ xs.length = f := by
  have spec : ∃ f, ChangingPath n 6 f ∧
      (if n < 5 then f=n else 4*f = distance 3 n + 11) ∧ EssentialLowerBound n 6 f := by
    by_cases few : n < 5
    · exact ⟨n,changing_few _ _ (by omega),by rw [if_pos few],Grosu.disk_count _ _⟩
    simp only [if_neg few]
    exact six_grosu_of_cap cap n (by omega)
  obtain ⟨f,path,price,low⟩ := spec
  obtain ⟨c,d,_,changed,xs,leg,last,upper⟩ := path ⟨0,by decide⟩
  have all (i) : Essential.Visits xs i := by
    apply Classical.byContradiction
    intro idle
    have eq := run_stationary c i xs (fun m hm same => idle ⟨m,hm,same⟩)
    rw [last] at eq
    exact changed i eq.symm
  exact ⟨f,price,low,c,xs,leg,all,Nat.le_antisymm upper (low c xs leg all)⟩

/-- The kernel-only implication for any accepted input string. -/
theorem six_from_checked_data (data : String) (ok : validFive data = true) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
    TowerLowerBound n 6 (distance 3 n) ∧
    ∃ f, (if n < 5 then f=n else 4*f = distance 3 n + 11) ∧
      EssentialLowerBound n 6 f ∧
      ∃ (c : Board n 6) (xs : List (Move n 6)), LegalPath c xs ∧
        (∀ i, Essential.Visits xs i) ∧ xs.length = f := by
  have cap := five_of_certificate four data ok
  obtain ⟨plan,least,bound⟩ := Replay.General.six_fs_of_positive cap six_positive_prices n
  exact ⟨plan,least,bound,six_grosu_all_of_cap cap n⟩

theorem six_grosu (n : Nat) (size : 5 ≤ n) :
    ∃ f, ChangingPath n 6 f ∧ 4*f = distance 3 n + 11 ∧ EssentialLowerBound n 6 f :=
  six_grosu_of_cap five n size

theorem six_grosu_all (n : Nat) :
    ∃ f, (if n < 5 then f=n else 4*f = distance 3 n + 11) ∧
      EssentialLowerBound n 6 f ∧
      ∃ (c : Board n 6) (xs : List (Move n 6)), LegalPath c xs ∧
        (∀ i, Essential.Visits xs i) ∧ xs.length = f :=
  six_grosu_all_of_cap five n

end Hanoi.FreeSlots
