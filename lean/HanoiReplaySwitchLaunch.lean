import HanoiReplaySwitchPair

/-! Direct gathering on the missed peg and transfer at the end.
At level five, up to six shares, the unresolved part requires all
or all but one share to have touched the private peg before launch. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n t r u g q e m x w : Nat} {c : Board n 6} {P Q B A : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}

def LaunchFits (t g q m : Nat) :=
  ∃ j, j ≤ 6 ∧ j+q ≤ g ∧
    2^(t+1)*g + 2*limit j ≤ 2*2^(t+1)*j + (g-j) + (2*q+m)

theorem Located.launch_fits (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t)
    (h : Scan P Q r (run c pre) mid 0)
    (fit : LaunchFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (work (fun i => i.val < r) mid)) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨j,sm,room,pay⟩ := fit
  let S := Shares c xs P r
  let D := Touched c xs P r pre
  let T := fun i => S i ∧ ¬D i
  have sz : count T + count D = count S := remove_size (fun _ h => h.1)
  change j + count D ≤ count S at room
  obtain ⟨J,inc,size⟩ := choose_size (S := T) (d := j) (by omega)
  have sub (i) (hi : J i) := (inc i hi).1
  have free (i) (hi : J i) : ¬AtPeg c pre i P := fun h => (inc i hi).2 ⟨sub i hi,h⟩
  have init (i) (hi : J i) : CommonPeg P Q (run c pre i) :=
    ⟨loc.share_exit (sub i hi),fun eq => loc.cut.off.stays (loc.cut.off.start (sub i hi).1.2)
      ⟨pre,mid++post,by rw [loc.cut.split,List.append_assoc],eq⟩⟩
  have ini (i) := init _ ((members J _).mpr ⟨i,rfl⟩)
  have len : (ranks J).length = j := size
  have small := Nat.le_trans (Nat.le_of_eq len) sm
  obtain ⟨U,a,off⟩ := h.missed_peg
  obtain ⟨ys,path,op,oq,last,cost⟩ := common_path (c := run c pre ∘ (ranks J).get) o.ne ini a
    (small_gather _ _ small)
  have tail : Service (n := (ranks J).length) (fun _ => U) P Q B
      (high r (run c pre) mid) (limit (ranks J).length) :=
    Service.finish o.ne ⟨loc.cut.away,loc.cut.other⟩ (fun _ => ⟨a,off⟩)
      (small_gather _ _ small)
  have svc := tail.prepend path op oq last cost
  rw [congrArg limit len,← Nat.two_mul] at svc
  apply Service.can_clear (start := pre) (rest := mid) rfl sub free svc
  exact loc.launch_budget o pos sub free (by rwa [size])

theorem Located.touched_charge (loc : Located c xs P Q f b pre mid post r B) :
    count (Touched c xs P r (pre++mid)) + count (Touched c xs P r pre) +
      work (Ordinary c xs P b) mid ≤ touchedWork c xs P r b pre mid := by
  unfold touchedWork
  apply Nat.add_le_add_right
  apply extra_work
  · exact fun _ h => ⟨h.1,h.2.front mid⟩
  · exact fun i hi => Classical.byContradiction (fun idle => hi.1.2 (hi.2.start_of_idle idle))
  · intro i hi
    rw [work_append]
    have := entry_exit hi.1.2 (loc.share_exit hi.1) hi.2
    omega

/-- The scalar alternatives below retain the work of the ordinary
disks between the cuts separately. -/
structure VisitsBound (g q e m w x : Nat) : Prop where
  early : q ≤ e
  size : e ≤ g
  cost : e+q+w ≤ x
  late : e+w ≤ q+m
  bottom : e > q → 1 ≤ w
  moves : 0 < m → 1 ≤ w

theorem Located.visits_bound (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b)) :
    VisitsBound (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (count (Touched c xs P r (pre++mid))) (work (fun i => i.val < r) mid)
      (work (Ordinary c xs P b) mid) (touchedWork c xs P r b pre mid) := by
  refine ⟨count_subset (fun _ h => ⟨h.1,h.2.front mid⟩),count_subset (fun _ h => h.1),
    loc.touched_charge,?_,?_,?_⟩
  · have late := loc.touched_bounds.1
    rw [loc.group_work (ys := mid) (fun i h => by
      rw [loc.cut.split,visits_append,visits_append]
      exact .inl (.inr h))]
    omega
  · intro gap
    apply loc.started_mid ord
    rintro rfl
    simp at gap
  · intro hit
    apply loc.started_mid ord
    rintro rfl
    simp [work] at hit

/-- A residual case in level five has at most one share still
eligible at launch. Even that one is possible only for g = 5 or 6. -/
def HardFive (g q m : Nat) : Prop :=
  g ≤ 6 ∧ (q = g ∨ (g = 5 ∧ q = 4 ∧ m = 0) ∨ (g = 6 ∧ q = 5 ∧ m ≤ 2))

theorem launch_cases (h : VisitsBound g q e m w x) (size : g ≤ 6)
    (stop : ¬FinalFits 1 g e x) (start : ¬LaunchFits 1 g q m) :
    HardFive g q m ∨ (g = 6 ∧ q ≤ 1 ∧ 4 ≤ e ∧ w ≤ 2 ∧ PairFits 1 g q m) := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  have a (r : 1+e ≤ g) : x+6 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact stop ⟨1,by decide,r,by simp [limit]; omega⟩
  have b (r : 2+e ≤ g) : x+11 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact stop ⟨2,by decide,r,by simp [limit]; omega⟩
  have d (r : 3+e ≤ g) : x+16 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact stop ⟨3,by decide,r,by simp [limit]; omega⟩
  have f (r : 4+e ≤ g) : x+19 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact stop ⟨4,by decide,r,by simp [limit]; omega⟩
  have j (r : 1+q ≤ g) : 2*q+m+5 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact start ⟨1,by decide,r,by simp [limit]; omega⟩
  have k (r : 2+q ≤ g) : 2*q+m+8 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact start ⟨2,by decide,r,by simp [limit]; omega⟩
  have l (r : 3+q ≤ g) : 2*q+m+11 < 3*g := by
    apply Nat.lt_of_not_ge
    intro le
    exact start ⟨3,by decide,r,by simp [limit]; omega⟩
  by_cases all : q = g
  · exact .inl ⟨size,.inl all⟩
  specialize j (by omega)
  by_cases last : q+1 = g
  · left
    refine ⟨size,?_⟩
    by_cases same : q = e
    · specialize a (by omega)
      omega
    omega
  specialize k (by omega)
  by_cases same : q+2 = g
  · specialize b (by omega : 2+e ≤ g)
    omega
  specialize l (by omega)
  have high : 4 ≤ e := by
    by_cases two : 2+e ≤ g
    · specialize b two
      by_cases three : 3+e ≤ g
      · specialize d three
        by_cases four : 4+e ≤ g
        · specialize f four; omega
        omega
      omega
    omega
  right
  refine ⟨by omega,by omega,high,by omega,2,2,12,by omega,by omega,by decide,by decide,by decide,?_⟩
  omega

theorem Located.six_parks (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (h : Scan P Q r (run c pre) mid 0)
    (six : count (Shares c xs P r) = 6) (early : count (Touched c xs P r pre) ≤ 1)
    (many : 4 ≤ count (Touched c xs P r (pre++mid))) (few : work (Ordinary c xs P b) mid ≤ 2) :
    TwoPegs P Q (high r (run c pre) mid) := by
  have nz : mid ≠ [] := by
    intro h
    rw [h,List.append_nil] at many
    omega
  apply Classical.byContradiction
  intro one
  obtain ⟨A,a,free⟩ := h.missed_peg
  have line := loc.one_park_cost o.ne nz (A := A) ⟨a,free⟩ one
  have upper := rg.level_five.2.2.2.2.2.2
  rw [six,loc.group_work (ys := pre++mid) (fun i v => by
    rw [loc.cut.split,visits_append]; exact .inl v),work_append] at upper
  have cost := loc.touched_charge
  unfold touchedWork at cost
  have saved := work_mono (A := Touched c xs P r (pre++mid)) (C := Shares c xs P r)
    (fun _ hi => hi.1) (pre++mid)
  omega

theorem Located.hard_five (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (tests : ScanTests 1 c left xs P Q r pre mid u 0)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (fail : ¬CanClear 0 1 c xs left (pre++mid) r P Q B) :
    HardFive (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (work (fun i => i.val < r) mid) := by
  have cap := rg.level_five.2.2.2.1
  have size : count (Shares c xs P r) ≤ 6 := by
    by_cases nine : count (Shares c xs P r) = 9
    · exact False.elim (fail (loc.nine_clear o short tight tests.before nine))
    by_cases eight : count (Shares c xs P r) = 8
    · exact False.elim (fail (loc.eight_clear o short tight tests.before eight))
    by_cases seven : count (Shares c xs P r) = 7
    · exact False.elim (fail (loc.seven_clear o short tests rg seven))
    omega
  have ord := rg.level_five.1
  rcases launch_cases (loc.visits_bound (by omega)) size
      (fun fit => fail (loc.final_fits o (Nat.le_refl _) fit))
      (fun fit => fail (loc.launch_fits o (Nat.le_refl _) tests.after fit))
      with hard|⟨six,early,many,few,pair⟩
  · exact hard
  have parks := loc.six_parks o rg tests.after six early many few
  exact False.elim (fail (loc.pair_fits o (Nat.le_refl _) parks pair))

end Hanoi.Replay.Switch
