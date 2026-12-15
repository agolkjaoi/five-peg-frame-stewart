import HanoiReplaySwitchEleven

/-! Ten shares. With many visitors all requests together miss a
common peg. Use the nine-disk selection on all but one share and
charge that omitted disk in addition to the three erased ranks. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r g q e m w x : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}

theorem Located.ten_start (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (ten : count (Shares c xs P r) = 10)
    (miss : ¬Complete P Q (high r c (pre++mid)))
    (fund : 12 ≤ work (Shares c xs P r) pre + work (fun i => i.val < r) mid) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  obtain ⟨A,atA,away⟩ := missed miss
  let S := Shares c xs P r
  have seen (i) (si : S i) := o.shared (Nat.le_trans loc.bound loc.upper) i si.1 si.2
  obtain ⟨R,inside,nine⟩ := choose_size (S := S) (d := 9) (by unfold S; omega)
  obtain ⟨J,sub,size,d,gather,price⟩ := select_nine (S := R) (front := [])
    o.ne o.l o.offP (fun i ri => seen i (inside i ri))
    (fun i ri => o.offQ.start (inside i ri).1.2) nine A
  have incl (i) (ji : J i) := inside i (sub i ji)
  have init (i) (ji : J i) : CommonPeg P Q (c i) :=
    ⟨(incl i ji).2,o.offQ.start (incl i ji).1.2⟩
  have ini (i) := init _ ((members J _).mpr ⟨i,rfl⟩)
  obtain ⟨ys,leg,op,oq,last,bill⟩ := common_path (c := c ∘ (ranks J).get) o.ne ini atA gather
  have len : (ranks J).length = 6 := size
  have tail : Service (n := (ranks J).length) (fun _ => A) P Q B
      (high r c (pre++mid)) (limit (ranks J).length) :=
    Service.finish o.ne ⟨loc.cut.away,loc.cut.other⟩ (fun _ => ⟨atA,away⟩)
      (small_gather _ _ (Nat.le_of_eq len))
  have svc := tail.prepend leg op oq last bill
  rw [congrArg limit len,show limit 6 = 17 by rfl] at svc
  apply Service.can_clear (start := []) (rest := pre++mid) rfl incl
    (fun i ji h => (init i ji).1 (h.start_of_idle (by simp [Visits]))) svc
  let D := fun i => S i ∧ ¬R i
  let E := fun i => R i ∧ ¬J i
  have leftOver : count D + count R = count S := remove_size inside
  have extra := work_many (k := 1) (xs := left) (S := D) (fun i h => work_seen (seen i h.1))
  have cost : work E left + work D left ≤ work (fun i => ¬Keep xs r J i) left := by
    rw [← show work (fun i => E i ∨ D i) left = _ from work_partition left
      (fun _ _ => Iff.rfl) (fun _ h k => k.2 h.1)]
    apply work_mono
    intro i u keep
    rcases u with u|u
    · exact u.2 (keep.resolve_left (fun no => no (inside i u.1).1))
    exact u.2 (sub i (keep.resolve_left (fun no => no u.1.1)))
  rw [List.append_nil] at price
  change d ≤ 12 + work E left at price
  change count S = 10 at ten
  apply loc.packet_budget (by decide) incl
  rw [show work J [] = 0 by rfl,ten,size]
  omega

theorem Located.ten_cap (loc : Located c xs P Q f b pre mid post r B)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (ten : count (Shares c xs P r) = 10) :
    work (Shares c xs P r) pre + work (fun i => i.val < r) mid ≤ 13 := by
  have le := rg.joint
  have low := loc.prefix_line 2
  have part := loc.group_work (ys := pre) (fun i hi => by
    rw [loc.cut.split,List.append_assoc,visits_append]; exact .inl hi)
  rw [work_append,part,ten] at le
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at le low
  omega

theorem Located.ten_miss (loc : Located c xs P Q f b pre mid post r B)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (ten : count (Shares c xs P r) = 10)
    (many : 4 ≤ count (Touched c xs P r pre)) :
    ¬Complete P Q (high r c (pre++mid)) := by
  intro full
  have hit (i) (si : Shares c xs P r i) : Visits (pre++mid) i := by
    have active := loc.observed_move (front := []) (us := pre) rfl full si.1 si.2
    exact active
  have credit := extra_work (S := Shares c xs P r) (D := Touched c xs P r pre)
    (fun _ h => h.1) hit (by
      intro i ti
      rw [work_append]
      have := entry_exit ti.1.2 (loc.share_exit ti.1) ti.2
      omega)
  have le := work_mono (A := Shares c xs P r) (C := fun i => i.val < r)
    (fun _ si => si.1.1) mid
  rw [work_append] at credit
  have cap := loc.ten_cap rg ten
  omega

theorem ten_alternatives (h : VisitsBound 10 q e m w x) (cap : x ≤ 13) :
    FinalFits 2 10 e x ∨
    (5 ≤ q ∧ 12 ≤ x) ∨
    (0 < w ∧ 5*w+43 < 8*10+e+q ∧ PairFits 2 10 q m) := by
  obtain ⟨early,size,cost,late,bottom,moves⟩ := h
  by_cases few : e ≤ 4
  · exact .inl ⟨6,by decide,by omega,by simp [limit]; omega⟩
  by_cases enough : e = 5 ∧ 8 ≤ x
  · exact .inl ⟨5,by decide,by omega,by simp [limit]; omega⟩
  by_cases many : 5 ≤ q
  · exact .inr (.inl ⟨many,by omega⟩)
  refine .inr (.inr ⟨by omega,by omega,?_⟩)
  by_cases three : q ≤ 3
  · exact ⟨4,2,24,by omega,by omega,by decide,by decide,by decide,by omega⟩
  exact ⟨5,1,28,by omega,by omega,by decide,by decide,by decide,by omega⟩

theorem Located.ten_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 2 c left xs)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 2 <
      2^(2+1)*count (Low xs r) + towerChargeAt 1 2)
    (ten : count (Shares c xs P r) = 10) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  have ord := rg.level_six.1
  have h := loc.visits_bound (by omega)
  rw [ten] at h
  have cap := Nat.le_trans loc.touch_upper (loc.ten_cap rg ten)
  rcases ten_alternatives h cap with simple | ⟨many,bill⟩ | ⟨moved,bound,fit⟩
  · exact loc.final_fits o (by decide) (by rwa [ten])
  · exact loc.ten_start o ten (loc.ten_miss rg ten (by omega)) (Nat.le_trans bill loc.touch_upper)
  have nz : mid ≠ [] := by
    rintro rfl
    simp [work] at moved
  have q := loc.touched_bounds.1
  have e := loc.touched_bounds.2
  have park := loc.two_parks_six o rg (loc.few_after o short (by decide) tight) nz (by omega)
  exact loc.pair_fits o (by decide) park (by rwa [ten])

/-- Every admissible arm at level six now has a clearance schedule. -/
theorem level_six_schedules : BoundedSchedules 2 := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  by_cases small : count (Shares c xs P r) ≤ 9
  · exact loc.six_small o short rg tight small
  by_cases ten : count (Shares c xs P r) = 10
  · exact loc.ten_clear o short rg tight ten
  have cap := rg.level_six
  exact loc.eleven_clear o rg (by omega)

/-- The unrestricted six-peg replay inequality with weight eight. -/
theorem level_six_price : Price 3 2 :=
  six_price (short_all 2) (schedules_of_remaining (by decide)
    (remaining_of_bounded (by decide) level_six_schedules))

end Hanoi.Replay.Switch
