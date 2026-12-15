import HanoiReplaySwitchScan
import HanoiReplayCornerComplete

/-! Count entries to the private peg. The two moves per touched share
are still available after paying for copies of any untouched shares. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual Propagation

variable {n p k r t : Nat} {P Q B : Fin p} {f b i : Fin n} {c : Board n p}
    {xs pre mid post : List (Move n p)} {S : Fin n → Prop}

theorem work_seen (v : Visits xs i) : 1 ≤ work (fun j => j = i) xs := by
  obtain ⟨m,hm,eq⟩ := v
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem hm
  rw [work_append]
  simp [work,List.countP_cons,eq]
  omega

theorem work_many (each : ∀ i, S i → k ≤ work (fun j => j = i) xs) :
    k*count S ≤ work S xs := by
  generalize h : count S = a
  induction a using Nat.strongRecOn generalizing S with
  | ind a ih =>
    by_cases any : ∃ i, S i
    case neg =>
      have e := count_zero (fun i hi => any ⟨i,hi⟩)
      rw [← h,e,Nat.mul_zero]; omega
    obtain ⟨i,hi⟩ := any
    let T := fun j => S j ∧ j ≠ i
    have eq : count T + 1 = a := (count_remove hi).trans h
    have rest := ih (count T) (by omega) (S := T) (fun _ m => each _ m.1) rfl
    have parts : work S xs = work T xs + work (fun j => j = i) xs := by
      apply work_partition
      · intro j _
        by_cases m : j = i <;> simp [T,m,hi]
      · exact fun _ z => z.2
    rw [parts,← eq,Nat.mul_succ]
    exact Nat.add_le_add rest (each _ hi)

theorem entry_exit (start : c i ≠ P) (finish : run c xs i ≠ P)
    (hit : AtPeg c xs i P) : 2 ≤ work (fun j => j = i) xs := by
  obtain ⟨us,vs,rfl,atP⟩ := hit
  have enter : Visits us i := Classical.byContradiction fun no =>
    start ((run_stationary c i us (fun a ha e => no ⟨a,ha,e⟩)).symm.trans atP)
  rw [run_append] at finish
  have leave : Visits vs i := Classical.byContradiction fun no =>
    finish ((run_stationary (run c us) i vs (fun a ha e => no ⟨a,ha,e⟩)).trans atP)
  rw [work_append]
  exact Nat.add_le_add (work_seen enter) (work_seen leave)

theorem Located.share_exit (loc : Located c xs P Q f b pre mid post r B)
    (hi : Shares c xs P r i) : run c pre i ≠ P := by
  rcases loc.start with ⟨nil,_⟩ | ⟨d,D,vs,hd,_,rest,_,_⟩
  · rw [nil]; exact hi.2
  have ne : i ≠ d := fun e => hi.2 (e.symm ▸ hd.2.2)
  have out := loc.at_start.2 ⟨d,hd⟩ i hi.1
  rw [rest,run_append] at out
  simpa [run,place,ne] using out


def Touched (c : Board n p) (xs : List (Move n p)) (P : Fin p)
    (r : Nat) (pre : List (Move n p)) (i : Fin n) :=
  Shares c xs P r i ∧ AtPeg c pre i P

theorem Located.entries (loc : Located c xs P Q f b pre mid post r B) :
    2*count (Touched c xs P r pre) ≤ work (Touched c xs P r pre) pre :=
  work_many (fun _ h => entry_exit h.1.2 (loc.share_exit h.1) h.2)

theorem Located.entries_copies {J : Fin n → Prop} (loc : Located c xs P Q f b pre mid post r B)
    (sub : ∀ i, J i → Shares c xs P r i) (free : ∀ i, J i → ¬AtPeg c pre i P) :
    2*count (Touched c xs P r pre) + work J pre ≤ work (Shares c xs P r) pre := by
  let U := fun i => Touched c xs P r pre i ∨ J i
  have le := work_mono (A := U) (C := Shares c xs P r)
    (fun i h => h.elim (fun hi => hi.1) (sub i)) pre
  have eq : work U pre = work (Touched c xs P r pre) pre + work J pre :=
    work_partition _ (fun _ _ => Iff.rfl) (fun i a b => free i b a.2)
  rw [eq] at le
  exact Nat.le_trans (Nat.add_le_add_right loc.entries _) le

variable {c : Board n 6} {P Q B : Fin 6} {xs pre mid post left : List (Move n 6)}

/-- Interval payments and entry payments apply to disjoint sets of
moves. This is the test for keeping any untouched packet at t. -/
theorem Located.entry_schedule {J : Fin n → Prop}
    (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t) (ne : P ≠ Q)
    (sub : ∀ i, J i → Shares c xs P r i)
    (free : ∀ i, J i → ¬AtPeg c pre i P)
    (h : Scan P Q r (run c pre) mid k)
    (pay : 2^(t+1)*count (Shares c xs P r) + (k+3)*frameFour (count J) ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left +
        2*count (Touched c xs P r pre) + work (fun i => i.val < r) mid) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨A,a,route⟩ := h.route ⟨loc.cut.away,loc.cut.other⟩
  apply loc.route ne (start := pre) (rest := mid) rfl sub free a route
  apply loc.packet_budget pos sub
  have cost := loc.entries_copies sub free
  rw [show 2+(k+1) = k+3 by omega]
  omega


/-- A single share which defeats both constructions must have entered
P before t. Each scan before t then has at least μ completions. -/
theorem Located.one_obstruction (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q) (one : count (Shares c xs P r) = 1)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B) :
    (∃ i, Touched c xs P r pre i) ∧
    ∀ u, Scan P Q r c pre u →
      2^(t+1) ≤ u ∧ 2^(t+1) + work (Shares c xs P r) pre < u+3 := by
  have touched : ∃ i, Touched c xs P r pre i := by
    apply Classical.byContradiction
    intro no
    exact fail (loc.one_free pos ne one (fun i hi h => no ⟨i,hi,h⟩))
  refine ⟨touched,?_⟩
  obtain ⟨i,hi⟩ := touched
  have le := work_mono (A := fun j => j = i) (C := Shares c xs P r)
    (fun _ e => e.symm ▸ hi.1) pre
  have two := entry_exit hi.1.2 (loc.share_exit hi.1) hi.2
  intro u h
  have gap := Nat.lt_of_not_ge (fun fit => fail (loc.one_scan pos ne one h fit))
  exact ⟨by omega,gap⟩

/-- Explicit tests on the two actual scans. None of these tests
quantifies over candidate replay paths. -/
structure ScanTests (t : Nat) (c : Board n 6) (left xs : List (Move n 6))
    (P Q : Fin 6) (r : Nat) (pre mid : List (Move n 6)) (u v : Nat) : Prop where
  before : Scan P Q r c pre u
  after : Scan P Q r (run c pre) mid v
  share : ∃ i, Shares c xs P r i
  low : work (Shares c xs P r) pre + work (fun i => i.val < r) mid <
      2^(t+1)*count (Shares c xs P r)
  outside : ∀ a z, pre++mid = a++z → ∃ i, Low xs r i ∧ run c a i ≠ P
  single : count (Shares c xs P r) = 1 →
    (∃ i, Touched c xs P r pre i) ∧ 2^(t+1) ≤ u ∧
      2^(t+1) + work (Shares c xs P r) pre < u+3
  initial : ∀ J, (∀ i, J i → Shares c xs P r i) →
    2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left +
      work (Shares c xs P r) pre + work (fun i => i.val < r) mid <
    2^(t+1)*count (Shares c xs P r) + (u+v+4)*frameFour (count J)
  launch : ∀ J, (∀ i, J i → Shares c xs P r i) → (∀ i, J i → ¬AtPeg c pre i P) →
    2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left +
      2*count (Touched c xs P r pre) + work (fun i => i.val < r) mid <
    2^(t+1)*count (Shares c xs P r) + (v+3)*frameFour (count J)


theorem Located.scan_tests (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B) :
    ∃ u v, ScanTests t c left xs P Q r pre mid u v := by
  have dst : CommonPeg P Q B := ⟨loc.cut.away,loc.cut.other⟩
  obtain ⟨u,h⟩ := scan (by decide : 5 ≤ 6) dst r c pre
  obtain ⟨v,g⟩ := scan (by decide : 5 ≤ 6) dst r (run c pre) mid
  refine ⟨u,v,h,g,loc.has_share pos tight,loc.share_allowance pos tight,?_,?_,?_,?_⟩
  · intro a z split
    exact loc.outsider (i := 1) (vs := z++post.take 1) pos (fun j _ => five j)
      tight (by rw [split,List.append_assoc])
  · intro one
    have blocked := loc.one_obstruction pos ne one fail
    exact ⟨blocked.1,blocked.2 u h⟩
  · intro J sub
    exact Nat.lt_of_not_ge (fun pay => fail (loc.both_scans pos ne sub h g pay))
  · intro J sub free
    exact Nat.lt_of_not_ge (fun pay => fail (loc.entry_schedule pos ne sub free g pay))

/-- Only schedules remaining after all tests above are required. -/
def RemainingSchedules (t : Nat) : Prop :=
  ∀ {n} (c : Board n 6) (left xs : List (Move n 6)) (P Q : Fin 6)
    (f b : Fin n) (pre mid post : List (Move n 6)) (r : Nat) (B : Fin 6) (u v : Nat),
    Oriented c left xs P Q f → Obstructed t c left xs P Q →
    ShortRight 0 t c left xs → Located c xs P Q f b pre mid post r B →
    work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t →
    ScanTests t c left xs P Q r pre mid u v →
    CanClear 0 t c xs left (pre++mid) r P Q B

theorem schedules_of_remaining (pos : 1 ≤ t) (h : RemainingSchedules t) :
    Schedules 0 t := by
  intro n c left xs P Q f b pre mid post r B o obs short loc tight
  apply Classical.byContradiction
  intro fail
  obtain ⟨u,v,tests⟩ := loc.scan_tests pos o.ne tight fail
  exact fail (h c left xs P Q f b pre mid post r B u v o obs short loc tight tests)

theorem six_fs_of_remaining (cap : SlotCapacity.FiveCap)
    (rest : ∀ t, 1 ≤ t → RemainingSchedules t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_schedules cap (fun t pos => schedules_of_remaining pos (rest t pos)) n

theorem six_essential_of_remaining (cap : SlotCapacity.FiveCap)
    (rest : ∀ t, 1 ≤ t → RemainingSchedules t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_schedules cap (fun j pos => schedules_of_remaining pos (rest j pos)) t e room

end Hanoi.Replay.Switch
