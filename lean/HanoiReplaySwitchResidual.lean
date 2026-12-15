import HanoiReplaySwitchFourteen

namespace Hanoi.Replay.Switch
open Essential General

/-- From level fifteen onwards, exclude the explicit constructions at the
switch and at launch. Also test every earlier copying horizon. -/
def ResidualSchedules (t : Nat) : Prop :=
  ∀ {n} (c : Board n 6) (left xs : List (Move n 6)) (P Q : Fin 6)
    (f b : Fin n) (pre mid post : List (Move n 6)) (r : Nat) (B : Fin 6) (u : Nat),
    Oriented c left xs P Q f → Obstructed t c left xs P Q →
    ShortRight 0 t c left xs → Located c xs P Q f b pre mid post r B →
    work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t →
    ScanTests t c left xs P Q r pre mid u 0 →
    Range t (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)) →
    (0 < count (Ordinary c xs P b) → ∀ y z, Horizon c P Q r pre mid y z →
      Walk t (count (Shares c xs P r)) (count (Touched c xs P r y)) 0) →
    (0 < count (Ordinary c xs P b) → ∀ y z, Horizon c P Q r pre mid y z →
      PacketFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) 0
        (2^(t+1)*count (Touched c xs P r y)) →
      ∃ k, TwinCase t (count (Shares c xs P r)) (count (Touched c xs P r y)) k) →
    (∀ y z k, pre = y++z → Scan P Q r (run c y) (z++mid) k →
      ¬BeforeFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
        (work (fun i => i.val < r) mid) (count (Touched c xs P r y)) k) →
    ¬LaunchFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (work (fun i => i.val < r) mid) →
    (TwoPegs P Q (high r (run c pre) mid) →
      ¬PairFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
        (work (fun i => i.val < r) mid)) →
    ¬FinalFits t (count (Shares c xs P r)) (count (Touched c xs P r (pre++mid)))
      (touchedWork c xs P r b pre mid) →
    CanClear 0 t c xs left (pre++mid) r P Q B

theorem bounded_of_residual {t : Nat} (pos : 1 ≤ t) (s : ResidualSchedules t) :
    BoundedSchedules t := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  apply Classical.byContradiction
  intro fail
  apply fail
  apply s c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  · exact fun ord _ _ hor => (hor.landing xs).walk loc o short pos ord
      (loc.few_after o short pos tight) tight fail
  · exact fun ord _ _ hor => hor.failure loc o short pos ord
      (loc.few_after o short pos tight) tight fail
  · exact fun y z k split h fit => fail (loc.before_fits o pos split h fit)
  · exact fun fit => fail (loc.launch_fits o pos tests.after fit)
  · exact fun parks fit => fail (loc.pair_fits o pos parks fit)
  · exact fun fit => fail (loc.final_fits o pos fit)

theorem checked_schedules (t : Nat) (pos : 1 ≤ t) (up : t ≤ 10) : BoundedSchedules t := by
  by_cases eq : t = 1
  · subst t
    exact level_five_schedules
  by_cases eq : t = 2
  · subst t
    exact level_six_schedules
  by_cases eq : t = 3
  · subst t
    exact level_seven_schedules
  by_cases eq : t = 4
  · subst t
    exact level_eight_schedules
  by_cases eq : t = 5
  · subst t
    exact level_nine_schedules
  by_cases eq : t = 6
  · subst t
    exact level_ten_schedules
  by_cases eq : t = 7
  · subst t
    exact level_eleven_schedules
  by_cases eq : t = 8
  · subst t
    exact level_twelve_schedules
  by_cases eq : t = 9
  · subst t
    exact level_thirteen_schedules
  have eq : t = 10 := by omega
  subst t
  exact level_fourteen_schedules

theorem remaining_of_residual (rest : ∀ t, 11 ≤ t → ResidualSchedules t)
    (t : Nat) (pos : 1 ≤ t) : RemainingSchedules t := by
  apply remaining_of_bounded pos
  by_cases up : t ≤ 10
  · exact checked_schedules t pos up
  exact bounded_of_residual pos (rest t (by omega))

end Hanoi.Replay.Switch
