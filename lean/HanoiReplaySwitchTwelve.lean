import HanoiReplaySwitchTable

namespace Hanoi.Replay.Switch
open Essential General

def limitsEleven : Nat → Nat
  | 1 => 66
  | 2 => 53
  | 3 => 38
  | 4 => 23
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem eleven_table : verifyLevel 7 145 limitsEleven := by decide +kernel

theorem level_eleven_schedules : BoundedSchedules 7 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) eleven_table

theorem level_eleven_price : Price 3 7 :=
  price_of_bounded (by decide) level_eleven_schedules

def limitsTwelve : Nat → Nat
  | 1 => 119
  | 2 => 96
  | 3 => 73
  | 4 => 52
  | 5 => 13
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem twelve_table : verifyLevel 8 211 limitsTwelve := by decide +kernel

theorem level_twelve_schedules : BoundedSchedules 8 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) twelve_table

theorem level_twelve_price : Price 3 8 :=
  price_of_bounded (by decide) level_twelve_schedules

end Hanoi.Replay.Switch
