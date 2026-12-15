import HanoiReplaySwitchTwelve

namespace Hanoi.Replay.Switch
open Essential General

def limitsThirteen : Nat → Nat
  | 1 => 217
  | 2 => 178
  | 3 => 142
  | 4 => 110
  | 5 => 52
  | 7 => 21
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem thirteen_table : verifyLevel 9 380 limitsThirteen := by decide +kernel

theorem level_thirteen_schedules : BoundedSchedules 9 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) thirteen_table

theorem level_thirteen_price : Price 3 9 :=
  price_of_bounded (by decide) level_thirteen_schedules

def limitsFourteen : Nat → Nat
  | 1 => 395
  | 2 => 327
  | 3 => 267
  | 4 => 216
  | 5 => 137
  | 6 => 35
  | 7 => 71
  | 8 => 29
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem fourteen_table : verifyLevel 10 822 limitsFourteen := by decide +kernel

theorem level_fourteen_schedules : BoundedSchedules 10 :=
  schedules_of_table (by decide) (by simp [Propagation.start]) fourteen_table

theorem level_fourteen_price : Price 3 10 :=
  price_of_bounded (by decide) level_fourteen_schedules

end Hanoi.Replay.Switch
