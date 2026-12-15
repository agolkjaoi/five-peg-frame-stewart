import HanoiFreeCertificate

/-! The large finite computation is isolated in this module. The
certificate is data only. Changing it requires checking it again.
This step uses Lean's native_decide and trusts native evaluation. -/
namespace Hanoi.FreeSlots

def certificate : String := include_str "../data/free-slots-cover.txt"

set_option maxHeartbeats 0 in
theorem checked_five : validFive certificate = true := by native_decide

end Hanoi.FreeSlots
