import HanoiReplayBand
open Hanoi.Replay.General

#print Band
#print BandCases
#check Band.bounds
#check Band.shared
#check band_price
#check band_prices
#check band_tower
#check band_failure
#check six_second_only
#print axioms band_tower
#print axioms band_failure
#print axioms six_second_only

-- One index on each of six and seven pegs suffices for the
-- seven-peg cell from 56 to 126 disks, inclusive.
example (a : BandCases 0 0) (b : BandCases 1 0) (e : Nat) (room : e ≤ 70) :
    Hanoi.Propagation.distance 4 (56+e) = 351+16*e := by
  have tests : ∀ h j, h < 2 → j < 1 → BandCases h j := by
    intro h j hh hj
    rw [show j=0 by omega]
    rcases (show h=0 ∨ h=1 by omega) with rfl | rfl
    · exact a
    · exact b
  have eq := band_tower 2 1 e (by simpa [Hanoi.Propagation.width] using room) tests
  simpa [Hanoi.Propagation.start,Hanoi.Propagation.cost,Hanoi.Propagation.base] using eq
