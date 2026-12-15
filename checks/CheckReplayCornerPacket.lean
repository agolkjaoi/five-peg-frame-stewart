import HanoiReplayCornerCore

open Hanoi Hanoi.Essential Hanoi.Replay Hanoi.Replay.Switch

#print axioms fold_path
#print axioms unfold_path
#print axioms earlier_left
#print axioms Stage.small
#print axioms Stage.high_share
#print axioms Stage.second_slot
#print axioms short_of_corner
#print axioms mount
#print axioms Land.activate
#print axioms Packet.prepend
#print axioms Packet.direct
#print axioms Corner.pay
#print axioms Packet.band
#print axioms packet_level_five
#print axioms short_of_packet
#print axioms six_fs_of_packets
#print axioms six_essential_of_packets
#check six_fs_of_packets
#check six_essential_of_packets
#print PacketCases
#print axioms Packet.pull
#print axioms land_or_direct
#print axioms Packet.tight
#print axioms packet_of_reduced
#print axioms reduced_level_five
#print axioms level_five_witness
#check level_five_witness
#print axioms six_fs_of_reduced
#print axioms six_essential_of_reduced
#check six_fs_of_reduced
#check six_essential_of_reduced
#print ReducedCases

namespace CornerTest

/- Two real shares, one smaller private rank and two opposite owners.
The first step on the left is paid preparation. The packet starts on
the first owner's peg, so its right gathering is empty. -/
def c : Board 5 6 := fun i => if i = 0 then 5 else if i = 4 then 2 else 1
def prep : List (Move 5 6) := [(4,4)]
def left : List (Move 5 6) := [(0,4),(1,3),(2,5)]
def right : List (Move 5 6) := [(1,3),(2,2),(3,0)]
def S : List (Fin 6) := [1,2,3]
def F (i : Fin 2) : Fin 5 := ⟨i.val+1,by omega⟩

theorem index (i : Fin 5) :
    Visits (prep++left) i ∧ Visits right i ↔ ∃ j, F j = i := by
  simp [Visits,prep,left,right,F,Fin.ext_iff]
  constructor
  · intro h
    by_cases first : i = 1
    · exact ⟨0,by omega⟩
    exact ⟨1,by omega⟩
  rintro ⟨j,e⟩
  omega

theorem size : count (fun i => Visits (prep++left) i ∧ Visits right i) = 2 := by
  refine Eq.trans (count_congr ?_) (count_two (i := (1 : Fin 5)) (j := 2) (by decide))
  intro i
  simp [Visits,prep,left,right]
  omega

theorem sample (t : Nat) : Corner t c prep left right 0 5 4 S 3 4 := by
  have common : Common 0 5 4 S := by
    refine ⟨by decide,by decide,by decide,by decide,rfl,?_⟩
    intro i
    simp [S]; omega
  have stage : Stage c prep left right 0 5 4 S := by
    refine ⟨common,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [LegalPath,Legal,prep,left,c,place]; decide
    · simp [LegalPath,Legal,right,c,place]; decide
    · simp [Avoids,word,prep,left,c,place,edge]
    · simp [Avoids,word,prep,c,place,edge]
    · simp [Avoids,word,right,c,place,edge]
    · simp [Avoids,word,right,c,place,edge]
    · intro i; simp [Visits,prep,left,right]; omega
  refine ⟨stage,⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩,by decide,?_,by rw [size]; decide,by rw [size]; omega⟩
  · simp [Visits,prep,left]
  · intro i lt m
    simp [c,S] at m
    simp [Visits,prep,left,right]
    split at m <;> simp_all <;> omega
  · simp [Visits,right]
  · intro i lt m
    change c i ∈ ([2,3] : List (Fin 6)) at m
    have i4 : i ≠ 4 := by omega
    by_cases zero : i = 0 <;> simp [c,zero,i4] at m
  · intro i x y; simp [Visits,prep,left,right] at x y; omega

theorem paid (t : Nat) : GoalAt t c prep left right := by
  have ord : ∀ i j, i < j → F i < F j := by
    intro i j h; simp [F,Fin.lt_def]; omega
  have h := sample t
  apply h.pay size index ord
  have p := h.packet index ord
  apply p.direct _ t
  have eq : c ∘ F = fun _ => c 3 := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  rw [eq]
  obtain ⟨us,u,cost⟩ := full_three h.nd h.size p.peg p.target p.diff 2
  exact ⟨_,p.target,p.diff,us,[],u,⟨trivial,rfl,fun _ _ => by simp [Avoids,word]⟩,
    by rw [List.length_nil,Nat.add_zero,cost]; exact Nat.le_refl _⟩

#print axioms paid
end CornerTest
