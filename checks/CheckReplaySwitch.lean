import HanoiReplaySwitchPrice
import HanoiReplaySwitchIntervals

open Hanoi Hanoi.Essential Hanoi.Replay Hanoi.Replay.Switch

#print axioms locate
#print axioms weave
#print axioms Cut.copy
#print axioms Cut.shift
#print axioms Cut.pay
#print axioms read_actual
#print axioms Cut.six_interval
#print axioms overlap_cost
#print axioms six_erased_credit
#print axioms short_six_iff
#print axioms level_five_constants
#print axioms price
#print axioms six_fs_of_switch
#check six_fs_of_switch
#print ShortStage
#print Schedules

namespace SwitchTest

/- P = 0, Q = 5, B = 4. Ranks 0 and 1 are the low group. Rank 2
moves only on the left. Rank 3 moves both before and after the switch.
The low disk 0 goes to 2 in the copied part. On the actual right arm
it then goes to 3. In the preparation it can go straight to 4. -/
def c : Board 4 6 := fun i => if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 5 else 3
def left : List (Move 4 6) := [(2,4),(0,3)]
def first : List (Move 4 6) := [(0,2)]
def middle : List (Move 4 6) := [(3,1),(0,3),(3,2)]
def post : List (Move 4 6) := [(0,4),(1,3),(3,1)]
def arm := first ++ middle ++ post
def J (i : Fin 4) : Prop := i = 0

theorem cut : Cut c arm 0 5 3 (first ++ middle) post 4 := by
  refine ⟨rfl,?_,?_,by decide,?_,?_,by decide,by decide,?_⟩
  · simp [arm,first,middle,post,LegalPath,Legal,c,place]
    decide
  · simp [arm,first,middle,post,Avoids,word,edge,c,place]
  · simp [first,middle,Avoids,high,edge,c,place]
    decide
  · simp [first,middle,post,Avoids,high,run,edge,c,place]
  · intro i
    simp [Low,Visits,arm,first,middle,post]
    omega

theorem plan : Clearance J 0 5 4 (run c first) (high 3 (run c first) middle) 1 := by
  have ranksJ : ranks J = [0] := by
    simp [ranks,J,List.finRange_succ]
  unfold Clearance
  rw [ranksJ]
  let u : Board 1 6 := fun _ => 2
  have dst : run c first ∘ ([0] : List (Fin 4)).get = u := by
    funext i
    have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst i; rfl
  rw [dst]
  change ∃ (zs : List (Move 1 6)) (U : Gates.Request 6),
    Gates.Reads u zs (requests (high 3 (run c first) middle)) U ∧
    Avoids 0 (word u zs) ∧ Avoids 5 (word u zs) ∧ (∀ i, run u zs i = 4) ∧ zs.length = 1
  have pairs : high 3 (run c first) middle = [(1,3),(1,2)] := by decide
  rw [pairs]
  refine ⟨[(0,4)],[Gates.ends 2 4,Gates.ends 1 3,Gates.ends 1 2],?_,?_,?_,?_,rfl⟩
  · simp only [requests,List.map]
    apply Gates.Reads.move
    · simp [Legal,u]
    apply Gates.Reads.see
    · intro i
      have e : i = 0 := by omega
      simp [e,Gates.ends,place,requests,edge,c]
    apply Gates.Reads.see
    · intro i
      have e : i = 0 := by omega
      simp [e,Gates.ends,place,requests,edge,c]
    exact Gates.Reads.done _
  · simp [Avoids,word,edge,u]
  · simp [Avoids,word,edge,u]
  · intro i
    have e : i = 0 := by omega
    simp [e,run,place]

theorem transfer :
    ∃ U, U.length = 4 ∧ Staged 3 0 5 4 U (word c left) (high 3 (run c (first++middle)) post) := by
  have below (i : Fin 4) (lt : i.val < 3) (no : ¬Visits arm i) : c i = 5 := by
    simp [arm,first,middle,post,Visits] at no
    have : i = 2 := by omega
    simp [c,this]
  have inside (i) (ji : J i) : Low arm 3 i := by
    rw [show i = 0 from ji]; simp [Low,arm,first,middle,post,Visits]
  have free (i) (ji : J i) : ¬AtPeg c first i 0 := by
    rw [show i = 0 from ji]
    exact (show Avoids 0 (word c first) by simp [word,first,edge,c,Avoids]).stays (by simp [c])
  obtain ⟨ys,cp⟩ := cut.copy below inside free plan
  have leg : LegalPath c left := by
    simp [left,c,LegalPath,Legal,place]
    decide
  have off : Avoids 0 (word c left) := by simp [left,c,Avoids,word,edge,place]
  have cover (i) : Visits left i ∨ Visits arm i := by
    simp [arm,first,middle,post,left,Visits]; omega
  have shared (i) (ji : J i) : Visits left i := by rw [show i = 0 from ji]; simp [left,Visits]
  obtain ⟨U,len,stage⟩ := cut.shift (by decide) leg off cover below shared cp
  have keep : Keep arm 3 J = fun i => i ≠ 1 := by
    funext i
    apply propext
    simp [Keep,Low,arm,J,first,middle,post,Visits]
    omega
  rw [keep,show count (fun i : Fin 4 => i ≠ 1) = 3 by
    have h := count_compl (fun i : Fin 4 => i = 1)
    rw [count_one] at h
    change 1 + count (fun i : Fin 4 => i ≠ 1) = 4 at h
    omega] at stage
  have eq : letters (fun i : Fin 4 => i ≠ 1) c left = word c left := by
    simp [letters,left,word]
  rw [eq] at stage
  exact ⟨U,by simpa [work,first,middle,high,List.countP_cons,J] using len,stage⟩

#print axioms transfer
end SwitchTest
