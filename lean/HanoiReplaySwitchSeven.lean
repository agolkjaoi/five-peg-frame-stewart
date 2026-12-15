import HanoiReplaySwitchWalkSeven

/-! A last incomplete interval with many available shares. Select
a smaller group and a larger group which misses a temporary peg.
Only the final parking peg needs to escape the requests. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Gates

variable {n u k r t g a : Nat} {c : Board n 6} {P Q B D A : Fin 6} {f b : Fin n}
    {xs pre mid post left y z : List (Move n 6)} {w : Word 6}

def splitCost (u k : Nat) := 2*limit u + (2^k-1)

theorem Service.one_pass (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (park : Park P Q w D) (tmp : CommonPeg P Q A) (da : D ≠ A)
    (init : ∀ i, CommonPeg P Q (c i))
    (sz : n = u+k) (clear : ∀ i, u ≤ i.val → c i ≠ A)
    (small : u ≤ 6) : Service c P Q B w (2*splitCost u k) := by
  subst n
  have no : down P Q D ≠ down P Q A := fun h => da (down_inj ne park.1 tmp h)
  have plan := Packets.gather_clear (u := u) (k := k) (a := limit u)
    (down P Q ∘ c) _ _ no (fun i hi h => clear i hi (down_inj ne (init i) tmp h))
    (fun d => small_gather d _ small) (small_gather _ _ small)
  obtain ⟨ys,leg,op,oq,last,len⟩ := common_path ne init park.1 plan
  have tail : Service (n := u+k) (fun _ => D) P Q B w (splitCost u k) :=
    Service.finish ne dst (fun _ => park)
      (split_transfer (p := 3) (u := u) (k := k) (by decide)
        (fun _ _ => small_gather _ _ small) (three_transfer k) _ _)
  rw [Nat.two_mul]
  exact tail.prepend leg op oq last len

private theorem temporary (ne : P ≠ Q) (avail : CommonPeg P Q D) :
    TwoPegs P Q [(D,P)] := by
  obtain ⟨S,h⟩ := common_pegs ne avail.1 avail.2
  have size := h.size
  match S with
  | [] | [_] => simp at size
  | A::C::t =>
    have park (x) (mem : x ∈ A::C::t) : Park P Q [(D,P)] x := by
      obtain ⟨p,q,d⟩ := (h.mem x).mp mem
      exact ⟨⟨p,q⟩,by simp [requests,ends,d,p]⟩
    exact ⟨A,C,park A (by simp),park C (by simp),fun eq =>
      (List.nodup_cons.mp h.nd).1 (by simp [eq])⟩

theorem split_subset {S : Fin n → Prop} (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (park : Park P Q w D) (init : ∀ i, S i → CommonPeg P Q (c i))
    (room : u ≤ count S) (many : u+2*k ≤ count S+1) (small : u ≤ 6) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ count J = u+k ∧
      Service (c ∘ (ranks J).get) P Q B w (2*splitCost u k) := by
  let top := (ranks S).take u
  have topLen : top.length = u := by rw [List.length_take]; exact Nat.min_eq_left room
  have lo : 2*k ≤ ((ranks S).drop u).length + 1 := by
    rw [List.length_drop]
    unfold count at *
    omega
  obtain ⟨A,C,a,z,ne',ys,sub,len,clear⟩ := pair_choice c (temporary ne park.1) _ lo
  have part : (top++ys).Sublist (ranks S) := by
    simpa only [List.take_append_drop] using sub.append_left ((ranks S).take u)
  let J := fun i => i ∈ top++ys
  have inc (i) (ji : J i) : S i := mem_ranks.mp (part.subset ji)
  have eq : ranks J = top++ys := rank_sublist part
  have size : (ranks J).length = u+k := by rw [eq,List.length_append,topLen,len]
  refine ⟨J,inc,size,?_⟩
  have ini (i) := init _ (inc _ ((members J _).mpr ⟨i,rfl⟩))
  have da : D ≠ A := fun e => a.2 (ends D P) (by simp [requests]) (.inl e.symm)
  apply Service.one_pass ne dst park a.1 da ini size _ small
  intro i hi
  apply clear
  rw [List.get_eq_getElem]
  have tail (j : Nat) (hj : j < (ranks J).length) (lt : u ≤ j) : (ranks J)[j] ∈ ys := by
    revert hj
    rw [eq]
    intro hj
    rw [List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  exact tail _ i.isLt hi


theorem Horizon.split_clear (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t) (sm : u ≤ 6)
    (room : u ≤ count (Free c xs P r y))
    (many : u+2*k ≤ count (Free c xs P r y)+1)
    (fit : 2^(t+1)*count (Shares c xs P r)+2*splitCost u k ≤
      2*2^(t+1)*(u+k)+(count (Shares c xs P r)-(u+k))) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  have split := hor.split
  obtain ⟨D,common,no⟩ := missed hor.miss
  have park : Park P Q (high r (run c y) (z++mid)) D := ⟨common,no⟩
  have init (i) (hi : Free c xs P r y i) : CommonPeg P Q (run c y i) :=
    ⟨fun h => hi.2 ⟨hi.1,h ▸ AtPeg.final _ _ _⟩,
      fun eq => loc.cut.off.stays (loc.cut.off.start hi.1.1.2)
      ⟨y,z++mid++post,by rw [loc.cut.split,split]; simp,eq⟩⟩
  obtain ⟨J,inc,size,svc⟩ := split_subset o.ne ⟨loc.cut.away,loc.cut.other⟩ park init room many sm
  have sub (i) (hi : J i) := (inc i hi).1
  have free (i) (hi : J i) : ¬AtPeg c y i P := fun h => (inc i hi).2 ⟨sub i hi,h⟩
  have part : pre++mid = y++(z++mid) := by rw [split,List.append_assoc]
  apply Service.can_clear part sub free svc
  apply loc.copy_budget pos part sub
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have amount : count E + count J = count (Shares c xs P r) := remove_size sub
  have credit := work_many (k := 1) (xs := left) (S := E) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have erased := work_mono (A := E) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  rw [size] at amount ⊢
  omega

theorem Walk.many_free (walk : Walk 3 g a 0) (big : 11 ≤ g) (cap : g ≤ 13)
    (room : a ≤ g) : a ≤ 2 ∧ a+10 ≤ g := by
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨k,v,pay,_⟩ := walk
    have minv : 9*(a+1) ≤ v := by
      by_cases full : v < 16*(a+1)
      · have bound := pay.below full
        change rise 3 k (a+1+(16*(a+1)-v)) ≤ 8*(a+1) at bound
        have := rise_linear 3 k (a+1+(16*(a+1)-v))
        omega
      omega
    have h := pay.right
    simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul,additional,if_true] at h
    have le := Nat.le_mul_of_pos_left (g-(a+1)) (Nat.succ_pos k)
    change g-(a+1) ≤ (k+1)*(g-(a+1)) at le
    by_cases eleven : g = 11
    · subst g
      suffices a = 0 by omega
      apply Classical.byContradiction
      intro bad
      exact pay.latest ⟨6,by decide,by omega,by simp [limit]; omega⟩
    omega

theorem level_seven_schedules : BoundedSchedules 3 := by
  intro n c left xs P Q f b pre mid post r B u o obs short loc tight tests rg
  by_cases small : count (Shares c xs P r) ≤ 10
  · exact loc.seven_small o short rg tight small
  apply Classical.byContradiction
  intro fail
  have lower := rg.lower
  simp [Propagation.start] at lower
  have miss := loc.few_after o short (by decide) tight
  obtain ⟨y,z,hor⟩ := horizon miss
  have walk := (hor.landing xs).walk loc o short (by decide) (by omega) miss tight fail
  have cap := rg.shares
  have enough := walk.many_free (by omega) (by omega) (count_subset (fun _ h => h.1))
  have size : count (Free c xs P r y)+count (Touched c xs P r y) =
      count (Shares c xs P r) := remove_size (fun _ h => h.1)
  apply fail
  by_cases eleven : count (Shares c xs P r) = 11
  · exact hor.split_clear (u := 4) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [eleven]; decide)
  by_cases twelve : count (Shares c xs P r) = 12
  · exact hor.split_clear (u := 5) (k := 3) loc o (by decide) (by decide)
      (by omega) (by omega) (by rw [twelve]; decide)
  have last : count (Shares c xs P r) = 13 := by omega
  exact hor.split_clear (u := 6) (k := 3) loc o (by decide) (by decide)
    (by omega) (by omega) (by rw [last]; decide)

/-- The unrestricted six-peg replay inequality with weight sixteen. -/
theorem level_seven_price : Price 3 3 :=
  six_price (short_all 3) (schedules_of_remaining (by decide)
    (remaining_of_bounded (by decide) level_seven_schedules))

end Hanoi.Replay.Switch
