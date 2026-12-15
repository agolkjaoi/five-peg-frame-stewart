import HanoiReplaySwitchTwin

/-! Level six. With at most nine shares the estimated costs at the
two horizons leave one case with seven visitors and one with a large
untouched group. The former allows an earlier three-disk packet. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Propagation

variable {n r t k a g j v : Nat} {c : Board n 6} {P Q B A : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs y z : List (Move n 6)}
    {S : Fin n → Prop}

theorem packet_saturation (size : a ≤ g) (few : g-a ≤ 8) :
    PacketFits 2 g a 0 (2^(2+1)*a) := by
  by_cases six : 6 ≤ g-a
  · exact ⟨6,by decide,by omega,by simp [limit]; omega⟩
  by_cases five : g-a = 5
  · exact ⟨5,by decide,by omega,by simp [limit]; omega⟩
  by_cases four : g-a = 4
  · exact ⟨4,by decide,by omega,by simp [limit]; omega⟩
  by_cases three : g-a = 3
  · exact ⟨3,by decide,by omega,by simp [limit]; omega⟩
  by_cases two : g-a = 2
  · exact ⟨2,by decide,by omega,by simp [limit]; omega⟩
  by_cases one : g-a = 1
  · exact ⟨1,by decide,by omega,by simp [limit]; omega⟩
  exact ⟨0,by decide,by omega,by simp [limit]; omega⟩

theorem TwinCase.six (test : TwinCase 2 g a k) (size : g ≤ 9) :
    (g = 7 ∧ a = 7) ∨ (g = 9 ∧ a ≤ 1) := by
  obtain ⟨pos,le,short,empty,right,late,early⟩ := test
  simp only [jointCredit,coreCredit,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at *
  by_cases many : 6 ≤ g-a
  · by_cases ok : a+6 ≤ g ∧ 8*g+34 ≤ 96+(g-6)+(5*a+k)
    · exact False.elim (late ⟨6,by decide,by omega,by simp only [limit]; omega⟩)
    omega
  by_cases five : g-a = 5
  · exact False.elim (late ⟨5,by decide,by omega,by simp [limit]; omega⟩)
  by_cases four : g-a = 4
  · exact False.elim (late ⟨4,by decide,by omega,by simp [limit]; omega⟩)
  by_cases three : g-a = 3
  · rw [three] at right
    exact False.elim (late ⟨3,by decide,by omega,by simp [limit]; omega⟩)
  by_cases two : g-a = 2
  · rw [two] at right
    exact False.elim (late ⟨2,by decide,by omega,by simp [limit]; omega⟩)
  by_cases one : g-a = 1
  · rw [one] at right early
    by_cases ok : 8*g+2 ≤ 16+(g-1)+(5*a+k)
    · exact False.elim (late ⟨1,by decide,by omega,by simp only [limit]; omega⟩)
    exact False.elim (early ⟨2,by decide,by omega,by simp [limit]; omega⟩)
  have zero : g-a = 0 := by omega
  rw [zero] at right early
  by_cases small : g ≤ 6
  · exact False.elim (early ⟨1,by decide,by omega,by simp [limit]; omega⟩)
  omega

/-- Suppose all seven visitors have entered with a complete suffix
remaining. The last gate leaves room for at most two shared upper
moves, hence at most four completions even from the initial board. -/
theorem Horizon.seven (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 2 c left xs)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (seven : count (Shares c xs P r) = 7)
    (touched : count (Touched c xs P r y) = 7) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  apply Classical.byContradiction
  intro fail
  have low := hor.insufficient loc o fail (packet_saturation (by omega) (by omega))
  obtain ⟨w,m,x,part,lo,prior,same,full⟩ := hor.entry (xs := xs) (by omega)
  have start : pre = (w++[m])++(x++z) := by simp [hor.split,part]
  obtain ⟨k,h⟩ := scan (by decide : 5 ≤ 6)
    (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r (run c (w++[m])) ((x++z)++mid)
  cases k with
  | zero =>
    have bad {d : Board n 6} {ys : List (Move n 6)} (s : Scan P Q r d ys 0) :
        ¬Complete P Q (high r d ys) := by cases s; assumption
    exact bad h full
  | succ k =>
    have gain := hor.core_gain loc ord miss low start same (by omega) h
    have funds := hor.both_gains loc start h gain
    have bound := loc.right_with_discard o short
    obtain ⟨u,scanAll⟩ := scan (by decide : 5 ≤ 6)
      (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r c (pre++mid)
    have whole : Scan P Q r (run c []) (pre++mid) u := scanAll
    have cap := loc.discard_after o (front := []) (us := pre) rfl whole
    have eq : count (Touched c xs P r []) = 0 :=
      count_zero (fun i h => h.1.2 (h.2.start_of_idle (by simp [Visits])))
    apply fail
    apply loc.paid_scan (j := 3) o (front := []) (us := pre) rfl whole (by decide) (by omega)
    simp only [seven,touched,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul,Nat.mul_add,
      limit,show work (Shares c xs P r) [] = 0 by rfl] at funds bound ⊢
    omega

theorem transfer_eight (leg : LegalPath c pre) (off : Avoids Q (word c pre))
    (ne : P ≠ Q) (atA : CommonPeg P Q A)
    (start : ∀ i, S i → c i = P) (finish : ∀ i, S i → run c pre i = A) :
    8*count S ≤ work S pre + 49 := by
  obtain ⟨ys,path⟩ := focusRanks S leg
  have mem j : S ((ranks S).get j) := (members S _).mpr ⟨j,rfl⟩
  have src : c ∘ (ranks S).get = fun _ => P := funext (fun j => start _ (mem j))
  have dst : run (c ∘ (ranks S).get) ys = fun _ => A :=
    path.last.trans (funext (fun j => finish _ (mem j)))
  obtain ⟨zs,l,last,letters,_⟩ := shrink _ _ path.legal (off.sub path.letters)
    (fun j => by rw [src]; exact ne)
  rw [dst,src] at last
  rw [src] at l
  have len := congrArg List.length letters
  rw [List.length_map,length_word,length_word,path.len] at len
  have d := tower_lower 2 (count S) (omitPeg Q P) (omitPeg Q A)
    (fun h => atA.1 (omit_inj atA.2 ne h.symm)) zs l last
  have pay := transfer_slope 2 0 (count S) five
  simp only [General.seed,show IntervalBound.tri 4 = 10 by rfl] at pay
  omega

theorem Located.one_park_eight (loc : Located c xs P Q f b pre mid post r B)
    (ne : P ≠ Q) (nz : mid ≠ []) (park : Park P Q (high r (run c pre) mid) A)
    (few : ¬TwoPegs P Q (high r (run c pre) mid)) :
    8*count (Ordinary c xs P b) ≤ work (Ordinary c xs P b) pre +
      6*work (Ordinary c xs P b) mid + 54 := by
  let O := Ordinary c xs P b
  let D := fun i => O i ∧ Visits mid i
  let I := fun i => O i ∧ ¬D i
  have sub (i) (h : D i) : O i := h.1
  have sz : count I + count D = count O := remove_size sub
  have part : work O pre = work I pre + work D pre := by
    apply work_partition
    · intro i _
      by_cases di : D i
      · exact ⟨fun _ => .inr di,fun _ => sub i di⟩
      simp [I,di]
    exact fun _ h k => h.2 k
  have off := loc.cut.avoids.1
  rw [word_append] at off
  have line := transfer_eight (S := I) ((legalPath_append ..).mp loc.cut.parts.1).1
    off.parts.1 ne park.1 (fun _ h => h.1.2.2) (by
      intro i hi
      have p := loc.park_idle nz hi.1 (fun h => hi.2 ⟨hi.1,h⟩)
      exact Classical.byContradiction (fun diff => few ⟨_,_,p,park,diff⟩))
  have after := work_many (S := D) (xs := mid) (k := 1) (fun _ h => work_seen h.2)
  have le := work_mono sub mid
  have hit (i) (hi : D i) : Visits (pre++(mid++post).take 1) i := by
    apply Classical.byContradiction
    intro absent
    have away := loc.at_start.2 ⟨i,hi.1⟩ i ⟨loc.ordinary i hi.1,hi.1.2.1⟩
    exact away ((run_stationary _ _ _ (fun a h eq => absent ⟨a,h,eq⟩)).trans hi.1.2.2)
  have before := slope_before 0 (count D) (work D pre) (by
    intro pos
    have leg := loc.cut.legal
    have away := loc.cut.off
    have eq : xs = (pre++(mid++post).take 1)++(mid++post).drop 1 := by
      rw [loc.cut.split,List.append_assoc,List.append_assoc,List.take_append_drop]
    rw [eq,legalPath_append] at leg
    rw [eq,word_append] at away
    have price := tower_projection (i := 2) (S := D) leg.1 away.parts.1
      (P := P) (fun _ h => h.1.2.2) hit pos
    have first := Nat.le_trans (work_le (A := D) ((mid++post).take 1))
      (List.length_take_le 1 _)
    rw [work_append] at price
    omega)
  simp only [towerChargeAt,General.seed,show IntervalBound.tri 3 = 6 by rfl,
    show IntervalBound.tri 4 = 10 by rfl] at before
  change 8*count O ≤ work O pre + 6*work O mid + 54
  omega


theorem level_six_constant :
    towerChargeAt 2 2 = towerChargeAt 1 2 + 105 := by
  simp [towerChargeAt,General.K,threeDeficit,IntervalBound.tri]

theorem Located.two_parks_six (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (nz : mid ≠ [])
    (few : 5*work (Ordinary c xs P b) mid + 43 <
      8*count (Shares c xs P r) + work (Shares c xs P r) pre + work (Shares c xs P r) mid) :
    TwoPegs P Q (high r (run c pre) mid) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,ha,free⟩ := missed miss
  have one := loc.one_park_eight o.ne nz ⟨ha,free⟩ no
  have le := rg.joint
  rw [level_six_constant,loc.group_work (ys := pre++mid) (fun _ h => by
    rw [loc.cut.split,visits_append]; exact .inl h),work_append,work_append] at le
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at le
  omega

theorem Horizon.nine (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (nine : count (Shares c xs P r) = 9)
    (few : count (Touched c xs P r y) ≤ 3) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  have ord := rg.level_six.1
  obtain ⟨early,_,cost,late,bottom,_⟩ := loc.visits_bound (by omega)
  by_cases small : count (Touched c xs P r (pre++mid)) ≤ 4
  · apply loc.final_fits o (by decide)
    rw [nine]
    by_cases tiny : count (Touched c xs P r (pre++mid)) ≤ 3
    · exact ⟨6,by decide,by omega,by simp [limit]; omega⟩
    exact ⟨5,by decide,by omega,by simp [limit]; omega⟩
  by_cases paid : 7 ≤ 2*count (Touched c xs P r pre) + work (fun i => i.val < r) mid
  · apply loc.before_fits o (by decide) hor.split (.stop hor.miss)
    rw [nine]
    exact ⟨6,by decide,by omega,by simp [limit]; omega⟩
  have q : count (Touched c xs P r pre) = 0 := by omega
  have w : work (Ordinary c xs P b) mid = 1 := by omega
  have pair := loc.two_parks_six o rg miss (by
    rintro rfl
    simp [work] at w) (by omega)
  apply loc.pair_fits o (by decide) pair
  rw [nine,q]
  exact ⟨3,3,24,by decide,by decide,by decide,by decide,by decide,by omega⟩

/-- The level-six schedule for all low groups with at most nine
shares, independent of the total number of disks in the arm. -/
theorem Located.six_small (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 2 c left xs)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 2 <
      2^(2+1)*count (Low xs r) + towerChargeAt 1 2)
    (small : count (Shares c xs P r) ≤ 9) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  have ord := rg.level_six.1
  have miss := loc.few_after o short (by decide) tight
  obtain ⟨y,z,hor⟩ := horizon miss
  by_cases nine : count (Shares c xs P r) = 9 ∧ count (Touched c xs P r y) ≤ 3
  · exact hor.nine loc o rg miss nine.1 nine.2
  apply Classical.byContradiction
  intro fail
  have sub := count_subset (J := Touched c xs P r y) (S := Shares c xs P r) (fun _ h => h.1)
  obtain ⟨k,h⟩ := hor.failure loc o short (by decide) (by omega) miss tight fail
    (packet_saturation sub (by omega))
  rcases h.six small with ⟨eq,all⟩|other
  · exact fail (hor.seven loc o short (by omega) miss eq all)
  omega

end Hanoi.Replay.Switch
