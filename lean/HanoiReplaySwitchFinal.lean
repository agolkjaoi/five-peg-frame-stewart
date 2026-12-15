import HanoiReplaySwitchNine

/-! A final gathering with any packet of up to six untouched shares.
Count each move of touched disks, including their moves before entry.
The ordinary bottom departure is a separate move when v is later. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n t r j g e x : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}

noncomputable def touchedWork (c : Board n 6) (xs : List (Move n 6)) (P : Fin 6)
    (r : Nat) (b : Fin n) (pre mid : List (Move n 6)) :=
  work (Touched c xs P r (pre++mid)) (pre++mid) + work (Ordinary c xs P b) mid

def FinalFits (t g e x : Nat) :=
  ∃ j, j ≤ 6 ∧ j+e ≤ g ∧ 2^(t+1)*g + limit j ≤ 2*2^(t+1)*j + (g-j) + x

theorem Located.final_fits (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t)
    (fit : FinalFits t (count (Shares c xs P r)) (count (Touched c xs P r (pre++mid)))
      (touchedWork c xs P r b pre mid)) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨j,small,room,pay⟩ := fit
  let S := Shares c xs P r
  let T := Touched c xs P r (pre++mid)
  have sub (i) (ti : T i) : S i := ti.1
  have sz := remove_size sub
  have enough : j+count T ≤ count S := room
  obtain ⟨J,inside,size⟩ := choose_size (S := fun i => S i ∧ ¬T i) (d := j) (by omega)
  have keep (i) (ji : J i) : S i := (inside i ji).1
  have free (i) (ji : J i) : ¬AtPeg c (pre++mid) i P :=
    fun hit => (inside i ji).2 ⟨keep i ji,hit⟩
  apply loc.final_gather pos o.ne keep free (k := limit j)
  · have len : (ranks J).length = j := size
    have a := small_gather (down P Q ∘ run c (pre++mid) ∘ (ranks J).get)
      (down P Q B) (Nat.le_trans (Nat.le_of_eq len) small)
    rwa [show limit (ranks J).length = limit j by rw [len]] at a
  let D := fun i => S i ∧ ¬J i
  have credit := work_many (k := 1) (xs := left) (S := D) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have rest := remove_size keep
  have paid := work_mono (A := T) (C := D) (fun i ti =>
    ⟨sub i ti,fun h => (inside i h).2 ti⟩) (pre++mid)
  rw [size,work_append _ left]
  have eq : count S - j = count D := by unfold D; omega
  change 2^(t+1)*count S + limit j ≤ 2*2^(t+1)*j + (work D left +
    work D (pre++mid)) + work (Ordinary c xs P b) mid
  change 2^(t+1)*count S + limit j ≤ 2*2^(t+1)*j + (count S-j) +
    (work T (pre++mid) + work (Ordinary c xs P b) mid) at pay
  omega

theorem Located.started_mid (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b)) (nonempty : mid ≠ []) :
    1 ≤ work (Ordinary c xs P b) mid := by
  rcases loc.start with ⟨_,empty⟩ | ⟨d,D,vs,hd,_,split,_⟩
  · rw [count_zero empty] at ord; omega
  cases mid with
  | nil => contradiction
  | cons a mid =>
    have eq := (List.cons.inj split).1
    subst a
    simp [work,List.countP_cons,hd]

theorem Located.touch_lower (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (positive : 0 < count (Touched c xs P r (pre++mid))) :
    count (Touched c xs P r (pre++mid)) < touchedWork c xs P r b pre mid := by
  unfold touchedWork
  by_cases e : mid = []
  · subst mid
    rw [List.append_nil] at positive ⊢
    have := loc.entries
    omega
  have one := loc.started_mid ord e
  have pay := work_many (S := Touched c xs P r (pre++mid)) (xs := pre++mid) (k := 1)
    (fun i hi => work_seen (Classical.byContradiction (fun idle =>
      hi.1.2 (hi.2.start_of_idle idle))))
  omega

theorem Located.touch_upper (loc : Located c xs P Q f b pre mid post r B) :
    touchedWork c xs P r b pre mid ≤
      work (Shares c xs P r) pre + work (fun i => i.val < r) mid := by
  have le := work_mono (A := Touched c xs P r (pre++mid)) (C := Shares c xs P r)
    (fun _ h => h.1) (pre++mid)
  have all (i) (hit : Visits mid i) : Visits xs i := by
    rw [loc.cut.split,visits_append,visits_append]
    exact .inl (.inr hit)
  rw [work_append (Shares c xs P r)] at le
  rw [loc.group_work all,touchedWork]
  omega

theorem eight_fits (small : x ≤ 5) (gap : 0 < e → e < x) :
    FinalFits 1 8 e x := by
  by_cases few : e ≤ 2
  · exact ⟨6,by decide,by omega,by simp [limit]; omega⟩
  by_cases three : e = 3
  · exact ⟨5,by decide,by omega,by simp [limit]; omega⟩
  exact ⟨4,by decide,by omega,by simp [limit]; omega⟩

theorem Located.eight_clear {u : Nat} (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 1 c left xs)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 1 <
      2^(1+1)*count (Low xs r) + towerChargeAt 1 1)
    (h : Scan P Q r c pre u) (eight : count (Shares c xs P r) = 8) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  have ord := (loc.range o short (Nat.le_refl _) tight).level_five.1
  have cap := loc.scan_bound o short h
  rw [eight] at cap
  apply loc.final_fits o (Nat.le_refl _)
  rw [eight]
  have lower := loc.touch_lower (by omega)
  have upper := loc.touch_upper
  exact eight_fits (by omega) lower


end Hanoi.Replay.Switch
