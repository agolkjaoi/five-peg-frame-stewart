import HanoiReplaySwitchGate

/-! Stop copying at any observation before launch. Even if a copied
disk later enters P, both its entry and its exit remain available. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook Gates

variable {n r t j k : Nat} {c : Board n 6} {P Q B A : Fin 6} {f b : Fin n}
    {xs pre mid post left front us : List (Move n 6)} {J : Fin n → Prop} {w : Word 6}

theorem Located.copies_before (loc : Located c xs P Q f b pre mid post r B)
    (split : pre = front++us) (sub : ∀ i, J i → Shares c xs P r i)
    (free : ∀ i, J i → ¬AtPeg c front i P) :
    2*count (Touched c xs P r pre) + work J front ≤ work (Shares c xs P r) pre := by
  let S := Shares c xs P r
  let D := Touched c xs P r front
  let T := Touched c xs P r pre
  let E := fun i => T i ∧ ¬D i
  let U := fun i => D i ∨ J i
  have early (i) (di : D i) : T i := ⟨di.1,by rw [split]; exact di.2.front _⟩
  have sz : count E + count D = count T := remove_size early
  have cost := work_many (S := D) (xs := pre) (k := 2)
    (fun i di => entry_exit di.1.2 (loc.share_exit di.1) (early i di).2)
  have late := work_many (S := E) (xs := us) (k := 2) (by
    intro i ei
    have fresh : ¬AtPeg c front i P := fun hit => ei.2 ⟨ei.1.1,hit⟩
    have x := ei.1.2
    have y := loc.share_exit ei.1.1
    rw [split] at x
    rw [split,run_append] at y
    have out : run c front i ≠ P := fun h => fresh (h ▸ AtPeg.final c front i)
    exact entry_exit out y (x.split.resolve_left fresh))
  have first : work D front + work J front ≤ work S front := by
    rw [← show work U front = _ from work_partition front (fun _ _ => Iff.rfl)
      (fun i d h => free i h d.2)]
    exact work_mono (fun i h => h.elim (fun d => d.1) (sub i)) _
  have suffix : work D us + work E us ≤ work S us := by
    let V := fun i => D i ∨ E i
    have eq : work V us = work D us + work E us :=
      work_partition _ (fun _ _ => Iff.rfl) (fun _ d e => e.2 d)
    rw [← eq]
    exact work_mono (fun _ h => h.elim (fun d => d.1) (fun e => e.1.1)) _
  rw [split,work_append] at cost
  change 2*count T + work J front ≤ work S pre
  rw [split,work_append]
  omega

theorem Route.tiny (h : Route P Q B A w k) (ne : P ≠ Q) (init : CommonPeg P Q A)
    (small : n ≤ 6) : Service (n := n) (fun _ => A) P Q B w (k*limit n) := by
  induction h with
  | done =>
    exact ⟨[],_,.done _,by simp [word,Avoids],by simp [word,Avoids],rfl,by simp⟩
  | see clear _ ih =>
    obtain ⟨xs,U,rd,xp,xq,fin,len⟩ := ih init
    exact ⟨xs,_,.see (fun _ => clear) rd,xp,xq,fin,len⟩
  | @change A T w k atT _ ih =>
    obtain ⟨xs,leg,xp,xq,last,len⟩ := common_path (c := fun _ : Fin n => A) ne
      (fun _ => init) atT (small_gather _ _ small)
    rw [Nat.succ_mul,Nat.add_comm]
    exact (ih atT).prepend leg xp xq last len

theorem Scan.tiny (h : Scan P Q r (run c front) us k) (ne : P ≠ Q) (dst : CommonPeg P Q B)
    (small : count J ≤ 6) (init : ∀ i, J i → CommonPeg P Q (run c front i)) :
    Service (run c front ∘ (ranks J).get) P Q B (high r (run c front) us)
      ((k+2)*limit (count J)) := by
  obtain ⟨D,d,route⟩ := h.route dst
  have ini (i) := init _ ((members J _).mpr ⟨i,rfl⟩)
  obtain ⟨ys,leg,xp,xq,last,len⟩ := common_path (c := run c front ∘ (ranks J).get) ne ini d
    (small_gather _ _ small)
  rw [Nat.succ_mul,Nat.add_comm]
  exact (route.tiny ne d small).prepend leg xp xq last len

def BeforeFits (t g q m a k : Nat) :=
  ∃ j, j ≤ 6 ∧ j+a ≤ g ∧
    2^(t+1)*g + (k+2)*limit j ≤ 2*2^(t+1)*j + (g-j) + (2*q+m)

theorem Located.before_fits (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (pos : 1 ≤ t)
    (split : pre = front++us) (h : Scan P Q r (run c front) (us++mid) k)
    (fit : BeforeFits t (count (Shares c xs P r)) (count (Touched c xs P r pre))
      (work (fun i => i.val < r) mid) (count (Touched c xs P r front)) k) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨j,sm,room,pay⟩ := fit
  let S := Shares c xs P r
  let D := Touched c xs P r front
  let T := fun i => S i ∧ ¬D i
  have sz : count T + count D = count S := remove_size (fun _ h => h.1)
  change j + count D ≤ count S at room
  obtain ⟨J,inc,size⟩ := choose_size (S := T) (d := j) (by omega)
  have sub (i) (hi : J i) := (inc i hi).1
  have free (i) (hi : J i) : ¬AtPeg c front i P := fun h => (inc i hi).2 ⟨sub i hi,h⟩
  have init (i) (hi : J i) : CommonPeg P Q (run c front i) :=
    ⟨fun h => free i hi (h ▸ AtPeg.final _ _ _),
      fun eq => loc.cut.off.stays (loc.cut.off.start (sub i hi).1.2)
      ⟨front,us++mid++post,by rw [loc.cut.split,split]; simp,eq⟩⟩
  have svc := h.tiny o.ne ⟨loc.cut.away,loc.cut.other⟩ (by omega : count J ≤ 6) init
  apply Service.can_clear (start := front) (rest := us++mid) (by rw [split,List.append_assoc])
    sub free svc
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have amount : count E + count J = count (Shares c xs P r) := remove_size sub
  have credit := work_many (k := 1) (xs := left) (S := E) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have erased := work_mono (A := E) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  apply loc.packet_budget pos sub
  have cost := loc.copies_before split sub free
  rw [size]
  omega

theorem crossing {a : Nat} (low : count (Touched c xs P r front) ≤ a)
    (high : a < count (Touched c xs P r (front++us))) :
    ∃ y h z, front++us = y++h::z ∧ h.1.val < r ∧
      count (Touched c xs P r y) ≤ a ∧ a < count (Touched c xs P r (y++[h])) := by
  induction us generalizing front with
  | nil => rw [List.append_nil] at high; omega
  | cons h us ih =>
    by_cases yes : a < count (Touched c xs P r (front++[h]))
    · refine ⟨front,h,us,rfl,?_,low,yes⟩
      apply Classical.byContradiction
      intro big
      have le := count_subset (J := Touched c xs P r (front++[h]))
        (S := Touched c xs P r front) (by
          intro i hi
          refine ⟨hi.1,?_⟩
          rcases hi.2.split with old|new
          · exact old
          have idle : ¬Visits [h] i := by
            rintro ⟨b,hb,eq⟩
            have same := List.mem_singleton.mp hb
            exact big ((same ▸ eq : h.1 = i).symm ▸ hi.1.1.1)
          have endAt := new.start_of_idle idle
          exact endAt ▸ AtPeg.final c front i)
      omega
    rw [← List.singleton_append,← List.append_assoc] at high ⊢
    exact ih (by omega) high

theorem cut_entry {a : Nat} (many : a < count (Touched c xs P r pre)) :
    ∃ y h z, pre = y++h::z ∧ h.1.val < r ∧
      count (Touched c xs P r y) ≤ a ∧ a < count (Touched c xs P r (y++[h])) := by
  have zero : count (Touched c xs P r []) = 0 :=
    count_zero (fun i h => h.1.2 (h.2.start_of_idle (by simp [Visits])))
  exact crossing (front := []) (us := pre) (by omega) many

theorem Located.six_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (rg : Range 1 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (six : count (Shares c xs P r) = 6)
    (early : 4 ≤ count (Touched c xs P r pre)) :
    CanClear 0 1 c xs left (pre++mid) r P Q B := by
  obtain ⟨y,h,z,split,small,few,many⟩ := cut_entry (a := 3) early
  have miss := loc.fourth_missed rg six (front := y++[h]) (us := z)
    (by rw [split,List.append_assoc]; rfl) many
  have fail : ¬Complete P Q (high r (run c y) ((h::z)++mid)) := by
    simpa only [List.cons_append,high,if_pos small,run_append,run] using miss
  apply loc.before_fits o (Nat.le_refl _) split (.stop fail)
  rw [six]
  exact ⟨3,by decide,by omega,by simp [limit]; omega⟩

end Hanoi.Replay.Switch
