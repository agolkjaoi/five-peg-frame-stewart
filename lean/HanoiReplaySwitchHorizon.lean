import HanoiReplaySwitchIterate

/-! Choose the first board whose remaining requests miss a common peg.
The disks still eligible for copying there lie outside P at the start
of every complete interval, including the one straddling that board. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs y z : List (Move n 6)}
    {S : Fin n → Prop}

structure Horizon (c : Board n 6) (P Q : Fin 6) (r : Nat)
    (pre mid y z : List (Move n 6)) : Prop where
  split : pre = y++z
  miss : ¬Complete P Q (high r (run c y) (z++mid))
  earlier : ∀ a d, pre = a++d → a.length < y.length →
    Complete P Q (high r (run c a) (d++mid))

theorem horizon (miss : ¬Complete P Q (high r (run c pre) mid)) :
    ∃ y z, Horizon c P Q r pre mid y z := by
  obtain ⟨_,⟨a,b,eq,rfl,stop⟩,least⟩ := least_witness
    (A := fun u => ∃ a b, pre = a++b ∧ a.length = u ∧
      ¬Complete P Q (high r (run c a) (b++mid)))
    ⟨_,pre,[],by simp,rfl,miss⟩
  refine ⟨a,b,eq,stop,?_⟩
  intro x v cut lt
  exact Classical.byContradiction (fun no => Nat.not_le_of_gt lt (least _ ⟨x,v,cut,rfl,no⟩))

theorem touch_incl (c : Board n 6) (xs : List (Move n 6)) (P : Fin 6)
    (r : Nat) (front us : List (Move n 6)) :
    count (Touched c xs P r front) ≤ count (Touched c xs P r (front++us)) :=
  count_subset (fun _ ti => ⟨ti.1,ti.2.front us⟩)

/-- A single low move cannot introduce more than one visitor. -/
theorem touch_step (c : Board n 6) (xs : List (Move n 6)) (P : Fin 6)
    (r : Nat) (front : List (Move n 6)) (m : Move n 6) :
    count (Touched c xs P r (front++[m])) ≤ count (Touched c xs P r front) + 1 := by
  let T := Touched c xs P r (front++[m])
  let A := Touched c xs P r front
  have size : count (fun i => T i ∧ ¬A i) + count A = count T :=
    remove_size (fun _ h => ⟨h.1,h.2.front _⟩)
  have le := count_subset (J := fun i => T i ∧ ¬A i) (S := fun i => i = m.1) (by
    intro i hi
    have new := hi.1.2.split.resolve_left (fun h => hi.2 ⟨hi.1.1,h⟩)
    apply Classical.byContradiction
    intro ne
    have idle : ¬Visits [m] i := by
      rintro ⟨u,hu,e⟩
      exact ne ((List.mem_singleton.mp hu ▸ e : m.1 = i).symm)
    exact hi.2 ⟨hi.1.1,(new.start_of_idle idle) ▸ AtPeg.final _ _ _⟩)
  rw [count_one] at le
  change count T ≤ count A + 1
  omega

/-- The entry of the last visitor counted at the horizon occurs
strictly before the horizon and still leaves a complete suffix. -/
theorem earlier_entry (earlier : ∀ a d, y = a++d → d ≠ [] →
    Complete P Q (high r (run c a) ((d++z)++mid)))
    (any : 0 < count (Touched c xs P r y)) :
    ∃ a m b, y = a++m::b ∧ m.1.val < r ∧
      count (Touched c xs P r a) + 1 = count (Touched c xs P r y) ∧
      Touched c xs P r (a++[m]) = Touched c xs P r y ∧
      Complete P Q (high r (run c (a++[m])) ((b++z)++mid)) := by
  obtain ⟨a,m,b,cut,low,few,many⟩ := cut_entry (a := count (Touched c xs P r y) - 1)
    (pre := y) (xs := xs) (c := c) (P := P) (r := r) (by omega)
  have split : y = (a++[m])++b := by simp [cut]
  have step := touch_step c xs P r a m
  have le := touch_incl c xs P r (a++[m]) b
  rw [← split] at le
  refine ⟨a,m,b,cut,low,by omega,?_,?_⟩
  · let A := Touched c xs P r (a++[m])
    let T := Touched c xs P r y
    have inc (i) (hi : A i) : T i := ⟨hi.1,by rw [split]; exact hi.2.front b⟩
    have size : count (fun i => T i ∧ ¬A i) + count A = count T := remove_size inc
    change count A ≤ count T at le
    change count T - 1 < count A at many
    funext i
    apply propext
    refine ⟨inc i,fun ti => ?_⟩
    apply Classical.byContradiction
    intro no
    have one := count_subset (J := fun j => j=i) (S := fun j => T j ∧ ¬A j)
      (fun _ e => e.symm ▸ And.intro ti no)
    rw [count_one] at one
    omega
  have full := earlier a (m::b) cut (by simp)
  simpa only [List.cons_append,high,if_pos low,run_append,run] using full

theorem Horizon.entry (hor : Horizon c P Q r pre mid y z)
    (any : 0 < count (Touched c xs P r y)) :
    ∃ a m b, y = a++m::b ∧ m.1.val < r ∧
      count (Touched c xs P r a) + 1 = count (Touched c xs P r y) ∧
      Touched c xs P r (a++[m]) = Touched c xs P r y ∧
      Complete P Q (high r (run c (a++[m])) ((b++z)++mid)) := by
  apply earlier_entry _ any
  intro a d cut nonempty
  exact hor.earlier a (d++z) (by simp [hor.split,cut]) (by cases d <;> simp_all)

theorem Horizon.before (hor : Horizon c P Q r pre mid y z)
    (eq : pre++mid = front++us++vs)
    (full : Complete P Q (high r (run c front) us)) :
    ∃ d, y = front++d := by
  rw [hor.split,List.append_assoc y,List.append_assoc front] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨a,ha,hb⟩|⟨a,ha,hb⟩
  · exfalso
    apply hor.miss
    rw [hb,high_append,high_append]
    rw [ha,run_append] at full
    intro X xp xq
    obtain ⟨m,mem,hit⟩ := full X xp xq
    refine ⟨m,?_,hit⟩
    simp only [requests,List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ mem)
  exact ⟨a,ha⟩

theorem Located.interval_outside (loc : Located c xs P Q f b pre mid post r B)
    (eq : pre++mid = front++us++vs)
    (full : Complete P Q (high r (run c front) us))
    (low : ∀ i, S i → Low xs r i) (away : ∀ i, S i → run c front i ≠ P) :
    count S ≤ work S us := by
  have leg := loc.cut.parts.1
  rw [eq,legalPath_append] at leg
  have path := ((legalPath_append ..).mp leg.1).2
  have cost := work_many (k := 1) (S := S) (xs := us) (by
    intro i si
    have lo := low i si
    have outQ : run c front i ≠ Q := fun atQ => loc.cut.off.stays (loc.cut.off.start lo.2)
      ⟨front,us++vs++post,by simp [loc.cut.split,eq],atQ⟩
    obtain ⟨m,mem,hit⟩ := full _ (away i si) outQ
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    apply work_seen
    apply Classical.byContradiction
    intro idle
    have stop := locked i (Nat.le_of_lt lo.1) _ _ path idle
    exact hit.elim (fun a => (stop e he).1 a.symm) (fun a => (stop e he).2 a.symm))
  simpa using cost

theorem Horizon.untouched_rate (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B) :
    IntervalCost P Q r (fun i => Shares c xs P r i ∧ ¬Touched c xs P r y i)
      c (pre++mid) (count (Shares c xs P r) - count (Touched c xs P r y)) := by
  intro a u v eq full
  obtain ⟨d,hd⟩ := hor.before eq full
  let U := fun i => Shares c xs P r i ∧ ¬Touched c xs P r y i
  have rate := loc.interval_outside (S := U) eq full (fun _ h => h.1.1)
    (fun _ h e => h.2 ⟨h.1,a,d,hd,e⟩)
  have size : count U + count (Touched c xs P r y) = count (Shares c xs P r) :=
    remove_size (fun _ h => h.1)
  change _ ≤ work U u
  omega

/-- If a selected projection falls short of the empty-packet line,
it has an outsider at every observation. This is the ordinary peak
argument applied before restoring the omitted ranks. -/
theorem Located.projected_rate (loc : Located c xs P Q f b pre mid post r B)
    (low : ∀ i, S i → Low xs r i)
    (tight : work S (pre++mid) + towerChargeAt 2 t < 2^(t+1)*count S + towerChargeAt 1 t) :
    IntervalCost P Q r S c (pre++mid) 1 := by
  intro x u v eq full
  obtain ⟨i,si,away⟩ : ∃ i, S i ∧ run c x i ≠ P := by
    apply Classical.byContradiction
    intro no
    have gather (i) (hi : S i) : run c x i = P :=
      Classical.byContradiction fun e => no ⟨i,hi,e⟩
    have leg := loc.cut.legal
    have off := loc.cut.off
    have cut : pre++mid++post.take 1 = x++(u++v++post.take 1) := by simp [eq]
    rw [loc.cut.split,← List.take_append_drop 1 post,← List.append_assoc,cut] at leg off
    rw [word_append] at off
    have started (j) (hj : S j) (atP : c j = P) : Visits (x++(u++v++post.take 1)) j := by
      rw [← cut]
      have lo := low _ hj
      exact loc.departed _ ⟨Nat.lt_of_lt_of_le lo.1 loc.bound,lo.2,atP⟩
    have price := slope_before t (count S) (work S (pre++mid)) (by
      intro pos
      have lb := Switch.gathered_distance (i := 2) ((legalPath_append ..).mp leg).1 off.parts.1
        gather started pos
      rw [← cut,work_append] at lb
      have last := Nat.le_trans (work_le (A := S) (post.take 1)) (List.length_take_le 1 post)
      omega)
    omega
  have one := loc.interval_outside (S := fun j => j=i) eq full
    (fun _ e => e.symm ▸ low i si) (fun _ e => e.symm ▸ away)
  rw [count_one] at one
  exact Nat.le_trans one (work_mono (A := fun j => j=i) (C := S) (fun _ e => e.symm ▸ si) _)

end Hanoi.Replay.Switch
