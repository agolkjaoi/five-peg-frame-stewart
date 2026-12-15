import HanoiReplaySwitchHorizon

/-! Compare two copying horizons using the same observed projection.
At the later horizon only the untouched group can be copied. Just
before the last new visitor enters there is one more eligible rank. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a g j v : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs y z : List (Move n 6)}
    {S : Fin n → Prop}

def Free (c : Board n 6) (xs : List (Move n 6)) (P : Fin 6) (r : Nat)
    (y : List (Move n 6)) (i : Fin n) :=
  Shares c xs P r i ∧ ¬Touched c xs P r y i

def Core (c : Board n 6) (xs : List (Move n 6)) (P : Fin 6) (r : Nat)
    (b : Fin n) (y : List (Move n 6)) (i : Fin n) :=
  Ordinary c xs P b i ∨ Touched c xs P r y i

def PacketFits (t g a k v : Nat) :=
  ∃ j, j ≤ 6 ∧ j+a ≤ g ∧ 2^(t+1)*g + (k+2)*limit j ≤
    2*2^(t+1)*j + (g-j) + v

theorem Located.paid_free (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (split : pre = front++us) (h : Scan P Q r (run c front) (us++mid) k)
    (sm : j ≤ 6)
    (room : j + count (Touched c xs P r front) ≤ count (Shares c xs P r))
    (pay : 2^(t+1)*(count (Ordinary c xs P b)+count (Shares c xs P r)) +
        towerChargeAt 1 t + work (Free c xs P r front) front +
        (k+2)*limit j ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t +
        2*2^(t+1)*j + (count (Shares c xs P r)-j)) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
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
  have uses : work J front ≤ work (Free c xs P r front) front := work_mono inc front
  have le := count_subset sub
  rw [Budget,loc.group_size,show 0+1=1 by rfl,show 0+2=2 by rfl,size]
  rw [size] at le
  have id := congrArg (fun v => 2*2^(t+1)*v)
    (Nat.sub_add_cancel (show j ≤ count (Ordinary c xs P b) + count (Shares c xs P r) by omega))
  simp only [Nat.mul_add,Nat.mul_assoc 2] at id pay ⊢
  omega

theorem Located.core_size (_loc : Located c xs P Q f b pre mid post r B)
    (y : List (Move n 6)) :
    count (Core c xs P r b y) = count (Ordinary c xs P b) + count (Touched c xs P r y) :=
  count_union_disjoint (fun _ => Iff.rfl) (fun _ oi ti => ti.1.2 oi.2.2)

theorem Located.core_low (loc : Located c xs P Q f b pre mid post r B)
    (y : List (Move n 6)) (i) (hi : Core c xs P r b y i) : Low xs r i :=
  hi.elim (fun oi => ⟨loc.ordinary i oi,oi.2.1⟩) (fun ti => ti.1.1)

theorem Located.core_work (loc : Located c xs P Q f b pre mid post r B)
    (y : List (Move n 6)) :
    work (fun i => i.val < r) (pre++mid) =
      work (Core c xs P r b y) (pre++mid) + work (Free c xs P r y) (pre++mid) := by
  apply work_partition
  · intro i hit
    constructor
    · intro lt
      have act : Visits xs i := by rw [loc.cut.split,visits_append]; exact .inl hit
      by_cases onP : c i = P
      · exact .inl (.inl ⟨Nat.lt_of_lt_of_le lt loc.bound,act,onP⟩)
      by_cases h : Touched c xs P r y i
      · exact .inl (.inr h)
      exact .inr ⟨⟨⟨lt,act⟩,onP⟩,h⟩
    exact fun h => h.elim (fun u => (loc.core_low y i u).1) (fun u => u.1.1.1)
  exact fun _ h e => h.elim (fun oi => e.1.2 oi.2.2) e.2

theorem Horizon.paid (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (fund : 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t)
    (fit : PacketFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) 0 v) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨j,sm,room,cost⟩ := fit
  apply loc.paid_free o hor.split (.stop hor.miss) sm room
  rw [Nat.mul_add,loc.core_work y]
  have stop : work (Free c xs P r y) y ≤ work (Free c xs P r y) (pre++mid) := by
    rw [hor.split,List.append_assoc,work_append]
    omega
  omega

theorem Horizon.insufficient (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B)
    (full : PacketFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) 0
      (2^(t+1)*count (Touched c xs P r y))) :
    work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Core c xs P r b y) + towerChargeAt 1 t := by
  rw [loc.core_size y,Nat.mul_add]
  exact Nat.lt_of_not_ge fun enough => fail (hor.paid loc o (by omega) full)

/-- Credit of the core after the last first entry. The extra term on
the left can be spent on earlier copies of the selected visitors. -/
theorem Horizon.core_gain (_hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (tight : work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Core c xs P r b y) + towerChargeAt 1 t)
    (eq : pre = front++us)
    (same : Touched c xs P r front = Touched c xs P r y)
    (any : 0 < count (Touched c xs P r y))
    (h : Scan P Q r (run c front) (us++mid) (k+1)) :
    2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t +
      ((2^t+1)*count (Touched c xs P r y)+k) +
      (work (Touched c xs P r y) front - count (Touched c xs P r y)) ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t := by
  let O := Ordinary c xs P b
  let T := Touched c xs P r y
  let A := Core c xs P r b y
  have low (i) (ai : A i) := loc.core_low y i ai
  have hit (i) (ti : T i) : AtPeg c front i P := by
    have e : Touched c xs P r front i := by rw [same]; exact ti
    exact e.2
  have onP (i) (ai : A i) : AtPeg c front i P :=
    ai.elim (fun oi => ⟨[],front,rfl,oi.2.2⟩) (hit i)
  have move (i) (ti : T i) : Visits front i :=
    Classical.byContradiction fun no => ti.1.2 ((hit _ ti).start_of_idle no)
  have some : ∃ i, A i ∧ Visits front i := by
    apply Classical.byContradiction
    intro no
    have := count_zero (A := T) (fun i ti => no ⟨i,.inr ti,move i ti⟩)
    exact Nat.ne_of_gt any this
  have leg := loc.cut.parts.1
  have off := loc.cut.avoids.1
  have cheap := loc.projected_rate low tight
  rw [eq,List.append_assoc] at leg off cheap
  rw [word_append] at off
  have book := reserve_start (O := O) (T := T) (S := A)
    ((legalPath_append ..).mp leg).1 off.parts.1 (fun _ => Iff.rfl)
    (fun _ oi => oi.2.2) (fun _ ti => ti.1.2) hit
  change 0 < count T at any
  have line := loc.iterate ord miss eq h low (fun _ ai => ai) cheap.suffix book (by omega)
    (by omega) low (fun _ oi => .inl oi) onP some t
  have cost : work A (pre++mid) = work O front + work T front + work A (us++mid) := by
    rw [eq,List.append_assoc,work_append]
    exact congrArg (· + work A (us++mid))
      (work_partition front (fun _ _ => Iff.rfl) (fun _ oi ti => ti.1.2 oi.2.2))
  have entry := work_many (k := 1) (S := T) (xs := front) (fun i ti => work_seen (move i ti))
  change work A (pre++mid) + _ < 2^(t+1)*count A + _ at tight
  have sz : count A = count O + count T := loc.core_size y
  have dbl : 2^(t+1)*count T = 2*(2^t*count T) := by
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  rw [sz,Nat.mul_add,dbl] at line tight
  change 2^(t+1)*count O + _ + ((2^t+1)*count T+k) +
      (work T front - count T) ≤ work A (pre++mid) + _
  rw [Nat.add_mul]
  omega

theorem Horizon.both_gains (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (eq : pre = front++us)
    (h : Scan P Q r (run c front) (us++mid) (k+1))
    (gain : 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v +
      (work (Touched c xs P r y) front - count (Touched c xs P r y)) ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t) :
    2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t +
      (v + (k+1)*(count (Shares c xs P r) - count (Touched c xs P r y))) +
      (work (Shares c xs P r) front - count (Touched c xs P r y)) ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t := by
  let U := Free c xs P r y
  have rate := hor.untouched_rate loc
  rw [eq,List.append_assoc] at rate
  have bill := h.cost (S := U) (fun _ u => u.1.1.1) rate.suffix
  have part : work (Shares c xs P r) front = work (Touched c xs P r y) front + work U front := by
    apply work_partition
    · intro i _
      by_cases ti : Touched c xs P r y i
      · exact ⟨fun _ => .inl ti,fun _ => ti.1⟩
      simp [U,Free,ti]
    exact fun _ ti ui => ui.2 ti
  have tail : work (Free c xs P r y) (pre++mid) = work U front + work U (us++mid) := by
    rw [eq,List.append_assoc,work_append]
  rw [loc.core_work y,tail,part]
  omega

def coreCredit (t a k : Nat) := (2^t+1)*a+k

def jointCredit (t g a k : Nat) := coreCredit t a k + (k+1)*(g-a)

/-- k is the number of completions before the last one. The two
packets are chosen independently. The budget at the earlier cut
also includes all g-a free disks moving at every completion. -/
structure TwinCase (t g a k : Nat) : Prop where
  positive : 0 < a
  size : a ≤ g
  short : coreCredit t a k < 2^(t+1)*a
  empty : jointCredit t g a k < 2^(t+1)*g
  right : 2*(jointCredit t g a k + 2^(t+1)*g + 3) + (k+1) ≤ 4*2^(t+1)*(t+4)
  late : ¬PacketFits t g a 0 (coreCredit t a k)
  early : ¬PacketFits t g (a-1) (k+1) (jointCredit t g a k)

theorem Horizon.failure (hor : Horizon c P Q r pre mid y z)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs)
    (pos : 1 ≤ t) (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B)
    (full : PacketFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) 0
      (2^(t+1)*count (Touched c xs P r y))) :
    ∃ k, TwinCase t (count (Shares c xs P r)) (count (Touched c xs P r y)) k := by
  have any : 0 < count (Touched c xs P r y) := by
    apply Nat.pos_of_ne_zero
    intro no
    apply fail
    apply loc.before_fits o pos hor.split (.stop hor.miss)
    obtain ⟨j,sm,room,pay⟩ := full
    rw [no,Nat.mul_zero] at pay
    exact ⟨j,sm,room,by omega⟩
  obtain ⟨w,m,x,part,lo,prior,same,complete⟩ := hor.entry any
  have start : pre = (w++[m])++(x++z) := by simp [hor.split,part]
  obtain ⟨k,h⟩ := scan (by decide : 5 ≤ 6)
    (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r (run c (w++[m])) ((x++z)++mid)
  cases k with
  | zero =>
    have zero {d : Board n 6} {ys : List (Move n 6)} (s : Scan P Q r d ys 0) :
        ¬Complete P Q (high r d ys) := by cases s; assumption
    exact False.elim (zero h complete)
  | succ k =>
    have earlier : Scan P Q r (run c w) ((m::(x++z))++mid) (k+1) := by
      rw [run_append] at h
      exact Scan.add_low lo h
    have cost := hor.insufficient loc o fail full
    have gain := hor.core_gain loc ord miss cost start same any h
    have both := hor.both_gains loc start h gain
    let a := count (Touched c xs P r y)
    let g := count (Shares c xs P r)
    let O := count (Ordinary c xs P b)
    have advance := touch_extra w [m] xs P c r
    change 2^(t+1)*O + towerChargeAt 1 t + coreCredit t a k + _ ≤ _ at gain
    change 2^(t+1)*O + towerChargeAt 1 t + jointCredit t g a k +
      (work (Shares c xs P r) (w++[m]) - a) ≤ _ at both
    rw [same] at advance
    change _ + a ≤ _ at advance
    have held : 2^(t+1)*O + towerChargeAt 1 t + coreCredit t a k ≤
        work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t := by omega
    refine ⟨k,any,count_subset (fun _ h => h.1),?_,?_,?_,?_,?_⟩
    · rw [loc.core_size y,Nat.mul_add] at cost
      change _ < 2^(t+1)*O + 2^(t+1)*a + _ at cost
      change coreCredit t a k < 2^(t+1)*a
      omega
    · rw [loc.group_size,Nat.mul_add] at tight
      change _ < 2^(t+1)*O + 2^(t+1)*g + _ at tight
      change jointCredit t g a k < 2^(t+1)*g
      omega
    · have side := loc.right_with_discard o short
      have use := loc.discard_after o start h
      change _ + 2^(t+1)*g + towerChargeAt 2 t + _ + 2 <
        2^(t+1)*O + towerChargeAt 1 t + 2*2^(t+1)*(t+4) at side
      change 2*(jointCredit t g a k + 2^(t+1)*g + 3) + (k+1) ≤ _
      rw [Nat.mul_assoc 2 _ (t+4)] at side
      rw [Nat.mul_assoc 4 _ (t+4)]
      omega
    · exact fun fit => fail (hor.paid loc o held fit)
    · rintro ⟨j,sm,room,pay⟩
      apply fail
      apply loc.paid_scan o (show pre = w++m::(x++z) by simp [start]) earlier sm (by omega)
      change 2^(t+1)*g + _ ≤ _ + jointCredit t g a k at pay
      rw [Nat.mul_add]
      change 2^(t+1)*O + 2^(t+1)*g + _ + _ + _ ≤ _ + _ + (g-j)
      omega

end Hanoi.Replay.Switch
