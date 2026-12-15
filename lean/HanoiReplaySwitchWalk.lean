import HanoiReplaySwitchRate

/-! Move the copying horizon one first entry to the left. At a
later stage the next visitor has both entered and exited, which
pays at least two units outside the selected projection. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a l v g K j : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs y z : List (Move n 6)} {S : Fin n → Prop}

structure Landing (c : Board n 6) (xs : List (Move n 6)) (P Q : Fin 6) (r : Nat)
    (pre mid y z : List (Move n 6)) (K : Nat) : Prop where
  split : pre = y++z
  scan : Scan P Q r (run c y) (z++mid) K
  base : K = 0 → Horizon c P Q r pre mid y z
  more : 0 < K → count (Touched c xs P r y) < count (Touched c xs P r pre)

theorem Horizon.landing (hor : Horizon c P Q r pre mid y z) (xs : List (Move n 6)) :
    Landing c xs P Q r pre mid y z 0 :=
  ⟨hor.split,.stop hor.miss,fun _ => hor,by omega⟩

theorem Landing.entry (h : Landing c xs P Q r pre mid y z K)
    (any : 0 < count (Touched c xs P r y)) :
    ∃ a m b, y = a++m::b ∧ m.1.val < r ∧
      count (Touched c xs P r a) + 1 = count (Touched c xs P r y) ∧
      Touched c xs P r (a++[m]) = Touched c xs P r y ∧
      Complete P Q (high r (run c (a++[m])) ((b++z)++mid)) := by
  by_cases zero : K=0
  · exact (h.base zero).entry any
  apply earlier_entry _ any
  intro x u cut _
  have full := h.scan.full_of_pos (by omega)
  rw [cut,run_append] at full
  rw [List.append_assoc,high_append]
  intro A ap aq
  obtain ⟨m,mem,hit⟩ := full A ap aq
  exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_right _ mem,hit⟩

theorem Landing.paid (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B) (o : Oriented c left xs P Q f)
    (fund : 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t)
    (fit : PacketFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) K v) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨j,sm,room,cost⟩ := fit
  apply loc.paid_free o landing.split landing.scan sm room
  rw [Nat.mul_add,loc.core_work y]
  have stop : work (Free c xs P r y) y ≤ work (Free c xs P r y) (pre++mid) := by
    rw [landing.split,List.append_assoc,work_append]
    omega
  omega

/-- Copy the whole untouched group. Its cardinality is unrestricted.
One arbitrary gather uses at most two four-peg transfers. -/
def WideFits (t g a k v : Nat) : Prop :=
  2^(t+1)*g + (k+3)*frameFour (g-a) ≤ 2*2^(t+1)*(g-a) + a + v

theorem Landing.wide (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B) (o : Oriented c left xs P Q f)
    (fund : 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t)
    (fit : WideFits t (count (Shares c xs P r)) (count (Touched c xs P r y)) K v) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  let J := Free c xs P r y
  have sz : count J + count (Touched c xs P r y) = count (Shares c xs P r) :=
    remove_size (fun _ h => h.1)
  have size : count (Shares c xs P r)-count (Touched c xs P r y) = count J := by omega
  have sub (i) (hi : J i) := hi.1
  have free (i) (hi : J i) : ¬AtPeg c y i P := fun h => hi.2 ⟨hi.1,h⟩
  obtain ⟨A,ok,route⟩ := landing.scan.route (show CommonPeg P Q B from
    ⟨loc.cut.away,loc.cut.other⟩)
  have part : pre++mid = y++(z++mid) := by rw [landing.split,List.append_assoc]
  apply loc.route o.ne part sub free ok route
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have amount : count E + count J = count (Shares c xs P r) := remove_size sub
  have credit := work_many (k := 1) (xs := left) (S := E) (fun i hi =>
    work_seen (o.shared (Nat.le_trans loc.bound loc.upper) i hi.1.1 hi.1.2))
  have erased := work_mono (A := E) (C := fun i => ¬Keep xs r J i)
    (fun _ h keep => h.2 (keep.resolve_left (fun no => no h.1.1))) left
  have uses : work J y ≤ work (Free c xs P r y) (pre++mid) := by
    rw [part,work_append]; exact Nat.le_add_right _ _
  have le : count J ≤ count (Ordinary c xs P b) + count (Shares c xs P r) := by omega
  have id := congrArg (fun x => 2*2^(t+1)*x) (Nat.sub_add_cancel le)
  rw [Budget,loc.group_size,loc.core_work y,show 0+1=1 by rfl,show 0+2=2 by rfl]
  rw [WideFits,size,show K+3 = 2+(K+1) by omega] at fit
  simp only [Nat.mul_add,Nat.mul_assoc 2] at id fit ⊢
  omega

def additional (g a K k : Nat) := if K=0 then (k+1)*(g-a) else 2

theorem Landing.outside (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B) (eq : pre = front++us)
    (same : Touched c xs P r front = Touched c xs P r y)
    (h : Scan P Q r (run c front) (us++mid) (k+1)) :
    additional (count (Shares c xs P r)) (count (Touched c xs P r y)) K k ≤
      work (Free c xs P r y) (us++mid) := by
  unfold additional
  split
  · rename_i zero
    have rate := (landing.base zero).untouched_rate loc
    rw [eq,List.append_assoc] at rate
    exact h.cost (S := Free c xs P r y) (fun _ u => u.1.1.1) rate.suffix
  have more := landing.more (by omega)
  obtain ⟨i,ti,notYet⟩ : ∃ i, Touched c xs P r pre i ∧ ¬Touched c xs P r y i := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt more (count_subset (fun i u =>
      Classical.byContradiction fun h => no ⟨i,u,h⟩))
  have free : Free c xs P r y i := ⟨ti.1,notYet⟩
  have fresh : ¬AtPeg c front i P := fun hit => notYet (by rw [← same]; exact ⟨ti.1,hit⟩)
  have out : run c front i ≠ P := fun e => fresh (e ▸ AtPeg.final _ _ _)
  have past := ti.2
  have done := loc.share_exit ti.1
  rw [eq] at past
  rw [eq,run_append] at done
  have two := entry_exit out done (past.split.resolve_left fresh)
  have le := work_mono (A := fun j => j=i) (C := Free c xs P r y)
    (fun _ e => e.symm ▸ free) us
  rw [work_append]
  omega

/-- The exact core budget excludes earlier visitor movements except
for one entry each. The rising lower bound applies at every step
where this budget falls short of the full price of the visitors. -/
structure Payment (t g a K k v : Nat) : Prop where
  below : v < 2^(t+1)*a → rise t k (a+(2^(t+1)*a-v)) ≤ 2^t*a
  lines : 2^(t+1)*a ≤ v + loans t a k
  deadline : Deadline t a k v
  latest : ¬PacketFits t g a K v
  wide : ¬WideFits t g a K v
  earlier : ¬PacketFits t g (a-1) (k+1) (v+additional g a K k)
  right : 2*(v+additional g a K k+2^(t+1)*g+3)+(k+1) ≤ 4*2^(t+1)*(t+4)
  empty : v+additional g a K k < 2^(t+1)*g

theorem Located.core_budget (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us)
    (same : Touched c xs P r front = Touched c xs P r y)
    (any : 0 < count (Touched c xs P r y))
    (h : Scan P Q r (run c front) (us++mid) (k+1)) (t : Nat) :
    ∃ v, 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v +
        (work (Touched c xs P r y) front - count (Touched c xs P r y)) ≤
        work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t ∧
      (v < 2^(t+1)*count (Touched c xs P r y) →
        rise t k (count (Touched c xs P r y)+(2^(t+1)*count (Touched c xs P r y)-v)) ≤
          2^t*count (Touched c xs P r y)) ∧
      2^(t+1)*count (Touched c xs P r y) ≤ v + loans t (count (Touched c xs P r y)) k ∧
      Deadline t (count (Touched c xs P r y)) k v := by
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
  rw [eq,List.append_assoc] at leg off
  rw [word_append] at off
  have book := reserve_start (O := O) (T := T) (S := A)
    ((legalPath_append ..).mp leg).1 off.parts.1 (fun _ => Iff.rfl)
    (fun _ oi => oi.2.2) (fun _ ti => ti.1.2) hit
  change 0 < count T at any
  let p := work O front + count T
  let total := p + work A (us++mid) + towerChargeAt 2 t
  let base := 2^(t+1)*count O + towerChargeAt 1 t
  have space : base ≤ total := by
    have line := loc.prefix_line t
    rw [eq,work_append] at line
    have le := work_mono (A := O) (C := A) (fun _ h => .inl h) us
    unfold total p base O
    rw [work_append A]
    unfold O at le
    omega
  refine ⟨total-base,?_,?_⟩
  · have cost : work A (pre++mid) = work O front + work T front + work A (us++mid) := by
      rw [eq,List.append_assoc,work_append]
      exact congrArg (· + work A (us++mid))
        (work_partition front (fun _ _ => Iff.rfl) (fun _ oi ti => ti.1.2 oi.2.2))
    have entry := work_many (k := 1) (S := T) (xs := front) (fun i ti => work_seen (move i ti))
    change base + (total-base) + (work T front - count T) ≤ work A (pre++mid) + _
    rw [Nat.add_sub_of_le space]
    unfold total p
    omega
  by_cases deficit : total-base < 2^(t+1)*count T
  case neg =>
    refine ⟨fun h => False.elim (deficit h),?_,?_⟩
    · change 2^(t+1)*count T ≤ _; omega
    intro D R _ _
    change 2^(t+1)*count T ≤ _; omega
  change total-base < 2^(t+1)*count T at deficit
  have under : p + work A (us++mid) + towerChargeAt 2 t +
      (2^(t+1)*count T-(total-base)) ≤ 2^(t+1)*count A + towerChargeAt 1 t := by
    have sz : count A = count O + count T := loc.core_size y
    rw [sz,Nat.mul_add]
    change total + (2^(t+1)*count T-(total-base)) ≤
        2^(t+1)*count O + 2^(t+1)*count T + towerChargeAt 1 t
    unfold base at *
    omega
  have bound := loc.loan_bound ord miss eq h book (by omega) low
    (fun _ oi => .inl oi) onP some (by omega) under
  refine ⟨fun _ => loc.rise_bound (D := 2^(t+1)*count T-(total-base)) ord miss eq h book (by omega) (Nat.le_add_left _ _)
    low (fun _ oi => .inl oi) onP some (by omega) under,?_⟩
  refine ⟨?_,loc.deadline ord miss eq h book (by omega) low
    (fun _ oi => .inl oi) onP some deficit under⟩
  change 2^(t+1)*count T ≤ total-base + loans t (count T) k
  omega

theorem Landing.advance_funds (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B)
    (eq : pre = front++us)
    (same : Touched c xs P r front = Touched c xs P r y)
    (h : Scan P Q r (run c front) (us++mid) (k+1))
    (gain : 2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t + v +
      (work (Touched c xs P r y) front - count (Touched c xs P r y)) ≤
      work (Core c xs P r b y) (pre++mid) + towerChargeAt 2 t) :
    2^(t+1)*count (Ordinary c xs P b) + towerChargeAt 1 t +
      (v + additional (count (Shares c xs P r)) (count (Touched c xs P r y)) K k) +
      (work (Shares c xs P r) front - count (Touched c xs P r y)) ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t := by
  let U := Free c xs P r y
  have bill : additional (count (Shares c xs P r)) (count (Touched c xs P r y)) K k ≤
      work U (us++mid) := landing.outside loc eq same h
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

theorem Landing.step (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B)
    (any : 0 < count (Touched c xs P r y)) :
    ∃ w d k v, Landing c xs P Q r pre mid w d (k+1) ∧
      count (Touched c xs P r w) + 1 = count (Touched c xs P r y) ∧
      Payment t (count (Shares c xs P r)) (count (Touched c xs P r y)) K k v := by
  obtain ⟨w,m,x,part,lo,prior,same,complete⟩ := landing.entry any
  have start : pre = (w++[m])++(x++z) := by simp [landing.split,part]
  obtain ⟨k,h⟩ := Switch.scan (by decide : 5 ≤ 6)
    (show CommonPeg P Q B from ⟨loc.cut.away,loc.cut.other⟩) r (run c (w++[m])) ((x++z)++mid)
  cases k with
  | zero =>
    have zero {d : Board n 6} {ys : List (Move n 6)} (s : Scan P Q r d ys 0) :
        ¬Complete P Q (high r d ys) := by cases s; assumption
    exact False.elim (zero h complete)
  | succ k =>
    obtain ⟨v,gain,deficit,lines,deadline⟩ := loc.core_budget ord miss start same any h t
    have both := landing.advance_funds loc start same h gain
    have earlier : Scan P Q r (run c w) ((m::(x++z))++mid) (k+1) := by
      rw [run_append] at h
      exact Scan.add_low lo h
    have split : pre = w++m::(x++z) := by simp [start]
    have more := touch_incl c xs P r y z
    rw [← landing.split] at more
    refine ⟨w,_,k,v,⟨split,earlier,by omega,by omega⟩,prior,deficit,lines,deadline,?_,?_,?_,?_,?_⟩
    · exact fun fit => fail (landing.paid loc o (by omega) fit)
    · exact fun fit => fail (landing.wide loc o (by omega) fit)
    · rintro ⟨j,sm,room,pay⟩
      apply fail
      apply loc.paid_scan o split earlier sm (by omega)
      have advance := touch_extra w [m] xs P c r
      rw [same] at advance
      rw [Nat.mul_add]
      omega
    · have side := loc.right_with_discard o short
      have use := loc.discard_after o start h
      rw [Nat.mul_assoc 2 _ (t+4)] at side
      rw [Nat.mul_assoc 4 _ (t+4)]
      omega
    · rw [loc.group_size,Nat.mul_add] at tight
      omega

/-- Necessary conditions at every successive entry. The initial
horizon has K = 0 and the number of visitors decreases on each call. -/
def Walk (t g : Nat) : Nat → Nat → Prop
  | 0, K => ¬PacketFits t g 0 K 0 ∧ ¬WideFits t g 0 K 0
  | a+1, K => ∃ k v, Payment t g (a+1) K k v ∧ Walk t g a (k+1)

theorem Landing.walk (landing : Landing c xs P Q r pre mid y z K)
    (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs)
    (pos : 1 ≤ t) (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t)
    (fail : ¬CanClear 0 t c xs left (pre++mid) r P Q B) :
    Walk t (count (Shares c xs P r)) (count (Touched c xs P r y)) K := by
  generalize eq : count (Touched c xs P r y) = a
  induction a generalizing y z K with
  | zero =>
    rw [Walk]
    constructor
    · rintro ⟨j,sm,room,pay⟩
      apply fail
      apply loc.before_fits o pos landing.split landing.scan
      exact ⟨j,sm,by omega,by omega⟩
    intro fit
    apply fail
    apply landing.wide (v := 0) loc o _ (by rwa [eq])
    have charge := loc.prefix_line t
    have sub := work_mono (A := Ordinary c xs P b) (C := Core c xs P r b y)
      (fun _ hi => .inl hi) pre
    rw [work_append]
    omega
  | succ a ih =>
    obtain ⟨w,d,k,v,next,len,condition⟩ :=
      landing.step loc o short ord miss tight fail (by omega)
    rw [eq] at condition
    exact ⟨k,v,condition,ih next (by omega)⟩

end Hanoi.Replay.Switch
