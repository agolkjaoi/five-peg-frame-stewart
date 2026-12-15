import HanoiReplaySwitchRoute

/-! Greedy scan of the actual arm. Restart on the very request which
completed the preceding interval. This allows the price of the first
complete interval to differ from the prices of subsequent intervals. -/
namespace Hanoi.Replay.Switch
open Essential General Gates

variable {n p r k : Nat} {P Q B A : Fin p} {c : Board n p}
    {xs ys : List (Move n p)} {w v : Word p}

theorem complete_many {e : Edge p} (full : Complete P Q [e]) : p ≤ 4 := by
  have sub : List.finRange p ⊆ [P,Q,e.1,e.2] := by
    intro x _
    by_cases hp : x = P
    · simp [hp]
    by_cases hq : x = Q
    · simp [hq]
    obtain ⟨m,mem,hit⟩ := full x hp hq
    simp [requests] at mem
    subst m
    simp [ends] at hit
    simp [hp,hq,hit]
  have card (us : List (Fin p)) : count (fun j => j ∈ us) ≤ us.length := by
    induction us with
    | nil => simp [count_none]
    | cons a us ih =>
      have h := count_remove (i := a) (A := fun j => j ∈ a::us) List.mem_cons_self
      have le := count_subset (J := fun j => j ∈ a::us ∧ j ≠ a) (S := fun j => j ∈ us)
        (fun _ m => (List.mem_cons.mp m.1).resolve_left m.2)
      rw [List.length_cons,← h]; exact Nat.succ_le_succ (Nat.le_trans le ih)
  have le := count_subset (J := fun j : Fin p => j.val < p)
    (S := fun j => j ∈ [P,Q,e.1,e.2]) (fun j _ => sub (rank_mem j))
  rw [count_lt (Nat.le_refl _)] at le
  exact Nat.le_trans le (card _)

theorem missed (few : ¬Complete P Q w) :
    ∃ A, CommonPeg P Q A ∧ ∀ m ∈ requests w, ¬m A := by
  obtain ⟨A,h⟩ := Classical.not_forall.mp few
  obtain ⟨ap,hp⟩ := Classical.not_imp.mp h
  obtain ⟨aq,bad⟩ := Classical.not_imp.mp hp
  exact ⟨A,⟨ap,aq⟩,fun m mem hit => bad ⟨m,mem,hit⟩⟩

theorem Route.wait (h : Route P Q B A v k) (free : ∀ m ∈ requests w, ¬m A) :
    Route P Q B A (w++v) k := by
  induction w with
  | nil => exact h
  | cons e w ih =>
    exact .see (free _ List.mem_cons_self) (ih (fun _ he => free _ (List.mem_cons_of_mem _ he)))

theorem first_complete (atB : CommonPeg P Q B) (full : Complete P Q (high r c xs)) :
    ∃ us x vs, xs = us++x::vs ∧ r ≤ x.1.val ∧
      ¬Complete P Q (high r c us) ∧ Complete P Q (high r c (us++[x])) := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil =>
    obtain ⟨_,h,_⟩ := full B atB.1 atB.2
    simp [high,requests] at h
  | cons x zs ih =>
    rw [List.reverse_cons] at full ⊢
    generalize zs.reverse = xs at *
    by_cases h : Complete P Q (high r c xs)
    · obtain ⟨us,y,vs,rfl,ge,few,done⟩ := ih h
      exact ⟨us,y,vs++[x],by simp,ge,few,done⟩
    refine ⟨xs,x,[],rfl,?_,h,full⟩
    apply Nat.le_of_not_gt
    intro low
    apply h
    simpa [high_append,high,low] using full


/-- Each successful step certifies a complete prefix. Only its final
move is used twice, and that move is upper. -/
inductive Scan (P Q : Fin p) (r : Nat) :
    Board n p → List (Move n p) → Nat → Prop
  | stop {c xs} (few : ¬Complete P Q (high r c xs)) : Scan P Q r c xs 0
  | step {c us x vs k} (big : r ≤ x.1.val) (few : ¬Complete P Q (high r c us))
      (paid : Complete P Q (high r c (us++[x])))
      (tail : Scan P Q r (run c us) (x::vs) k) : Scan P Q r c (us++x::vs) (k+1)

theorem scan (hp : 5 ≤ p) (atB : CommonPeg P Q B) (r : Nat)
    (c : Board n p) (xs : List (Move n p)) : ∃ k, Scan P Q r c xs k := by
  generalize hs : xs.length = s
  induction s using Nat.strongRecOn generalizing c xs with
  | ind s ih =>
    by_cases full : Complete P Q (high r c xs)
    case neg => exact ⟨_,.stop full⟩
    obtain ⟨us,x,vs,rfl,big,few,paid⟩ := first_complete atB full
    have hn : us ≠ [] := by
      rintro rfl
      simp only [List.nil_append,high,if_neg (Nat.not_lt_of_le big)] at paid
      have := complete_many paid
      omega
    have shorter : (x::vs).length < s := by
      have : 0 < us.length := by cases us <;> first | contradiction | simp
      rw [List.length_append] at hs
      omega
    obtain ⟨_,tail⟩ := ih _ shorter (run c us) (x::vs) rfl
    exact ⟨_,.step big few paid tail⟩

theorem Scan.route (h : Scan P Q r c xs k) (atB : CommonPeg P Q B) :
    ∃ A, CommonPeg P Q A ∧ Route P Q B A (high r c xs) (k+1) := by
  induction h with
  | stop few => exact incomplete_route atB few
  | step _ few _ _ ih =>
    obtain ⟨D,hd,rest⟩ := ih
    obtain ⟨A,ha,free⟩ := missed few
    rw [high_append]
    exact ⟨A,ha,(Route.change hd rest).wait free⟩


variable {S : Fin n → Prop} {d l : Nat}

/-- Every complete subinterval pays at least d in selected low moves. -/
def IntervalCost (P Q : Fin p) (r : Nat) (S : Fin n → Prop) (c : Board n p)
    (xs : List (Move n p)) (d : Nat) :=
  ∀ a z b, xs = a++z++b → Complete P Q (high r (run c a) z) → d ≤ work S z

theorem IntervalCost.suffix (h : IntervalCost P Q r S c (xs++ys) d) :
    IntervalCost P Q r S (run c xs) ys d := by
  intro a z b split full
  apply h (xs++a) z b (by simp [split])
  rw [run_append]
  exact full

theorem Scan.cost (h : Scan P Q r c xs k) (small : ∀ i, S i → i.val < r)
    (pay : IntervalCost P Q r S c xs d) : k*d ≤ work S xs := by
  induction h with
  | stop => simp
  | @step c us x vs k big _ full _ ih =>
    have first := pay [] (us++[x]) vs (by simp) full
    have tail := ih pay.suffix
    rw [← overlap_cost small big,Nat.succ_mul]
    omega

theorem Scan.first_cost (h : Scan P Q r c xs (k+1)) (small : ∀ i, S i → i.val < r)
    (first : ∀ z b, xs = z++b → Complete P Q (high r c z) → l ≤ work S z)
    (pay : IntervalCost P Q r S c xs d) : l + k*d ≤ work S xs := by
  cases h with
  | @step _ us x vs _ big _ full tail =>
    have front := first (us++[x]) vs (by simp) full
    rw [← overlap_cost small big]
    exact Nat.add_le_add front (tail.cost small pay.suffix)


/-- The disks outside P at the start of a complete interval all move
during that interval. Project away every other disk, including the
upper disks that generate the requests. -/
theorem complete_play {c : Board n (p+2)} {P Q : Fin (p+2)}
    {xs : List (Move n (p+2))} (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (small : ∀ i, S i → i.val < r) (init : ∀ i, S i → CommonPeg P Q (c i))
    (full : Complete P Q (high r c xs)) :
    ∃ V : Word (p+1), Plays (count S) V ∧ V.length = work S xs := by
  obtain ⟨ys,U,read,eq,_,len⟩ := read_actual leg small
  let F := (ranks S).get
  have all (j) : Visits ys j := by
    have a := init (F j) ((members S _).mpr ⟨j,rfl⟩)
    obtain ⟨us,vs,split,empty⟩ := observed read (full _ a.1 a.2)
    apply Classical.byContradiction
    intro no
    rw [split] at no
    exact empty j (run_stationary _ _ us
      (fun a ha e => no ⟨a,List.mem_append_left _ ha,e⟩))
  have play : Plays (count S) (word (c ∘ F) ys) := ⟨_,_,read.legal,all,rfl⟩
  obtain ⟨V,v,letters⟩ := play.shrink (P := Q) (by rw [eq]; exact off.sub (letters_sub ..))
  have size := congrArg List.length letters
  rw [List.length_map,length_word,len] at size
  exact ⟨V,v,size⟩


variable {c : Board n 6} {P Q B : Fin 6} {f b : Fin n} {t : Nat}
    {xs pre mid post start rest left : List (Move n 6)}

/-- Lower bound for any subinterval, in terms of the low disks which
start outside. No condition about an obstruction is needed here. -/
theorem Cut.outside_play {a z e : List (Move n 6)}
    (cut : Cut c xs P Q r (a++z++e) post B)
    (full : Complete P Q (high r (run c a) z)) :
    ∃ V : Word 5, Plays (count (fun i => Low xs r i ∧ run c a i ≠ P)) V ∧
      V.length ≤ work (Low xs r) z := by
  have leg := cut.parts.1
  rw [List.append_assoc] at leg
  have path := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).2).1
  have off := cut.avoids.1
  rw [word_append,word_append] at off
  let S := fun i => Low xs r i ∧ run c a i ≠ P
  have init (i) (hi : S i) : CommonPeg P Q (run c a i) := by
    refine ⟨hi.2,fun eq => cut.off.stays (cut.off.start hi.1.2) ?_⟩
    exact ⟨a,z++e++post,by rw [cut.split]; simp,eq⟩
  obtain ⟨V,v,l⟩ := complete_play path off.parts.1.parts.2 (fun i h => h.1.1) init full
  exact ⟨V,v,l ▸ work_mono (A := S) (C := Low xs r) (fun _ h => h.1) z⟩

theorem Located.scan_cost (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t)
    (fail : work (fun j => j.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t) :
    IntervalCost P Q r (Low xs r) c (pre++mid) 1 := by
  intro a z e split full
  have cut := loc.cut
  rw [split] at cut
  obtain ⟨V,v,le⟩ := cut.outside_play full
  obtain ⟨j,lo,away⟩ := loc.outsider (i := 1) (us := a) (vs := z++e++post.take 1)
    pos (fun i _ => five i) fail (by simp [split])
  have one := count_subset (J := fun i => i = j) (S := fun i => Low xs r i ∧ run c a i ≠ P)
    (fun _ eq => eq.symm ▸ And.intro lo away)
  rw [count_one] at one
  exact Nat.le_trans one (Nat.le_trans v.size le)


/-- Any payment rule for the later intervals that covers one packet
transfer per completion suffices. The initial gathering and final
transfer are charged just once. -/
theorem Located.post_scan {J : Fin n → Prop}
    (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t) (ne : P ≠ Q)
    (sub : ∀ i, J i → Shares c xs P r i)
    (free : ∀ i, J i → ¬AtPeg c pre i P)
    (cost : IntervalCost P Q r (Low xs r) (run c pre) mid (frameFour (count J)))
    (pay : 2^(t+1)*count (Shares c xs P r) + 3*frameFour (count J) ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  have dst : CommonPeg P Q B := ⟨loc.cut.away,loc.cut.other⟩
  obtain ⟨q,h⟩ := scan (by decide : 5 ≤ 6) dst r (run c pre) mid
  obtain ⟨A,a,route⟩ := h.route dst
  apply loc.route ne (start := pre) (rest := mid) rfl sub free a route
  apply loc.packet_budget pos sub
  have low := h.cost (fun _ h => h.1) cost
  have first := work_mono sub pre
  have final := work_mono (A := Low xs r) (C := fun i => i.val < r) (fun _ h => h.1) mid
  rw [show 2+(q+1) = 3+q by omega, Nat.add_mul]
  omega

/-- With one share it is enough for that disk to have avoided P up
to the first cut. The later part can contain arbitrarily many covers. -/
theorem Located.one_free (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q) (one : count (Shares c xs P r) = 1)
    (free : ∀ i, Shares c xs P r i → ¬AtPeg c pre i P) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  by_cases room : 2^(t+1)*count (Low xs r) + towerChargeAt 1 t ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t
  · exact skip 0 t _ _ _ _ _ _ _ _ room
  have unit : frameFour 1 = 1 := FrameLevels.four_level 0 1 (by decide)
  apply loc.post_scan pos ne (fun _ h => h) free
  · rw [one,unit]
    exact (loc.scan_cost pos (Nat.lt_of_not_ge room)).suffix
  · rw [one,unit,Nat.mul_one,Nat.mul_one]
    have big : 4 ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t+1 by omega)
    omega


theorem Route.concat {p q m : Nat} {P Q A B D : Fin p} {w v : Word p}
    (h : Route P Q D A w q) (g : Route P Q B D v m) :
    Route P Q B A (w++v) (q+m) := by
  induction h with
  | done => simpa
  | see clear _ ih => exact .see clear ih
  | change out _ ih =>
    rw [Nat.succ_add]
    exact .change out ih

/-- Restart the scan at the first cut. This may overcharge a straddling
completion by one transfer, but makes the two counts independent. -/
theorem Located.both_scans {J : Fin n → Prop} {u v : Nat}
    (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t) (ne : P ≠ Q)
    (sub : ∀ i, J i → Shares c xs P r i)
    (h : Scan P Q r c pre u) (g : Scan P Q r (run c pre) mid v)
    (pay : 2^(t+1)*count (Shares c xs P r) + (u+v+4)*frameFour (count J) ≤
      2*2^(t+1)*count J + work (fun i => ¬Keep xs r J i) left +
        work (Shares c xs P r) pre + work (fun i => i.val < r) mid) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  obtain ⟨D,d,later⟩ := g.route ⟨loc.cut.away,loc.cut.other⟩
  obtain ⟨A,a,earlier⟩ := h.route d
  have full := earlier.concat later
  rw [← high_append] at full
  have free (i) (hi : J i) : ¬AtPeg c [] i P := by
    rintro ⟨us,vs,e,z⟩
    have empty := (List.append_eq_nil_iff.mp e.symm).1
    subst us
    exact (sub i hi).2 z
  apply loc.route ne (start := []) (rest := pre++mid) rfl sub free a full
  apply loc.packet_budget pos sub
  rw [show 2+(u+1+(v+1)) = u+v+4 by omega,show work J ([] : List (Move n 6)) = 0 from rfl,
    Nat.zero_add]
  exact pay

theorem Route.single {A : Fin 6} {w : Word 6} (h : Route P Q B A w k)
    (ne : P ≠ Q) (atA : CommonPeg P Q A) (one : n = 1) (init : ∀ j, CommonPeg P Q (c j)) :
    Service c P Q B w (k+1) := by
  subst n
  have eq : c = fun _ => c 0 := funext (fun i => congrArg c (by omega : i = 0))
  have route : Route P Q B (c 0) w (k+1) := .change atA h
  have served := route.serve ne (init 0) 1
  rw [show frameFour 1 = 1 from FrameLevels.four_level 0 1 (by decide),Nat.mul_one] at served
  rw [eq]
  exact served

theorem Located.one_route {A : Fin 6} {q : Nat}
    (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q) (one : count (Shares c xs P r) = 1)
    (out : CommonPeg P Q A) (h : Route P Q B A (high r c (pre++mid)) q)
    (fit : q+1 ≤ 2^(t+1) + work (Shares c xs P r) pre + work (fun i => i.val < r) mid) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  let J := Shares c xs P r
  have init (i) (hi : J i) : CommonPeg P Q (c i) := ⟨hi.2,loc.cut.off.start hi.1.2⟩
  have free (i) (hi : J i) : ¬AtPeg c [] i P := by
    rintro ⟨us,vs,e,z⟩
    have empty := (List.append_eq_nil_iff.mp e.symm).1
    subst us
    exact hi.2 z
  have u (j) : CommonPeg P Q ((c ∘ (ranks J).get) j) :=
    init _ ((members J _).mpr ⟨j,rfl⟩)
  apply Service.can_clear (start := []) (rest := pre++mid) rfl (fun _ hi => hi) free
    (h.single ne out one u)
  apply loc.packet_budget pos (fun _ hi => hi)
  change 2^(t+1)*count (Shares c xs P r) + (0 + (q+1)) ≤
    2*2^(t+1)*count (Shares c xs P r) + _ + _ + _
  rw [one,Nat.mul_one,Nat.mul_one]
  omega

theorem Located.one_scan {u : Nat} (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (ne : P ≠ Q) (one : count (Shares c xs P r) = 1)
    (h : Scan P Q r c pre u)
    (fit : u + 3 ≤ 2^(t+1) + work (Shares c xs P r) pre) :
    CanClear 0 t c xs left (pre++mid) r P Q B := by
  by_cases room : 2^(t+1)*count (Low xs r) + towerChargeAt 1 t ≤
      work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t
  · exact skip 0 t _ _ _ _ _ _ _ _ room
  obtain ⟨v,g⟩ := scan (by decide : 5 ≤ 6) ⟨loc.cut.away,loc.cut.other⟩ r (run c pre) mid
  have low := g.cost (fun _ hi => hi.1) (loc.scan_cost pos (Nat.lt_of_not_ge room)).suffix
  have tail := work_mono (A := Low xs r) (C := fun i => i.val < r) (fun _ h => h.1) mid
  obtain ⟨D,d,later⟩ := g.route ⟨loc.cut.away,loc.cut.other⟩
  obtain ⟨A,a,earlier⟩ := h.route d
  have full := earlier.concat later
  rw [← high_append] at full
  exact loc.one_route pos ne one a full (by omega)

end Hanoi.Replay.Switch
