import HanoiPropagation

/-! A capacity bound for disks making one or two moves, with arbitrary
initial and final boards. -/
namespace Hanoi.ShortTrips
open FrameLevels IntervalBound

variable {n p : Nat}

private abbrev pos (c : Board n p) (ms : List (Move n p)) (t : Nat) := run c (ms.take t)
private abbrev spent (ms : List (Move n p)) (d : Fin n) (t : Nat) := movesOf [d] (ms.take t)

private theorem monotone_time (c : Board n p) (ms : List (Move n p)) (d : Fin n)
    {t s : Nat} (ts : t ≤ s) : spent ms d t ≤ spent ms d s ∧
    (pos c ms t d ≠ pos c ms s d → spent ms d t < spent ms d s) := by
  have split : ms.take s = ms.take t ++ (ms.drop t).take (s-t) := by
    conv => lhs; rw [show s=t+(s-t) by omega,List.take_add]
  simp only [spent,pos,split,movesOf_append,run_append]
  refine ⟨by omega,fun ne => ?_⟩
  by_cases zero : movesOf [d] ((ms.drop t).take (s-t))=0
  · exact False.elim (ne (Grosu.stationary_of_zero _ _ _ zero).symm)
  · omega

private theorem spent_le (ms : List (Move n p)) (d : Fin n) (t : Nat) :
    spent ms d t ≤ movesOf [d] ms := by
  have h := movesOf_append [d] (ms.take t) (ms.drop t)
  rw [List.take_append_drop] at h; unfold spent; omega

private def stops (d : Fin n) : List (Move n p) → List (Fin p)
  | [] => []
  | m::ms => if m.1=d then m.2::stops d ms else stops d ms

private theorem stops_length (ms : List (Move n p)) (d : Fin n) :
    (stops d ms).length = movesOf [d] ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => by_cases e : m.1=d <;> simp [stops,movesOf,List.countP_cons,e] at ih ⊢ <;> omega

private theorem sample (d : Fin n) (c : Board n p) (xs ys : List (Move n p)) :
    (c d :: stops d (xs++ys))[movesOf [d] xs]? = some (run c xs d) := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨a,b⟩ := m
    have h := ih (place c a b)
    by_cases e : a=d
    · subst a; simpa [stops,movesOf,List.countP_cons,run,place] using h
    · simpa [stops,movesOf,List.countP_cons,run,place,e,Ne.symm e] using h

private theorem at_time (d : Fin n) (c : Board n p) (ms : List (Move n p)) (t : Nat) :
    (c d :: stops d ms)[spent ms d t]? = some (pos c ms t d) := by
  simpa using sample d c (ms.take t) (ms.drop t)

/-- Initial peg followed by all the destinations of this disk. -/
def itinerary (d : Fin n) (c : Board n p) (ms : List (Move n p)) := c d :: stops d ms

theorem itinerary_length (d : Fin n) (c : Board n p) (ms : List (Move n p)) :
    (itinerary d c ms).length = movesOf [d] ms+1 := by simp [itinerary,stops_length]

theorem at_cut_mem (d : Fin n) (c : Board n p) (xs ys : List (Move n p)) :
    run c xs d ∈ itinerary d c (xs++ys) := List.mem_of_getElem? (sample d c xs ys)

private theorem pick_move (ms : List (Move n p)) (d : Fin n) (j : Nat) (room : j < movesOf [d] ms) :
    ∃ xs b ys, ms=xs++(d,b)::ys ∧ movesOf [d] xs=j := by
  induction ms generalizing j with
  | nil => simp [movesOf] at room
  | cons m ms ih =>
    obtain ⟨a,b⟩ := m
    by_cases active : a=d
    · subst a
      cases j with
      | zero => exact ⟨[],b,ms,rfl,rfl⟩
      | succ j =>
        obtain ⟨xs,z,ys,eq,k⟩ := ih j (by simp [movesOf,List.countP_cons] at room ⊢; omega)
        exact ⟨(d,b)::xs,z,ys,by simp [eq],by simp [movesOf,List.countP_cons] at k ⊢; omega⟩
    · obtain ⟨xs,z,ys,eq,k⟩ := ih j (by simpa [movesOf,List.countP_cons,active] using room)
      exact ⟨(a,b)::xs,z,ys,by simp [eq],by simpa [movesOf,List.countP_cons,active] using k⟩

/-- A move recorded with its time, both peg labels, and how many moves
the same disk had made before it. -/
private structure Event (c : Board n p) (ms : List (Move n p)) (d : Fin n)
    (t : Nat) (a b : Fin p) : Prop where
  source : pos c ms t d=a
  allowed : Legal (pos c ms t) (d,b)
  afterPeg : pos c ms (t+1) d=b
  cost : spent ms d (t+1)=spent ms d t+1

private theorem event_at (c : Board n p) (ms : List (Move n p)) (leg : LegalPath c ms)
    (d : Fin n) (j : Nat) (room : j < movesOf [d] ms) :
    ∃ t a b, spent ms d t=j ∧ Event c ms d t a b := by
  obtain ⟨xs,b,ys,rfl,count⟩ := pick_move ms d j room
  let t := xs.length
  have before : (xs++(d,b)::ys).take t=xs := by simp [t]
  have next : (xs++(d,b)::ys).take (t+1)=xs++[(d,b)] := by simp [t,List.take_append]
  refine ⟨t,run c xs d,b,by simpa [spent,before] using count,?_,?_,?_,?_⟩
  · simp [pos,before]
  · simpa [pos,before] using ((legalPath_append ..).mp leg).2.1
  · simp [pos,next,run_append,run,place]
  · simp [spent,before,next,movesOf_append,movesOf]

private def Uses (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) :=
  ∃ t a b, Event c ms d t a b ∧ a∈S ∧ b∈S

private def Inside (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) :=
  ∀ t, pos c ms t d ∈ S

private theorem pair_clear {c : Board n p} {ms : List (Move n p)} {d : Fin n}
    {S : List (Fin p)} {a b : Fin p} (members : ∀ v, v∈S ↔ v=a ∨ v=b)
    (use : Uses c ms d S) :
    ∃ t, ∀ i : Fin n, i < d → pos c ms t i ≠ a ∧ pos c ms t i ≠ b := by
  obtain ⟨t,x,y,event,hx,hy⟩ := use
  have diff : x ≠ y := event.source ▸ event.allowed.1
  refine ⟨t,fun i lt => ?_⟩
  have clear := event.allowed.2 i lt
  change pos c ms t i ≠ pos c ms t d ∧ pos c ms t i ≠ y at clear
  rw [event.source] at clear
  rcases (members x).mp hx with ex | ex <;> rcases (members y).mp hy with ey | ey <;>
    simp_all [And.comm]

private def choices {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | r+1, x::xs => choices (r+1) xs ++ (choices r xs).map (x::·)

private theorem filter_choice {α : Type} (f : α → Bool) (xs : List α) :
    xs.filter f ∈ choices (xs.filter f).length xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    cases h : f x with
    | true => simp [List.filter_cons,h,choices,ih]
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      cases size : (xs.filter f).length with
      | zero => rw [size] at ih; simpa only [choices] using ih
      | succ r => rw [size] at ih; exact List.mem_append_left _ ih

private def labels (p : Nat) (r : Nat) := choices r (List.finRange p)

private theorem get_label (ds : List (Fin p)) (nd : ds.Nodup) :
    ∃ S ∈ labels p ds.length, S.length=ds.length ∧ ∀ v, v∈S ↔ v∈ds := by
  let S := (List.finRange p).filter (fun v => decide (v∈ds))
  have mem (v : Fin p) : v∈S ↔ v∈ds := by
    have all : v ∈ List.finRange p := List.mem_iff_get.mpr ⟨⟨v.val,by simp⟩,by simp⟩
    simp [S,all]
  have ndS : S.Nodup := ((Grosu.ranks_sorted p).filter _).imp (fun h => Fin.ne_of_lt h)
  have a := Grosu.distinct_count S ds ndS (fun v => (mem v).mp)
  have b := Grosu.distinct_count ds S nd (fun v => (mem v).mpr)
  have size : S.length=ds.length := by omega
  refine ⟨S,?_,size,mem⟩
  rw [←size]; exact filter_choice _ _

private theorem choice_lengths {α : Type} (xs : List α) :
    (choices 1 xs).length=xs.length ∧
    (choices 2 xs).length+xs.length=tri xs.length ∧
    (choices 3 xs).length+(choices 2 xs).length+tri xs.length=tet xs.length := by
  induction xs with
  | nil => simp [choices,tri,tet]
  | cons x xs ih =>
    simp only [choices,List.length_append,List.length_map,List.length_cons,List.length_nil,
      tri_succ,tet]
    simp only [Nat.reduceAdd] at *
    omega

private def Owner (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) :=
  Uses c ms d S ∧ ∀ u : Fin n, d < u → ¬ Uses c ms u S

private inductive Award (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) : Prop where
  | pair : S.length=2 → Owner c ms d S → Award c ms d S
  | triple : S.length=3 → Inside c ms d S →
      (∀ i : Fin n, i < d → Inside c ms i S → 3 ≤ movesOf [i] ms) → Award c ms d S

private theorem pair_label {a b : Fin p} (diff : a ≠ b) :
    ∃ S ∈ labels p 2, S.length=2 ∧ ∀ v, v∈S ↔ v=a ∨ v=b := by
  simpa using get_label [a,b] (by simp [diff])

private theorem four_changes {c : Board n p} {ms : List (Move n p)} {i : Fin n}
    {v w x y : Nat} (vw : v ≤ w) (wx : w ≤ x) (xy : x ≤ y)
    (a : pos c ms v i ≠ pos c ms w i) (b : pos c ms w i ≠ pos c ms x i)
    (z : pos c ms x i ≠ pos c ms y i) : 3 ≤ movesOf [i] ms := by
  have := (monotone_time c ms i vw).2 a
  have := (monotone_time c ms i wx).2 b
  have := (monotone_time c ms i xy).2 z
  have := spent_le ms i y
  omega

private theorem witnessed {c : Board n p} {ms : List (Move n p)} (leg : LegalPath c ms)
    (d : Fin n) (j : Nat) (room : j < movesOf [d] ms) {a b : Fin p}
    (atA : (c d :: stops d ms)[j]?=some a) (atB : (c d :: stops d ms)[j+1]?=some b) :
    ∃ t, spent ms d t=j ∧ Event c ms d t a b := by
  obtain ⟨t,x,y,idx,ev⟩ := event_at c ms leg d j room
  have src := at_time d c ms t
  have dst := at_time d c ms (t+1)
  rw [idx,atA,ev.source] at src
  rw [ev.cost,idx,atB,ev.afterPeg] at dst
  exact ⟨t,idx,Option.some.inj src ▸ Option.some.inj dst ▸ ev⟩

private theorem award {c : Board n p} {ms : List (Move n p)} (leg : LegalPath c ms)
    (d : Fin n) (moved : 0 < movesOf [d] ms) (cheap : movesOf [d] ms ≤ 2) :
    ∃ S ∈ labels p 2 ++ labels p 3, Award c ms d S := by
  classical
  by_cases own : ∃ S ∈ labels p 2, S.length=2 ∧ Owner c ms d S
  · obtain ⟨S,mem,size,paid⟩ := own
    exact ⟨S,List.mem_append_left _ mem,.pair size paid⟩
  have later {t : Nat} {a b : Fin p} (ev : Event c ms d t a b) :
      ∃ s, ∀ i : Fin n, i ≤ d → pos c ms s i ≠ a ∧ pos c ms s i ≠ b := by
    have ab : a ≠ b := ev.source ▸ ev.allowed.1
    obtain ⟨S,mem,size,members⟩ := pair_label ab
    have use : Uses c ms d S := ⟨t,a,b,ev,(members a).mpr (.inl rfl),(members b).mpr (.inr rfl)⟩
    have existsBig : ∃ u : Fin n, d < u ∧ Uses c ms u S := by
      apply Classical.byContradiction; intro none
      exact own ⟨S,mem,size,use,fun u lt h => none ⟨u,lt,h⟩⟩
    obtain ⟨u,lt,big⟩ := existsBig
    obtain ⟨s,clear⟩ := pair_clear members big
    exact ⟨s,fun i small => clear i (Nat.lt_of_le_of_lt small lt)⟩
  have len := stops_length ms d
  cases word : stops d ms with
  | nil => simp [word] at len; omega
  | cons b rest =>
    obtain ⟨v,cv,ev⟩ := witnessed leg d 0 moved (a := c d) (b := b) rfl (by simp [word])
    obtain ⟨late,lateClear⟩ := later ev
    have off := lateClear d (Nat.le_refl _)
    cases rest with
    | nil =>
      have past := at_time d c ms late
      have room := spent_le ms d late
      simp [word] at len
      rcases (show spent ms d late=0 ∨ spent ms d late=1 by omega) with h | h
      · rw [word,h] at past; exact False.elim (off.1 (Option.some.inj past).symm)
      · rw [word,h] at past; exact False.elim (off.2 (Option.some.inj past).symm)
    | cons z tail =>
      have short := len
      simp [word] at short
      have nilTail : tail=[] := List.length_eq_zero_iff.mp (by omega)
      subst tail
      have count : movesOf [d] ms=2 := by simpa [word] using len.symm
      obtain ⟨w,cw,ew⟩ := witnessed leg d 1 (by omega) (a := b) (b := z) (by simp [word]) (by simp [word])
      obtain ⟨early,earlyClear⟩ := later ew
      have placeAt (s : Nat) : (spent ms d s=0 ∧ pos c ms s d=c d) ∨
          (spent ms d s=1 ∧ pos c ms s d=b) ∨ (spent ms d s=2 ∧ pos c ms s d=z) := by
        have h := at_time d c ms s
        have max := spent_le ms d s
        rcases (show spent ms d s=0 ∨ spent ms d s=1 ∨ spent ms d s=2 by omega) with eq | eq | eq
        · exact .inl ⟨eq,(Option.some.inj (by simpa [word,eq] using h : some (c d)=some (pos c ms s d))).symm⟩
        · exact .inr (.inl ⟨eq,(Option.some.inj (by simpa [word,eq] using h : some b=some (pos c ms s d))).symm⟩)
        · exact .inr (.inr ⟨eq,(Option.some.inj (by simpa [word,eq] using h : some z=some (pos c ms s d))).symm⟩)
      have lo := earlyClear d (Nat.le_refl _)
      have ce : spent ms d early=0 := by rcases placeAt early with h | h | h <;> simp_all
      have cl : spent ms d late=2 ∧ pos c ms late d=z := by rcases placeAt late with h | h | h <;> simp_all
      have az : c d ≠ z := fun eq => off.1 (cl.2.trans eq.symm)
      have ab : c d ≠ b := ev.source ▸ ev.allowed.1
      have bz : b ≠ z := ew.source ▸ ew.allowed.1
      have evTime : early ≤ v := by
        apply Classical.byContradiction; intro h
        have inc := (monotone_time c ms d (show v+1 ≤ early by omega)).1
        have := ev.cost; omega
      have vw : v ≤ w := by
        apply Classical.byContradiction; intro h
        have inc := (monotone_time c ms d (show w ≤ v by omega)).1
        omega
      have wl : w ≤ late := by
        apply Classical.byContradiction; intro h
        have inc := (monotone_time c ms d (show late ≤ w by omega)).1
        omega
      obtain ⟨S,mem,size,members⟩ := get_label [c d,b,z] (by simp [ab,az,bz])
      refine ⟨S,List.mem_append_right _ mem,.triple size ?_ ?_⟩
      · intro t; apply (members _).mpr
        rcases placeAt t with h | h | h <;> simp [h.2]
      · intro i lt inside
        have only (t : Nat) : pos c ms t i=c d ∨ pos c ms t i=b ∨ pos c ms t i=z := by
          simpa using (members _).mp (inside t)
        have before := earlyClear i (Nat.le_of_lt lt)
        have first := ev.allowed.2 i lt
        change pos c ms v i ≠ pos c ms v d ∧ pos c ms v i ≠ b at first
        rw [ev.source] at first
        have second := ew.allowed.2 i lt
        change pos c ms w i ≠ pos c ms w d ∧ pos c ms w i ≠ z at second
        rw [ew.source] at second
        have after := lateClear i (Nat.le_of_lt lt)
        have A := (only early).resolve_right (fun h => h.elim before.1 before.2)
        have C := ((only v).resolve_left first.1).resolve_left first.2
        have A' := (only w).resolve_right (fun h => h.elim second.1 second.2)
        have C' := ((only late).resolve_left after.1).resolve_left after.2
        apply four_changes (c := c) (ms := ms) (i := i) evTime vw wl <;> simp [A,C,A',C',az,Ne.symm az]

/-- Disks making one or two moves in any legal path on p+1 pegs.
No condition is imposed on the other disks or on either endpoint. -/
theorem capacity (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1))) (leg : LegalPath c ms)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (budget : ∀ d ∈ ds, 0 < movesOf [d] ms ∧ movesOf [d] ms ≤ 2) :
    ds.length ≤ tet p := by
  classical
  let slots := labels (p+1) 2 ++ labels (p+1) 3
  have existsLabel (d : Fin n) (mem : d∈ds) : ∃ S ∈ slots, Award c ms d S :=
    award leg d (budget d mem).1 (budget d mem).2
  let label (d : Fin n) := if h : d∈ds then (existsLabel d h).choose else []
  have cert (d : Fin n) (mem : d∈ds) : label d ∈ slots ∧ Award c ms d (label d) := by
    simpa [label,mem] using (existsLabel d mem).choose_spec
  have nd : (ds.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sorted
    intro i d hi hd lt eq
    have left := (cert i hi).2
    rw [eq] at left
    cases left with
    | pair two owner =>
      cases (cert d hd).2 with
      | pair _ later => exact owner.2 d lt later.1
      | triple three _ _ => omega
    | triple three inside _ =>
      cases (cert d hd).2 with
      | pair two _ => omega
      | triple _ _ force =>
        have := force i lt inside
        have := (budget i hi).2
        omega
  have seen := Grosu.distinct_count _ slots nd (by
    intro S mem; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem; exact (cert d hd).1)
  have sizes := (choice_lengths (List.finRange (p+1))).2.2
  simp only [List.length_finRange,tet] at sizes
  simp only [List.length_map,slots,labels,List.length_append] at seen
  omega

private theorem three_prices (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (vis : ∀ d ∈ ds, 0 < movesOf [d] ms) :
    3*ds.length ≤ movesOf ds ms + (ds.filter (fun d => decide (movesOf [d] ms=1))).length +
        (ds.filter (fun d => decide (movesOf [d] ms≤2))).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have one := vis d List.mem_cons_self
    have rest := ih (List.nodup_cons.mp nd).2 (fun i h => vis i (List.mem_cons_of_mem _ h))
    rw [movesOf_cons ms d ds nd]
    by_cases single : movesOf [d] ms=1 <;> by_cases cheap : movesOf [d] ms≤2 <;>
      simp [List.filter_cons,single,cheap] <;> omega

/-- The supporting line of slope three for the free-endpoint essential
distance. It is unconditional in both the disk count and peg count. -/
theorem three_move_line (n p : Nat) : EssentialLowerBound n (p+1) (3*n - tri p - tet p) := by
  intro c ms leg all
  let ds := List.finRange n
  have vis (d : Fin n) : 0 < movesOf [d] ms := by
    obtain ⟨m,hm,eq⟩ := all d
    exact List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  let cheap := fun d : Fin n => decide (movesOf [d] ms≤2)
  have cap := capacity p c ms leg (ds.filter cheap) ((Grosu.ranks_sorted n).filter cheap)
    (fun d hd => ⟨vis d,of_decide_eq_true (List.mem_filter.mp hd).2⟩)
  have singles := Grosu.singles_count n p c ms leg all
  have price := three_prices ms ds ((Grosu.ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => vis d)
  have count : movesOf ds ms ≤ ms.length := List.countP_le_length
  change ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤2))).length ≤ tet p at cap
  simp only [ds,List.length_finRange] at price count
  omega

theorem five_peg_42 : EssentialLowerBound 42 5 96 := three_move_line 42 4

private structure OnceAt (c : Board n p) (ms : List (Move n p)) (d : Fin n) (t : Nat) : Prop where
  action : ms[t]?=some (d,run c ms d)
  legal : Legal (pos c ms t) (d,run c ms d)
  before : ∀ s, s ≤ t → pos c ms s d=c d
  after : ∀ s, t < s → pos c ms s d=run c ms d

private theorem once_at (c : Board n p) (ms : List (Move n p)) (leg : LegalPath c ms)
    (d : Fin n) (one : movesOf [d] ms=1) : ∃ t, OnceAt c ms d t := by
  obtain ⟨xs,b,ys,rfl,zero⟩ := pick_move ms d 0 (by omega)
  let zs := xs++(d,b)::ys
  let t := xs.length
  have before : zs.take t=xs := by simp [zs,t]
  have next : zs.take (t+1)=xs++[(d,b)] := by simp [zs,t,List.take_append]
  have past : spent zs d t=0 := by simp [spent,before,zero]
  have moved : spent zs d (t+1)=1 := by rw [spent,next,movesOf_append,zero]; simp [movesOf]
  have tail : movesOf [d] ys=0 := by
    rw [movesOf_append,zero,Nat.zero_add] at one
    simpa [movesOf,List.countP_cons] using one
  have endPeg : run c zs d=b := by
    simp only [zs,run_append,run]
    rw [Grosu.stationary_of_zero _ _ _ tail]; simp [place]
  refine ⟨t,?_,?_,?_,?_⟩
  · simp [endPeg,zs,t]
  · rw [endPeg]; change Legal (run c (zs.take t)) (d,b); rw [before]
    exact ((legalPath_append ..).mp leg).2.1
  · intro s h
    apply Grosu.stationary_of_zero
    have inc := (monotone_time c zs d h).1
    change spent zs d s=0; omega
  · intro s h
    have inc := (monotone_time c zs d (show t+1≤s by omega)).1
    have sum := movesOf_append [d] (zs.take s) (zs.drop s)
    rw [List.take_append_drop] at sum
    change movesOf [d] zs=1 at one
    change movesOf [d] zs=spent zs d s+movesOf [d] (zs.drop s) at sum
    have noMore := Grosu.stationary_of_zero d (pos c zs s) (zs.drop s) (by omega)
    simpa [pos,←run_append] using noMore.symm

private theorem departure_before_arrival {c : Board n p} {ms : List (Move n p)}
    {i j : Fin n} {s t : Nat} (arrive : OnceAt c ms i s) (leave : OnceAt c ms j t)
    (same : run c ms i=c j) : t<s := by
  have ne : i ≠ j := by
    intro eq; subst j
    exact arrive.legal.1 ((arrive.before s (Nat.le_refl _)).trans same.symm)
  have diff : s ≠ t := by
    intro eq; subst t
    have h := arrive.action.symm.trans leave.action
    exact ne (congrArg Prod.fst (Option.some.inj h))
  apply Classical.byContradiction; intro late
  have st : s<t := by omega
  by_cases smaller : i<j
  · exact (leave.legal.2 i smaller).1 ((arrive.after t st).trans (same.trans (leave.before t (Nat.le_refl _)).symm))
  · have lt : j<i := by omega
    exact (arrive.legal.2 j lt).2 ((leave.before s (Nat.le_of_lt st)).trans same.symm)

/-- One peg order orients every disk that moves exactly once. The
clock at a peg is one past its last departure by such a disk, or zero
when there is no such departure. -/
theorem singleton_peg_order (c : Board n p) (ms : List (Move n p)) (leg : LegalPath c ms) :
    ∃ clock : Fin p → Nat, ∀ d, movesOf [d] ms=1 → clock (run c ms d)<clock (c d) := by
  classical
  let time (d : Fin n) := if h : movesOf [d] ms=1 then (once_at c ms leg d h).choose else 0
  have cert (d : Fin n) (h : movesOf [d] ms=1) : OnceAt c ms d (time d) := by
    simpa [time,h] using (once_at c ms leg d h).choose_spec
  let val (a : Fin p) (d : Fin n) := if movesOf [d] ms=1 ∧ c d=a then time d+1 else 0
  let maximum (a : Fin p) (ds : List (Fin n)) := (ds.map (val a)).foldr max 0
  have upper (a : Fin p) (ds : List (Fin n)) (b : Nat) (all : ∀ d ∈ ds, val a d ≤ b) :
      maximum a ds ≤ b := by
    induction ds with
    | nil => exact Nat.zero_le _
    | cons d ds ih => exact Nat.max_le.mpr ⟨all _ List.mem_cons_self,ih (fun i hi => all i (List.mem_cons_of_mem _ hi))⟩
  have lower (a : Fin p) (ds : List (Fin n)) (d : Fin n) (hd : d∈ds) : val a d ≤ maximum a ds := by
    induction ds with
    | nil => simp at hd
    | cons i ds ih =>
      rcases List.mem_cons.mp hd with rfl | mem
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)
  refine ⟨fun a => maximum a (List.finRange n),?_⟩
  intro d one
  have src := lower (c d) (List.finRange n) d (List.mem_iff_get.mpr ⟨⟨d.val,by simp⟩,by simp⟩)
  simp only [val,one,and_self,if_true] at src
  have dst := upper (run c ms d) (List.finRange n) (time d) (by
    intro i _
    by_cases h : movesOf [i] ms=1 ∧ c i=run c ms d
    · have lt := departure_before_arrival (cert d one) (cert i h.1) h.2.symm
      simp [val,h]; omega
    · simp [val,h])
  change maximum (run c ms d) (List.finRange n)<maximum (c d) (List.finRange n)
  omega

end Hanoi.ShortTrips
