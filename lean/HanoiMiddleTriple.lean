import HanoiShortTrips

/-! Three-move capacity with one-move disks marking the peg pairs.
A disk can use the triple a,b,c if it is on b at the marked time of ac,
has visited a earlier and visits c later. A three-move budget makes
this assignment injective even for visits to four different pegs. -/
namespace Hanoi.ShortTrips.Middle
open Essential FrameLevels IntervalBound

variable {n p : Nat} {c : Board n p} {ms : List (Move n p)}
    {i j d : Fin n} {s t u v : Nat} {a b x y z : Fin p}

theorem look (c : Board n p) (ms : List (Move n p)) (d : Fin n) (t : Nat) :
    (itinerary d c ms)[spent ms d t]? = some (pos c ms t d) := at_time d c ms t

private theorem fixed (leg : LegalPath c ms) (lt : i < j) (st : s ≤ t)
    (same : spent ms i s = spent ms i t)
    (touch : pos c ms s j = pos c ms s i ∨ pos c ms t j = pos c ms s i) :
    pos c ms s j = pos c ms t j := by
  let part := (ms.drop s).take (t-s)
  have eq : ms.take t = ms.take s ++ part := by
    conv => lhs; rw [show t=s+(t-s) by omega,List.take_add]
  have l := ((legalPath_append ..).mp
    (show LegalPath c (ms.take t ++ ms.drop t) by simpa using leg)).1
  rw [eq] at l
  have ok := ((legalPath_append ..).mp l).2
  have cut : pos c ms t = run (pos c ms s) part := by unfold pos; rw [eq,run_append]
  have zero : movesOf [i] part=0 := by
    unfold spent at same
    rw [eq,movesOf_append] at same
    omega
  have idle : ¬Visits part i := by
    rintro ⟨m,h,e⟩
    have : 0 < movesOf [i] part := List.countP_pos_iff.mpr ⟨m,h,by simp [e]⟩
    omega
  have on : pos c ms s j = pos c ms s i := by
    rcases touch with on | atEnd
    · exact on
    apply Classical.byContradiction
    intro away
    rw [cut] at atEnd
    exact blocked_larger_stays_off _ lt part ok (fun m h e => idle ⟨m,h,e⟩) away atEnd
  have stop := (barrier i j lt _ part ok idle).1 on
  rw [cut]
  exact (run_stationary _ j part (fun m h e => stop ⟨m,h,e⟩)).symm

private theorem unchanged (h : OnceAt c ms i t) (lt : i < j) :
    pos c ms (t+1) j = pos c ms t j := by
  have split : ms.take (t+1) = ms.take t ++ [(i,run c ms i)] := by
    rw [List.take_add_one]
    simp [h.action]
  simp [pos,split,run_append,run,place,Fin.ne_of_gt lt]

private theorem before_after (leg : LegalPath c ms) (lt : i < j)
    (one : movesOf [i] ms=1) (h : OnceAt c ms i t) :
    (∀ s, s ≤ t → pos c ms s j = c i ∨ pos c ms t j = c i →
      pos c ms s j = pos c ms t j) ∧
    (∀ s, t < s → pos c ms t j = run c ms i ∨ pos c ms s j = run c ms i →
      pos c ms t j = pos c ms s j) := by
  have move : spent ms i t < spent ms i (t+1) :=
    (monotone_time c ms i (Nat.le_succ t)).2 (by
      rw [h.after (t+1) (by omega)]
      exact h.legal.1)
  have limit := spent_le ms i (t+1)
  constructor
  · intro s st hit
    have := (monotone_time c ms i st).1
    exact fixed leg lt st (by omega) (by rwa [h.before s st])
  · intro s ts hit
    have := (monotone_time c ms i (show t+1 ≤ s by omega)).1
    have := spent_le ms i s
    rw [← unchanged h lt]
    apply fixed leg lt (by omega) (by omega)
    rwa [h.after _ (by omega),unchanged h lt]

theorem no_follow (leg : LegalPath c ms) (lt : i < j)
    (one : movesOf [i] ms=1) (su : s ≤ u)
    (start : pos c ms s j = c i) (finish : pos c ms u j = run c ms i) : False := by
  obtain ⟨t,h⟩ := once_at c ms leg i one
  obtain ⟨pre,post⟩ := before_after leg lt one h
  have ne : c i ≠ run c ms i := by rw [← h.before t (Nat.le_refl _)]; exact h.legal.1
  by_cases late : t < s
  · have here := (post u (by omega) (.inr finish)).trans finish
    exact ne (start.symm.trans ((post s late (.inl here)).symm.trans here))
  have atT := (pre s (by omega) (.inl start)).symm.trans start
  by_cases early : u ≤ t
  · exact ne (atT.symm.trans ((pre u early (.inr atT)).symm.trans finish))
  exact ne (atT.symm.trans ((post u (by omega) (.inr finish)).trans finish))

/-- A disk over b at the cut, with a visit to a before it and to x later. -/
def Hit (c : Board n p) (ms : List (Move n p)) (d : Fin n)
    (a b x : Fin p) (t : Nat) : Prop :=
  pos c ms t d = b ∧ (∃ s, s ≤ t ∧ pos c ms s d = a) ∧
    (∃ u, t ≤ u ∧ pos c ms u d = x)

private theorem one_side (ab : a ≠ b) (bx : b ≠ x)
    (h : Hit c ms d a b x t) (small : movesOf [d] ms ≤ 3) :
    (spent ms d t = 1 ∧ c d = a) ∨
    (movesOf [d] (ms.drop t) = 1 ∧ run c ms d = x) := by
  obtain ⟨mid,⟨s,st,first⟩,⟨u,tu,last⟩⟩ := h
  have p1 := (monotone_time c ms d st).2 (by rwa [first,mid])
  have p2 := (monotone_time c ms d tu).2 (by rwa [mid,last])
  have total (w : Nat) : movesOf [d] ms = spent ms d w + movesOf [d] (ms.drop w) := by
    rw [← movesOf_append,List.take_append_drop]
  have := total t
  have := total u
  by_cases h : spent ms d t=1
  · left
    exact ⟨h,(Grosu.stationary_of_zero d c (ms.take s)
      (show spent ms d s = 0 by omega)).symm.trans first⟩
  right
  refine ⟨by omega,?_⟩
  have eq := Grosu.stationary_of_zero d (pos c ms u) (ms.drop u) (by omega)
  simp only [pos,← run_append,List.take_append_drop] at eq
  exact eq.trans last

private theorem mixed (leg : LegalPath c ms) (hi : Hit c ms i a b x t)
    (hj : Hit c ms j a b x t) (li : spent ms i t=1 ∧ c i=a)
    (rj : movesOf [j] (ms.drop t)=1 ∧ run c ms j=x) : i=j := by
  obtain ⟨s,st,atS⟩ := hj.2.1
  obtain ⟨u,tu,atU⟩ := hi.2.2
  have split := (legalPath_append ..).mp
    (show LegalPath c (ms.take t ++ ms.drop t) by simpa using leg)
  have same := hi.1.trans hj.1.symm
  by_cases lt : i < j
  · apply False.elim
    apply no_follow split.1 lt li.1 st
    · simpa [pos,List.take_take,Nat.min_eq_left st,li.2] using atS
    · simpa [pos,List.take_take] using same.symm
  by_cases gt : j < i
  · apply False.elim
    apply no_follow split.2 gt rj.1 (Nat.zero_le (u-t))
    · simpa [pos] using same
    · simp only [pos,← run_append,List.take_append_drop]
      rw [show ms.take t ++ (ms.drop t).take (u-t) = ms.take u by
        rw [← List.take_add, Nat.add_sub_of_le tu]]
      exact atU.trans rj.2.symm
  omega

theorem hit_unique (leg : LegalPath c ms) (ab : a ≠ b) (bx : b ≠ x)
    (hi : Hit c ms i a b x t) (hj : Hit c ms j a b x t)
    (ci : movesOf [i] ms ≤ 3) (cj : movesOf [j] ms ≤ 3) : i=j := by
  have split := (legalPath_append ..).mp
    (show LegalPath c (ms.take t ++ ms.drop t) by simpa using leg)
  have same := hi.1.trans hj.1.symm
  rcases one_side ab bx hi ci with li | ri <;> rcases one_side ab bx hj cj with lj | rj
  · exact Grosu.one_move_unique split.1 (li.2.trans lj.2.symm) same li.1 lj.1
  · exact mixed leg hi hj li rj
  · exact (mixed leg hj hi lj ri).symm
  · exact Grosu.one_move_unique split.2 same
      (by rw [← run_append,List.take_append_drop,ri.2,rj.2]) ri.1 rj.1

/-- A distinguished one-move disk with specified endpoints. -/
def Arrow (c : Board n p) (ms : List (Move n p)) (i : Fin n)
    (a b : Fin p) (t : Nat) : Prop :=
  movesOf [i] ms=1 ∧ OnceAt c ms i t ∧ c i=a ∧ run c ms i=b

def Mark (c : Board n p) (ms : List (Move n p)) (a b : Fin p) (t : Nat) : Prop :=
  (∃ i, Arrow c ms i a b t) ∨ (∃ i, Arrow c ms i b a t)

theorem Mark.swap (m : Mark c ms a b t) : Mark c ms b a t := m.symm

def Paired (c : Board n p) (ms : List (Move n p)) (a b : Fin p) :=
  ∃ t, Mark c ms a b t

/-- All pairs of pegs in the itinerary have one-move representatives. -/
def Covered (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  ∀ a ∈ itinerary d c ms, ∀ b ∈ itinerary d c ms, a ≠ b → Paired c ms a b

def Full (c : Board n p) (ms : List (Move n p)) :=
  ∀ a b : Fin p, a ≠ b → Paired c ms a b

private theorem arrow_clear (leg : LegalPath c ms) (m : Arrow c ms i a b t)
    (many : 2 ≤ movesOf [d] ms)
    (va : ∃ s, pos c ms s d=a) (vb : ∃ s, pos c ms s d=b) :
    pos c ms t d ≠ a ∧ pos c ms t d ≠ b := by
  obtain ⟨one,h,rfl,rfl⟩ := m
  by_cases lt : d < i
  · have z := h.legal.2 d lt
    change pos c ms t d ≠ pos c ms t i ∧ pos c ms t d ≠ run c ms i at z
    rwa [h.before t (Nat.le_refl _)] at z
  have gt : i < d := by
    by_cases eq : i=d
    · subst d; omega
    omega
  obtain ⟨s,src⟩ := va
  obtain ⟨u,dst⟩ := vb
  have su : u < s := Nat.lt_of_not_ge (fun h => no_follow leg gt one h src dst)
  obtain ⟨pre,post⟩ := before_after leg gt one h
  have ne : c i ≠ run c ms i := by rw [← h.before t (Nat.le_refl _)]; exact h.legal.1
  constructor
  · intro e
    by_cases early : u ≤ t
    · exact ne (e.symm.trans ((pre u early (.inr e)).symm.trans dst))
    exact no_follow leg gt one (by omega) e dst
  · intro e
    by_cases late : t < s
    · exact ne (src.symm.trans ((post s late (.inl e)).symm.trans e))
    exact no_follow leg gt one (by omega) src e

theorem Mark.clear (m : Mark c ms a b t) (leg : LegalPath c ms)
    (many : 2 ≤ movesOf [d] ms)
    (va : ∃ s, pos c ms s d=a) (vb : ∃ s, pos c ms s d=b) :
    pos c ms t d ≠ a ∧ pos c ms t d ≠ b := by
  rcases m with ⟨i,h⟩ | ⟨i,h⟩
  · exact arrow_clear leg h many va vb
  · exact (arrow_clear leg h many vb va).symm

private theorem Mark.diff (m : Mark c ms a b s) (h : Mark c ms a x t)
    (ne : b ≠ x) : s ≠ t := by
  intro eq
  subst t
  rcases m with ⟨i,_,q,ia,ib⟩ | ⟨i,_,q,ib,ia⟩ <;>
    rcases h with ⟨j,_,r,ja,jx⟩ | ⟨j,_,r,jx,ja⟩ <;>
    have same := congrArg Prod.fst (Option.some.inj (q.action.symm.trans r.action)) <;>
    change i=j at same <;> subst j <;> simp_all

private theorem from_same (l : Arrow c ms i a b s) (r : Arrow c ms j a x t)
    (st : s<t) : i<j := by
  obtain ⟨_,h,ia,_⟩ := l
  obtain ⟨_,g,ja,_⟩ := r
  by_cases eq : j=i
  · subst j
    exact False.elim (g.legal.1 (h.after t st))
  by_cases ji : j<i
  · exact False.elim ((h.legal.2 j ji).1
      ((g.before s (by omega)).trans (ja.trans (ia.symm.trans (h.before s (by omega)).symm))))
  omega

private theorem to_same (l : Arrow c ms i a b s) (r : Arrow c ms j x b t)
    (st : s<t) : j<i := by
  obtain ⟨_,h,_,ib⟩ := l
  obtain ⟨_,g,_,jb⟩ := r
  by_cases eq : i=j
  · subst i
    exact False.elim (g.legal.1 (h.after t st))
  by_cases ij : i<j
  · exact False.elim ((g.legal.2 i ij).2 ((h.after t st).trans (ib.trans jb.symm)))
  omega

def Earlier (rev : Bool) (s t : Nat) := if rev then t<s else s<t
private def Flies (rev : Bool) (c : Board n p) (ms : List (Move n p)) (i : Fin n)
    (a b : Fin p) (s : Nat) :=
  if rev then Arrow c ms i b a s else Arrow c ms i a b s

variable {rev : Bool}

private theorem choose_dir (rev : Bool) (m : Mark c ms a b s) :
    (∃ i, Flies rev c ms i a b s) ∨ (∃ i, Flies rev c ms i b a s) := by
  cases rev
  · exact m
  · exact m.swap

private theorem order_from (l : Flies rev c ms i a b s) (r : Flies rev c ms j a x t)
    (st : Earlier rev s t) : i<j := by
  cases rev
  · exact from_same l r st
  · exact to_same r l st

private theorem order_to (l : Flies rev c ms i a b s) (r : Flies rev c ms j x b t)
    (st : Earlier rev s t) : j<i := by
  cases rev
  · exact to_same l r st
  · exact from_same r l st

private theorem no_turn (l : Flies rev c ms i a b s) (r : Flies rev c ms j b x t)
    (st : Earlier rev s t) : False := by
  cases rev
  · change s < t at st
    change Arrow c ms i a b s at l
    change Arrow c ms j b x t at r
    have := departure_before_arrival l.2.1 r.2.1 (l.2.2.2.trans r.2.2.1.symm)
    omega
  · change t < s at st
    change Arrow c ms i b a s at l
    change Arrow c ms j x b t at r
    have := departure_before_arrival r.2.1 l.2.1 (r.2.2.2.trans l.2.2.1.symm)
    omega

private theorem alternating (h : Flies false c ms i a y s)
    (bx : Mark c ms b x t) (ax : Mark c ms a x u) (by' : Mark c ms b y v)
    (su : s<u) (sv : s<v) (tu : t<u) (tv : t<v) : False := by
  obtain ⟨l,g⟩ := (choose_dir false by').resolve_right
    (fun ⟨_,e⟩ => no_turn h e sv)
  obtain ⟨r,f⟩ := (choose_dir false bx).resolve_right
    (fun ⟨_,e⟩ => no_turn e g tv)
  obtain ⟨w,z⟩ := (choose_dir false ax).resolve_right
    (fun ⟨_,e⟩ => no_turn f e tu)
  have := order_from h z su
  have := order_to h g sv
  have := order_to f z tu
  have := order_from f g tv
  omega

/-- In a cycle of four one-move pairs the two opposite edges cannot
both come before the other two. No fifth one-move pair is needed. -/
theorem four_cycle (ay : Mark c ms a y s) (bx : Mark c ms b x t)
    (ax : Mark c ms a x u) (by' : Mark c ms b y v)
    (su : s<u) (sv : s<v) (tu : t<u) (tv : t<v) : False := by
  rcases choose_dir false ay with ⟨_,h⟩ | ⟨_,h⟩
  · exact alternating h bx ax by' su sv tu tv
  · exact alternating h bx.swap by'.swap ax.swap sv su tv tu

private theorem cycle {k : Nat}
    (ab : Flies rev c ms i a b k) (ay : Mark c ms a y s) (bx : Mark c ms b x t)
    (ax : Mark c ms a x u) (by' : Mark c ms b y v)
    (sk : Earlier rev s k) (su : Earlier rev s u) (sv : Earlier rev s v)
    (tu : Earlier rev t u) (tv : Earlier rev t v) : False := by
  obtain ⟨j,h⟩ := (choose_dir rev ay).resolve_right
    (fun ⟨_,e⟩ => no_turn e ab sk)
  obtain ⟨l,g⟩ := (choose_dir rev by').resolve_right
    (fun ⟨_,e⟩ => no_turn h e sv)
  obtain ⟨r,f⟩ := (choose_dir rev bx).resolve_right
    (fun ⟨_,e⟩ => no_turn e g tv)
  obtain ⟨w,z⟩ := (choose_dir rev ax).resolve_right
    (fun ⟨_,e⟩ => no_turn f e tu)
  have := order_from h z su
  have := order_to h g sv
  have := order_to f z tu
  have := order_from f g tv
  omega

/-- Two disjoint earlier edges and the two crossed later edges
cannot occur with a third later edge joining their two sources.
The direction of the joining edge determines which sources to use. -/
theorem forbidden (rev : Bool) {k : Nat}
    (ab : Mark c ms a b k) (ay : Mark c ms a y s) (bx : Mark c ms b x t)
    (ax : Mark c ms a x u) (by' : Mark c ms b y v)
    (sk : Earlier rev s k) (tk : Earlier rev t k)
    (su : Earlier rev s u) (sv : Earlier rev s v)
    (tu : Earlier rev t u) (tv : Earlier rev t v) : False := by
  rcases choose_dir rev ab with ⟨_,h⟩ | ⟨_,h⟩
  · exact cycle h ay bx ax by' sk su sv tu tv
  · exact cycle h bx ay by' ax tk tv tu sv su

structure Clock (c : Board n p) (ms : List (Move n p)) where
  time : Fin p → Fin p → Nat
  symm : ∀ a b, time a b = time b a
  mark : ∀ a b, Paired c ms a b → Mark c ms a b (time a b)

noncomputable def clock (c : Board n p) (ms : List (Move n p)) : Clock c ms := by
  classical
  let f (a b : Fin p) := if h : Paired c ms a b then h.choose else 0
  have valid (a b : Fin p) (h : Paired c ms a b) : Mark c ms a b (f a b) := by
    simpa [f,h] using h.choose_spec
  refine ⟨fun a b => if a < b then f a b else f b a,?_,?_⟩
  · intro a b
    rcases (show a<b ∨ a=b ∨ b<a by omega) with h | h | h
    · simp [h,show ¬b<a by omega]
    · subst b; rfl
    · simp [h,show ¬a<b by omega]
  · intro a b h
    dsimp only
    split
    · exact valid _ _ h
    · obtain ⟨t,m⟩ := h
      exact (valid b a ⟨t,m.swap⟩).swap

private theorem stage (leg : LegalPath c ms) (d : Fin n) (k : Nat)
    (room : k ≤ movesOf [d] ms) : ∃ t, spent ms d t=k := by
  by_cases h : k < movesOf [d] ms
  · obtain ⟨t,_,_,e,_⟩ := event_at c ms leg d k h
    exact ⟨t,e⟩
  exact ⟨ms.length,by simp [spent]; omega⟩

theorem visit (leg : LegalPath c ms) (ha : a ∈ itinerary d c ms) :
    ∃ t, pos c ms t d=a := by
  obtain ⟨k,hk,atA⟩ := List.mem_iff_getElem.mp ha
  have eq := List.getElem?_eq_getElem hk
  rw [atA] at eq
  rw [itinerary_length] at hk
  obtain ⟨t,ht⟩ := stage leg d k (by omega)
  have h := look c ms d t
  rw [ht,eq] at h
  exact ⟨t,(Option.some.inj h).symm⟩

theorem earlier (c : Board n p) (d : Fin n)
    (h : spent ms d s < spent ms d t) : s<t := by
  by_cases e : t≤s
  · have := (monotone_time c ms d e).1
    omega
  omega

def Tagged (T : Clock c ms) (d : Fin n) :=
  ∃ a b x, a≠b ∧ a≠x ∧ b≠x ∧ T.time b x < T.time a x ∧ T.time a x < T.time a b ∧
    Hit c ms d a b x (T.time a x)

private theorem three (T : Clock c ms) (leg : LegalPath c ms)
    (many : 2 ≤ movesOf [d] ms) (cov : Covered c ms d)
    (ha : a ∈ itinerary d c ms) (hb : b ∈ itinerary d c ms)
    (hx : x ∈ itinerary d c ms) (ab : a ≠ b)
    (inside : ∀ v ∈ itinerary d c ms, v=a ∨ v=b ∨ v=x) : Tagged T d := by
  have atPeg (t : Nat) : pos c ms t d=a ∨ pos c ms t d=b ∨ pos c ms t d=x :=
    inside _ (List.mem_of_getElem? (look c ms d t))
  have mab := T.mark _ _ (cov a ha b hb ab)
  have off := mab.clear leg many (visit leg ha) (visit leg hb)
  have atX := ((atPeg _).resolve_left off.1).resolve_left off.2
  have ax : a≠x := fun e => off.1 (atX.trans e.symm)
  have bx : b≠x := fun e => off.2 (atX.trans e.symm)
  have mbx := T.mark _ _ (cov b hb x hx bx)
  have max' := T.mark _ _ (cov a ha x hx ax)
  have f := mbx.clear leg many (visit leg hb) (visit leg hx)
  have g := max'.clear leg many (visit leg ha) (visit leg hx)
  have atA := (atPeg _).resolve_right (fun e => f.2 (e.resolve_left f.1))
  have atB := ((atPeg _).resolve_left g.1).resolve_right g.2
  have := mbx.swap.diff max'.swap ab.symm
  have := max'.diff mab bx.symm
  have := mbx.diff mab.swap ax.symm
  have perm : ∀ u v w : Fin p, u≠v → u≠w → v≠w →
      pos c ms (T.time v w) d=u → pos c ms (T.time u w) d=v →
      pos c ms (T.time u v) d=w →
      T.time v w < T.time u w → T.time u w < T.time u v → Tagged T d := by
    intro u v w uv uw vw hu hv hw lt gt
    exact ⟨u,v,w,uv,uw,vw,lt,gt,hv,⟨_,Nat.le_of_lt lt,hu⟩,⟨_,Nat.le_of_lt gt,hw⟩⟩
  have := T.symm a b
  have := T.symm a x
  have := T.symm b x
  have atA' := atA
  have atB' := atB
  have atX' := atX
  rw [T.symm] at atA' atB' atX'
  rcases (show (T.time b x < T.time a x ∧ T.time a x < T.time a b) ∨
      (T.time b x < T.time a b ∧ T.time a b < T.time a x) ∨
      (T.time a x < T.time b x ∧ T.time b x < T.time a b) ∨
      (T.time a x < T.time a b ∧ T.time a b < T.time b x) ∨
      (T.time a b < T.time b x ∧ T.time b x < T.time a x) ∨
      (T.time a b < T.time a x ∧ T.time a x < T.time b x) by omega)
    with h|h|h|h|h|h
  · exact perm a b x ab ax bx atA atB atX h.1 h.2
  · exact perm a x b ax ab bx.symm atA' atX atB (by omega) h.2
  · exact perm b a x ab.symm bx ax atB atA atX' h.1 (by omega)
  · exact perm b x a bx ab.symm ax.symm atB' atX' atA (by omega) (by omega)
  · exact perm x a b ax.symm bx.symm ab atX atA' atB' (by omega) (by omega)
  · exact perm x b a bx.symm ax.symm ab.symm atX' atB' atA' (by omega) (by omega)

set_option maxHeartbeats 900000 in
private theorem four (T : Clock c ms) (leg : LegalPath c ms)
    (cov : Covered c ms d) (word : itinerary d c ms=[a,b,x,y])
    (ab : a≠b) (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y) (xy : x≠y) :
    Tagged T d := by
  have count := itinerary_length d c ms
  rw [word] at count
  have size : movesOf [d] ms=3 := by simp at count; omega
  have ha : a∈itinerary d c ms := by simp [word]
  have hb : b∈itinerary d c ms := by simp [word]
  have hx : x∈itinerary d c ms := by simp [word]
  have hy : y∈itinerary d c ms := by simp [word]
  have mab := T.mark _ _ (cov _ ha _ hb ab)
  have mac := T.mark _ _ (cov _ ha _ hx ax)
  have mad := T.mark _ _ (cov _ ha _ hy ay)
  have mbc := T.mark _ _ (cov _ hb _ hx bx)
  have mbd := T.mark _ _ (cov _ hb _ hy by')
  have mcd := T.mark _ _ (cov _ hx _ hy xy)
  have p0 (t : Nat) (h : spent ms d t=0) : pos c ms t d=a := by
    have r := look c ms d t; rw [word,h] at r; exact (Option.some.inj r).symm
  have p1 (t : Nat) (h : spent ms d t=1) : pos c ms t d=b := by
    have r := look c ms d t; rw [word,h] at r; exact (Option.some.inj r).symm
  have p2 (t : Nat) (h : spent ms d t=2) : pos c ms t d=x := by
    have r := look c ms d t; rw [word,h] at r; exact (Option.some.inj r).symm
  have p3 (t : Nat) (h : spent ms d t=3) : pos c ms t d=y := by
    have r := look c ms d t; rw [word,h] at r; exact (Option.some.inj r).symm
  obtain ⟨s0,h0⟩ := stage leg d 0 (by omega)
  obtain ⟨s1,h1⟩ := stage leg d 1 (by omega)
  obtain ⟨s2,h2⟩ := stage leg d 2 (by omega)
  obtain ⟨s3,h3⟩ := stage leg d 3 (by omega)
  have avoid {u v : Fin p} {t k l : Nat} (m : Mark c ms u v t)
      (pu : ∀ r, spent ms d r=k → pos c ms r d=u)
      (pv : ∀ r, spent ms d r=l → pos c ms r d=v)
      (ku : ∃ r, spent ms d r=k) (lv : ∃ r, spent ms d r=l) :
      spent ms d t≤3 ∧ spent ms d t≠k ∧ spent ms d t≠l := by
    obtain ⟨r,rk⟩ := ku
    obtain ⟨w,wl⟩ := lv
    have off := m.clear leg (d:=d) (by omega) ⟨r,pu _ rk⟩ ⟨w,pv _ wl⟩
    exact ⟨size ▸ spent_le ms d t,fun e => off.1 (pu t e),fun e => off.2 (pv t e)⟩
  have := avoid mab p0 p1 ⟨_,h0⟩ ⟨_,h1⟩
  have := avoid mac p0 p2 ⟨_,h0⟩ ⟨_,h2⟩
  have := avoid mad p0 p3 ⟨_,h0⟩ ⟨_,h3⟩
  have := avoid mbc p1 p2 ⟨_,h1⟩ ⟨_,h2⟩
  have := avoid mbd p1 p3 ⟨_,h1⟩ ⟨_,h3⟩
  have := avoid mcd p2 p3 ⟨_,h2⟩ ⟨_,h3⟩
  have step {s t : Nat} (h : spent ms d s < spent ms d t) : s≤t :=
    Nat.le_of_lt (earlier (ms:=ms) c d h)
  have abd (e : spent ms d (T.time a y)=1) (g : spent ms d (T.time b y)=0) :
      Tagged T d :=
    ⟨a,b,y,ab,ay,by',earlier (ms:=ms) c d (by omega),earlier (ms:=ms) c d (by omega),p1 _ e,
      ⟨s0,step (by omega),p0 _ h0⟩,⟨s3,step (by omega),p3 _ h3⟩⟩
  have acd (e : spent ms d (T.time a y)=2) (g : spent ms d (T.time a x)=3) :
      Tagged T d :=
    ⟨a,x,y,ax,ay,xy,earlier (ms:=ms) c d (by omega),earlier (ms:=ms) c d (by omega),p2 _ e,
      ⟨s0,step (by omega),p0 _ h0⟩,⟨s3,step (by omega),p3 _ h3⟩⟩
  by_cases left : spent ms d (T.time b x)=0
  · by_cases e : spent ms d (T.time a x)=1
    · exact ⟨a,b,x,ab,ax,bx,earlier (ms:=ms) c d (by omega),earlier (ms:=ms) c d (by omega),p1 _ e,
        ⟨s0,step (by omega),p0 _ h0⟩,⟨s2,step (by omega),p2 _ h2⟩⟩
    by_cases f : spent ms d (T.time a y)=2
    · exact acd f (by omega)
    by_cases g : spent ms d (T.time b y)=0
    · exact abd (by omega) g
    exfalso
    apply forbidden false mab mad mbc mac mbd <;>
      simp only [Earlier,Bool.false_eq_true,if_false] <;> apply earlier (ms:=ms) c d <;> omega
  · by_cases e : spent ms d (T.time b y)=2
    · exact ⟨b,x,y,bx,by',xy,earlier (ms:=ms) c d (by omega),earlier (ms:=ms) c d (by omega),p2 _ e,
        ⟨s1,step (by omega),p1 _ h1⟩,⟨s3,step (by omega),p3 _ h3⟩⟩
    by_cases f : spent ms d (T.time a y)=1
    · exact abd f (by omega)
    by_cases g : spent ms d (T.time a x)=3
    · exact acd (by omega) g
    exfalso
    apply forbidden true mcd.swap mad.swap mbc.swap mbd.swap mac.swap <;>
      simp only [Earlier,if_true] <;> apply earlier (ms:=ms) c d <;> omega

theorem tagged (T : Clock c ms) (leg : LegalPath c ms)
    (many : 2 ≤ movesOf [d] ms) (few : movesOf [d] ms ≤ 3)
    (cov : Covered c ms d) : Tagged T d := by
  have len := itinerary_length d c ms
  match word : itinerary d c ms with
  | [] | [_] | [_,_] | _::_::_::_::_::_ =>
    rw [word] at len; simp only [List.length_cons,List.length_nil] at len; omega
  | [a,b,x] =>
    obtain ⟨_,_,ev⟩ := witnessed leg d 0 (by omega) (a:=a) (b:=b)
      (show (itinerary d c ms)[0]?=some a by rw [word]; rfl)
      (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
    have ab : a≠b := ev.source ▸ ev.allowed.1
    exact three T leg many cov (x:=x) (by simp [word]) (by simp [word])
      (by simp [word]) ab (by simp [word])
  | [a,b,x,y] =>
    rw [word] at len
    simp only [List.length_cons,List.length_nil] at len
    obtain ⟨_,_,e⟩ := witnessed leg d 0 (by omega) (a:=a) (b:=b)
      (show (itinerary d c ms)[0]?=some a by rw [word]; rfl)
      (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
    obtain ⟨_,_,f⟩ := witnessed leg d 1 (by omega) (a:=b) (b:=x)
      (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
      (show (itinerary d c ms)[2]?=some x by rw [word]; rfl)
    obtain ⟨_,_,g⟩ := witnessed leg d 2 (by omega) (a:=x) (b:=y)
      (show (itinerary d c ms)[2]?=some x by rw [word]; rfl)
      (show (itinerary d c ms)[3]?=some y by rw [word]; rfl)
    have ab : a≠b := e.source ▸ e.allowed.1
    have bx : b≠x := f.source ▸ f.allowed.1
    have xy : x≠y := g.source ▸ g.allowed.1
    by_cases ax : a=x
    · subst x
      apply three T leg many cov (x:=y) _ _ _ ab
      all_goals simp [word]; try grind
    by_cases ay : a=y
    · subst y
      apply three T leg many cov (x:=x) _ _ _ ab
      all_goals simp [word]; try grind
    by_cases by' : b=y
    · subst y
      apply three T leg many cov (x:=x) _ _ _ ab
      all_goals simp [word]; try grind
    exact four T leg cov word ab ax ay bx by' xy

def Slot (T : Clock c ms) (d : Fin n) (S : List (Fin p)) :=
  ∃ a b x, a≠b ∧ a≠x ∧ b≠x ∧ T.time b x < T.time a x ∧ T.time a x < T.time a b ∧
    Hit c ms d a b x (T.time a x) ∧ ∀ v, v∈S ↔ v=a ∨ v=b ∨ v=x

theorem Tagged.slot {T : Clock c ms} (tag : Tagged T d) :
    ∃ S ∈ labels p 3, Slot T d S := by
  obtain ⟨a,b,x,ab,ax,bx,lt,gt,h⟩ := tag
  obtain ⟨S,mem,_,eq⟩ := get_label [a,b,x] (by simp [ab,ax,bx])
  exact ⟨S,mem,a,b,x,ab,ax,bx,lt,gt,h,by simpa using eq⟩

theorem slot_unique {T : Clock c ms} {S : List (Fin p)} (leg : LegalPath c ms)
    (ci : movesOf [i] ms ≤ 3) (cj : movesOf [j] ms ≤ 3)
    (l : Slot T i S) (r : Slot T j S) : i=j := by
  obtain ⟨a,b,x,ab,ax,bx,lt,gt,h,mem⟩ := l
  obtain ⟨u,v,w,uv,uw,vw,lt',gt',g,mem'⟩ := r
  have hu := (mem _).mp ((mem' u).mpr (.inl rfl))
  have hv := (mem _).mp ((mem' v).mpr (.inr (.inl rfl)))
  have hw := (mem _).mp ((mem' w).mpr (.inr (.inr rfl)))
  have := T.symm a b
  have := T.symm a x
  have := T.symm b x
  rcases hu with ha|ha|ha <;> rcases hv with hb|hb|hb <;> rcases hw with hx|hx|hx <;>
    subst u v w <;> first | exact hit_unique leg ab bx h g ci cj | omega

def Intact (c : Board n p) (ms : List (Move n p)) (S : List (Fin p)) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Paired c ms a b

noncomputable def triangles (c : Board n p) (ms : List (Move n p)) : List (List (Fin p)) := by
  classical
  exact (labels p 3).filter (fun S => decide (Intact c ms S))

theorem Slot.intact {T : Clock c ms} {S : List (Fin p)} (slot : Slot T d S)
    (cov : Covered c ms d) : Intact c ms S := by
  obtain ⟨a,b,x,_,_,_,_,_,⟨mid,⟨s,_,first⟩,⟨u,_,last⟩⟩,mem⟩ := slot
  have inside (v : Fin p) (hv : v∈S) : v∈itinerary d c ms := by
    rcases (mem v).mp hv with rfl|rfl|rfl
    · exact first ▸ List.mem_of_getElem? (look c ms d s)
    · exact mid ▸ List.mem_of_getElem? (look c ms d _)
    · exact last ▸ List.mem_of_getElem? (look c ms d u)
  exact fun a ha b hb => cov a (inside a ha) b (inside b hb)

/-- The count is local to the graph of one-move pairs. Other disks,
including disks with more than three moves, may be present. -/
theorem triangle_bound (leg : LegalPath c ms) (ds : List (Fin n))
    (sorted : ds.Pairwise (· < ·))
    (budget : ∀ d ∈ ds, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ Covered c ms d) :
    ds.length ≤ (triangles c ms).length := by
  classical
  let T := clock c ms
  have existsLabel (d : Fin n) (mem : d∈ds) : ∃ S ∈ labels p 3, Slot T d S :=
    (tagged T leg (budget d mem).1 (budget d mem).2.1 (budget d mem).2.2).slot
  let label (d : Fin n) := if h : d∈ds then (existsLabel d h).choose else []
  have cert (d : Fin n) (mem : d∈ds) : label d ∈ labels p 3 ∧ Slot T d (label d) := by
    simpa [label,mem] using (existsLabel d mem).choose_spec
  have nd : (ds.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sorted
    intro i d hi hd lt eq
    have left := (cert i hi).2
    rw [eq] at left
    exact Fin.ne_of_lt lt (slot_unique leg (budget i hi).2.1 (budget d hd).2.1 left (cert d hd).2)
  have seen := Grosu.distinct_count _ (triangles c ms) nd (by
    intro S mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨(cert d hd).1,
      decide_eq_true ((cert d hd).2.intact (budget d hd).2.2)⟩)
  simpa using seen

theorem capacity (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (budget : ∀ d ∈ ds, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ Covered c ms d) :
    ds.length + tri p ≤ tet p := by
  have seen := triangle_bound leg ds sorted budget
  have upper : (triangles c ms).length ≤ (labels (p+1) 3).length := List.length_filter_le ..
  obtain ⟨_,size2,size3⟩ := choice_lengths (List.finRange (p+1))
  simp only [List.length_finRange,tet,tri_succ] at size2 size3
  unfold labels at upper
  omega

private theorem prices (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (vis : ∀ d ∈ ds, 0 < movesOf [d] ms) :
    let one := (ds.filter (fun d => decide (movesOf [d] ms=1))).length
    let mid := (ds.filter (fun d => decide (2≤movesOf [d] ms ∧ movesOf [d] ms≤3))).length
    (ds.filter (fun d => decide (movesOf [d] ms≤3))).length = one+mid ∧
    4*ds.length ≤ movesOf ds ms + 3*one + 2*mid := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have one := vis d List.mem_cons_self
    have rest := ih (List.nodup_cons.mp nd).2 (fun i h => vis i (List.mem_cons_of_mem _ h))
    simp at rest
    rw [movesOf_cons ms d ds nd]
    by_cases single : movesOf [d] ms=1
    · simp [List.filter_cons,single]; all_goals omega
    have two : 2≤movesOf [d] ms := by omega
    by_cases cheap : movesOf [d] ms≤3 <;>
      simp [List.filter_cons,single,two,cheap] <;> omega

/-- It suffices to have one-move representatives on the pairs within
each short itinerary. The path may use other pairs without representatives. -/
theorem bounds (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (all : ∀ d, Visits ms d)
    (cov : ∀ d, 2 ≤ movesOf [d] ms → movesOf [d] ms ≤ 3 → Covered c ms d) :
    ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤3))).length ≤ tet p ∧
    4*n ≤ ms.length + 2*tet p + tri p := by
  let ds := List.finRange n
  have vis (d : Fin n) : 0 < movesOf [d] ms := by
    obtain ⟨m,hm,eq⟩ := all d
    exact List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  let mid := fun d : Fin n => decide (2≤movesOf [d] ms ∧ movesOf [d] ms≤3)
  have cap := capacity p c ms leg (ds.filter mid) ((Grosu.ranks_sorted n).filter mid) (by
    intro d hd
    have h : 2≤movesOf [d] ms ∧ movesOf [d] ms≤3 :=
      of_decide_eq_true (List.mem_filter.mp hd).2
    exact ⟨h.1,h.2,cov d h.1 h.2⟩)
  have singles := Grosu.singles_count n p c ms leg all
  have price := prices ms ds ((Grosu.ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => vis d)
  have count : movesOf ds ms ≤ ms.length := List.countP_le_length
  simp only [ds,mid,List.length_finRange] at price count cap
  constructor <;> omega

theorem full_bounds (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (all : ∀ d, Visits ms d) (full : Full c ms) :
    ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤3))).length ≤ tet p ∧
    4*n ≤ ms.length + 2*tet p + tri p :=
  bounds p c ms leg all (fun _ _ _ a _ b _ => full a b)

/-- A path violating either bound must actually visit an unmarked pair
within the itinerary of one disk that moves two or three times. -/
theorem obstruction (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (all : ∀ d, Visits ms d)
    (short : tet p < ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤3))).length ∨
      ms.length + 2*tet p + tri p < 4*n) :
    ∃ d, 2 ≤ movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧
      ∃ a ∈ itinerary d c ms, ∃ b ∈ itinerary d c ms, a≠b ∧ ¬Paired c ms a b := by
  apply Classical.byContradiction
  intro none
  have cov : ∀ d, 2 ≤ movesOf [d] ms → movesOf [d] ms ≤ 3 → Covered c ms d := by
    intro d lo hi a ha b hb ne
    exact Classical.byContradiction (fun h => none ⟨d,lo,hi,a,ha,b,hb,ne,h⟩)
  have := bounds p c ms leg all cov
  omega

end Hanoi.ShortTrips.Middle
