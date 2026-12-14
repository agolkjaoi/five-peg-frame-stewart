import HanoiMiddleTriple

/-! The three-move capacity with arbitrary omissions among the singles.
Only a disk visiting four different pegs can need a further argument. -/
namespace Hanoi.ShortTrips.Middle
open Essential FrameLevels IntervalBound

variable {n p : Nat} {c : Board n p} {ms : List (Move n p)}
    {i d : Fin n} {s t u v w : Nat} {a b x y : Fin p}

/-- A disk has an available pair if it is the largest user of that pair. -/
def HasPair (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  ∃ S ∈ labels p 2, S.length=2 ∧ Owner c ms d S

theorem witness (none : ¬HasPair c ms d) (ev : Event c ms d t a b) :
    ∃ s, ∀ i : Fin n, i ≤ d → pos c ms s i ≠ a ∧ pos c ms s i ≠ b := by
  have ab : a ≠ b := ev.source ▸ ev.allowed.1
  obtain ⟨S,mem,size,members⟩ := pair_label ab
  have use : Uses c ms d S := ⟨t,a,b,ev,(members a).mpr (.inl rfl),(members b).mpr (.inr rfl)⟩
  have existsBig : ∃ u : Fin n, d < u ∧ Uses c ms u S := by
    apply Classical.byContradiction
    intro no
    exact none ⟨S,mem,size,use,fun u lt h => no ⟨u,lt,h⟩⟩
  obtain ⟨u,lt,big⟩ := existsBig
  obtain ⟨s,clear⟩ := pair_clear members big
  exact ⟨s,fun i small => clear i (Nat.lt_of_le_of_lt small lt)⟩

private def OnThree (c : Board n p) (ms : List (Move n p)) (d : Fin n)
    (a b x : Fin p) := ∀ t, pos c ms t d=a ∨ pos c ms t d=b ∨ pos c ms t d=x

private theorem forced (ev : Event c ms d t a b) (lt : i<d)
    (ins : OnThree c ms i a b x) : pos c ms t i=x := by
  have clear := ev.allowed.2 i lt
  change pos c ms t i ≠ pos c ms t d ∧ pos c ms t i ≠ b at clear
  rw [ev.source] at clear
  exact ((ins t).resolve_left clear.1).resolve_left clear.2

private theorem OnThree.rot (h : OnThree c ms d a b x) : OnThree c ms d b x a := by
  intro t
  rcases h t with e|e|e <;> simp [e]

private theorem alternate (few : movesOf [i] ms ≤ 3)
    (ab : a≠b) (ax : a≠x) (bx : b≠x)
    (st : s≤t) (tu : t≤u) (uv : u≤v)
    (hs : pos c ms s i=a) (ht : pos c ms t i=x)
    (hu : pos c ms u i=a) (hv : pos c ms v i=x)
    (atB : ∃ w, pos c ms w i=b) : False := by
  have := (monotone_time c ms i st).2 (by rwa [hs,ht])
  have := (monotone_time c ms i tu).2 (by rw [ht,hu]; exact ax.symm)
  have := (monotone_time c ms i uv).2 (by rwa [hu,hv])
  have := spent_le ms i v
  obtain ⟨w,hw⟩ := atB
  have := spent_le ms i w
  have diff (r : Nat) (ne : pos c ms r i ≠ b) : spent ms i w ≠ spent ms i r := by
    intro e
    have eq := look c ms i w
    rw [e,look,hw] at eq
    exact ne (Option.some.inj eq)
  have := diff s (by rwa [hs])
  have := diff t (by rw [ht]; exact bx.symm)
  have := diff u (by rwa [hu])
  have := diff v (by rw [hv]; exact bx.symm)
  omega

private theorem open_trip (none : ¬HasPair c ms d) (lt : i<d)
    (few : movesOf [i] ms ≤ 3) (ax : a≠x) (ins : OnThree c ms i a b x)
    (atB : ∃ w, pos c ms w i=b) (e : Event c ms d t a b) (f : Event c ms d u b x)
    (tu : t ≤ u)
    (early : ∀ r, pos c ms r d≠b → pos c ms r d≠x → r≤t)
    (late : ∀ r, pos c ms r d≠a → pos c ms r d≠b → u≤r) : False := by
  obtain ⟨s,hs⟩ := witness none f
  obtain ⟨v,hv⟩ := witness none e
  have ab : a ≠ b := e.source ▸ e.allowed.1
  have bx : b ≠ x := f.source ▸ f.allowed.1
  have st := early s (hs d (Nat.le_refl _)).1 (hs d (Nat.le_refl _)).2
  have uv := late v (hv d (Nat.le_refl _)).1 (hv d (Nat.le_refl _)).2
  have before := hs i (Nat.le_of_lt lt)
  have after := hv i (Nat.le_of_lt lt)
  exact alternate few ab ax bx st tu uv
    (((ins.rot s).resolve_left before.1).resolve_left before.2) (forced e lt ins)
    (forced f lt ins.rot) (((ins v).resolve_left after.1).resolve_left after.2) atB

private theorem position_cases (word : itinerary d c ms=[a,b,x,y]) (r : Nat) :
    (spent ms d r=0 ∧ pos c ms r d=a) ∨ (spent ms d r=1 ∧ pos c ms r d=b) ∨
    (spent ms d r=2 ∧ pos c ms r d=x) ∨ (spent ms d r=3 ∧ pos c ms r d=y) := by
  have len := itinerary_length d c ms
  rw [word] at len
  simp only [List.length_cons,List.length_nil] at len
  have := spent_le ms d r
  have h := look c ms d r
  rcases (show spent ms d r=0 ∨ spent ms d r=1 ∨ spent ms d r=2 ∨ spent ms d r=3 by omega)
    with e|e|e|e <;> simp [word,e] at h <;> simp [e,h]

private theorem schedule (leg : LegalPath c ms) (word : itinerary d c ms=[a,b,x,y]) :
    ∃ t u v, spent ms d t=0 ∧ spent ms d u=1 ∧ spent ms d v=2 ∧
      Event c ms d t a b ∧ Event c ms d u b x ∧ Event c ms d v x y := by
  have len := itinerary_length d c ms
  rw [word] at len
  simp only [List.length_cons,List.length_nil] at len
  obtain ⟨t,ht,e⟩ := witnessed leg d 0 (by omega) (a:=a) (b:=b)
    (show (itinerary d c ms)[0]?=some a by rw [word]; rfl)
    (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
  obtain ⟨u,hu,f⟩ := witnessed leg d 1 (by omega) (a:=b) (b:=x)
    (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
    (show (itinerary d c ms)[2]?=some x by rw [word]; rfl)
  obtain ⟨v,hv,g⟩ := witnessed leg d 2 (by omega) (a:=x) (b:=y)
    (show (itinerary d c ms)[2]?=some x by rw [word]; rfl)
    (show (itinerary d c ms)[3]?=some y by rw [word]; rfl)
  exact ⟨t,u,v,ht,hu,hv,e,f,g⟩

private theorem closed_trip (leg : LegalPath c ms) (none : ¬HasPair c ms d) (lt : i<d)
    (few : movesOf [i] ms ≤ 3) (ins : OnThree c ms i a b x)
    (word : itinerary d c ms=[a,b,x,a]) : False := by
  obtain ⟨t,u,v,ht,hu,hv,e,f,g⟩ := schedule leg word
  have ab : a≠b := e.source ▸ e.allowed.1
  have bx : b≠x := f.source ▸ f.allowed.1
  have xa : x≠a := g.source ▸ g.allowed.1
  obtain ⟨s,hs⟩ := witness none g
  obtain ⟨w,hw⟩ := witness none e
  have ss : spent ms d s=1 := by
    have off := hs d (Nat.le_refl _)
    rcases position_cases word s with h|h|h|h <;>
      first | exact h.1 | exact False.elim (off.1 h.2) | exact False.elim (off.2 h.2)
  have ww : spent ms d w=2 := by
    have off := hw d (Nat.le_refl _)
    rcases position_cases word w with h|h|h|h <;>
      first | exact h.1 | exact False.elim (off.1 h.2) | exact False.elim (off.2 h.2)
  have ts : t≤s := by
    by_cases st : s≤t
    · have := (monotone_time c ms d st).1; omega
    omega
  have su : s≤u := by
    by_cases us : u<s
    · have := (monotone_time c ms d (show u+1≤s by omega)).1
      have := f.cost
      omega
    omega
  have uw : u≤w := Nat.le_of_lt (earlier (ms:=ms) c d (by omega))
  have wv : w≤v := by
    by_cases vw : v<w
    · have := (monotone_time c ms d (show v+1≤w by omega)).1
      have := g.cost
      omega
    omega
  have l := hs i (Nat.le_of_lt lt)
  have r := hw i (Nat.le_of_lt lt)
  have ct := forced e lt ins
  have bs := ((ins.rot.rot s).resolve_left l.1).resolve_left l.2
  have au := forced f lt ins.rot
  have cw := ((ins w).resolve_left r.1).resolve_left r.2
  have bv := forced g lt ins.rot.rot
  have := (monotone_time c ms i ts).2 (by rw [ct,bs]; exact bx.symm)
  have := (monotone_time c ms i su).2 (by rw [bs,au]; exact ab.symm)
  have := (monotone_time c ms i uw).2 (by rw [au,cw]; exact xa.symm)
  have := (monotone_time c ms i wv).2 (by rw [cw,bv]; exact bx.symm)
  have := spent_le ms i v
  omega

private theorem too_late (ev : Event c ms d t a b)
    (small : spent ms d s ≤ spent ms d t) : s ≤ t := by
  by_cases late : t<s
  · have := (monotone_time c ms d (show t+1≤s by omega)).1
    have := ev.cost; omega
  omega

private theorem before (c : Board n p) (d : Fin n) (ms : List (Move n p))
    (h : spent ms d s < spent ms d t) : s≤t := Nat.le_of_lt (earlier c d h)

private def ExactSupport (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) :=
  ∀ v, v∈S ↔ v∈itinerary d c ms

private def Exclusive (c : Board n p) (ms : List (Move n p)) (d : Fin n) (S : List (Fin p)) :=
  ExactSupport c ms d S ∧
  ∀ i : Fin n, i<d → movesOf [i] ms ≤ 3 → ExactSupport c ms i S → False

private def Isolated (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  ∃ S ∈ labels p 3, S.length=3 ∧ Exclusive c ms d S

private theorem isolate (leg : LegalPath c ms)
    (ab : a≠b) (ax : a≠x) (bx : b≠x)
    (support : ∀ v, v∈itinerary d c ms ↔ v=a ∨ v=b ∨ v=x)
    (exclude : ∀ i : Fin n, i<d → movesOf [i] ms ≤ 3 →
      OnThree c ms i a b x → (∃ r, pos c ms r i=b) → False) : Isolated c ms d := by
  obtain ⟨S,mem,size,eq⟩ := get_label [a,b,x] (by simp [ab,ax,bx])
  have rep : ∀ v, v∈S ↔ v=a ∨ v=b ∨ v=x := by simpa using eq
  refine ⟨S,mem,size,fun v => (rep v).trans (support v).symm,?_⟩
  intro i lt few same
  apply exclude i lt few
  · intro r
    exact (rep _).mp ((same _).mpr (List.mem_of_getElem? (look c ms i r)))
  · exact visit leg ((same _).mp ((rep b).mpr (.inr (.inl rfl))))

private theorem short_two (leg : LegalPath c ms) (none : ¬HasPair c ms d)
    (word : itinerary d c ms=[a,b,x]) : Isolated c ms d := by
  have len := itinerary_length d c ms
  rw [word] at len
  simp only [List.length_cons,List.length_nil] at len
  obtain ⟨t,ht,e⟩ := witnessed leg d 0 (by omega) (a:=a) (b:=b)
    (show (itinerary d c ms)[0]?=some a by rw [word]; rfl)
    (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
  obtain ⟨u,hu,f⟩ := witnessed leg d 1 (by omega) (a:=b) (b:=x)
    (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
    (show (itinerary d c ms)[2]?=some x by rw [word]; rfl)
  have cases3 (r : Nat) :
      (spent ms d r=0 ∧ pos c ms r d=a) ∨ (spent ms d r=1 ∧ pos c ms r d=b) ∨
      (spent ms d r=2 ∧ pos c ms r d=x) := by
    have := spent_le ms d r
    have h := look c ms d r
    rcases (show spent ms d r=0 ∨ spent ms d r=1 ∨ spent ms d r=2 by omega)
      with z|z|z <;> simp [word,z] at h <;> simp [z,h]
  have ab : a ≠ b := e.source ▸ e.allowed.1
  have bx : b ≠ x := f.source ▸ f.allowed.1
  have ax : a ≠ x := by
    obtain ⟨r,h⟩ := witness none e
    have off := h d (Nat.le_refl _)
    rcases cases3 r with z|z|z
    · exact False.elim (off.1 z.2)
    · exact False.elim (off.2 z.2)
    · exact fun eq => off.1 (z.2.trans eq.symm)
  apply isolate leg ab ax bx (by simp [word])
  intro i lt few ins atB
  apply open_trip none lt few ax ins atB e f (before c d ms (by omega))
  · intro r nb nx
    apply too_late e
    rcases cases3 r with h|h|h
    · omega
    · exact False.elim (nb h.2)
    · exact False.elim (nx h.2)
  · intro r na nb
    apply before c d ms
    rcases cases3 r with h|h|h
    · exact False.elim (na h.2)
    · exact False.elim (nb h.2)
    · omega

private theorem back_end (leg : LegalPath c ms) (none : ¬HasPair c ms d)
    (word : itinerary d c ms=[a,b,x,b]) (ax : a≠x) : Isolated c ms d := by
  obtain ⟨t,u,v,ht,hu,hv,e,f,_⟩ := schedule leg word
  have ab : a ≠ b := e.source ▸ e.allowed.1
  have bx : b ≠ x := f.source ▸ f.allowed.1
  apply isolate leg ab ax bx (by simp [word, or_left_comm, or_assoc, or_comm])
  intro i lt few ins atB
  apply open_trip none lt few ax ins atB e f (before c d ms (by omega))
  · intro r nb nx
    apply too_late e
    rcases position_cases word r with h|h|h|h <;>
      first | exact False.elim (nb h.2) | exact False.elim (nx h.2) | omega
  · intro r na nb
    apply before c d ms
    rcases position_cases word r with h|h|h|h <;>
      first | exact False.elim (na h.2) | exact False.elim (nb h.2) | omega

private theorem back_start (leg : LegalPath c ms) (none : ¬HasPair c ms d)
    (word : itinerary d c ms=[b,a,b,x]) (ax : a≠x) : Isolated c ms d := by
  obtain ⟨t,u,v,ht,hu,hv,_,f,g⟩ := schedule leg word
  have ab : a ≠ b := f.source ▸ f.allowed.1
  have bx : b ≠ x := g.source ▸ g.allowed.1
  apply isolate leg ab ax bx (by simp [word, or_left_comm, or_assoc, or_comm])
  intro i lt few ins atB
  apply open_trip none lt few ax ins atB f g (before c d ms (by omega))
  · intro r nb nx
    apply too_late f
    rcases position_cases word r with h|h|h|h <;>
      first | exact False.elim (nb h.2) | exact False.elim (nx h.2) | omega
  · intro r na nb
    apply before c d ms
    rcases position_cases word r with h|h|h|h <;>
      first | exact False.elim (na h.2) | exact False.elim (nb h.2) | omega

/-! Two one-move pairs can suffice. The disk goes directly from a to b
between their marked times. A visit to x lies before or after that step. -/

private theorem direct (leg : LegalPath c ms) (lt : i<d) (st : s<t)
    (one : spent ms i t=spent ms i s+1)
    (start : pos c ms s i=pos c ms s d) (finish : pos c ms t i=pos c ms t d) : False := by
  let part := (ms.drop s).take (t-s)
  have eq : ms.take t = ms.take s ++ part := by
    conv => lhs; rw [show t=s+(t-s) by omega,List.take_add]
  have l := ((legalPath_append ..).mp
    (show LegalPath c (ms.take t ++ ms.drop t) by simpa using leg)).1
  rw [eq] at l
  have ok := ((legalPath_append ..).mp l).2
  have single : movesOf [i] part=1 := by
    unfold spent at one
    rw [eq,movesOf_append] at one
    omega
  have cut : pos c ms t = run (pos c ms s) part := by unfold pos; rw [eq,run_append]
  apply no_follow ok lt single (Nat.zero_le part.length)
  · simpa [pos] using start.symm
  · rw [cut] at finish
    simpa [pos] using finish.symm

private theorem same_stage (c : Board n p) {s t : Nat} (eq : spent ms d s=spent ms d t) :
    pos c ms s d=pos c ms t d := by
  have h := look c ms d s
  rw [eq,look] at h
  exact (Option.some.inj h).symm

/-- A pair of marked moves that brackets the first or last step of a
three-move disk. Only the two edges incident with x need marks. -/
structure Bracket (T : Clock c ms) (d : Fin n) (a b x : Fin p) : Prop where
  ab : a≠b
  ax : a≠x
  bx : b≠x
  pa : Paired c ms a x
  pb : Paired c ms b x
  first : pos c ms (T.time b x) d=a
  last : pos c ms (T.time a x) d=b
  third : x∈itinerary d c ms
  count : movesOf [d] ms=3
  side : (spent ms d (T.time b x)=0 ∧ spent ms d (T.time a x)=1) ∨
    (spent ms d (T.time b x)=2 ∧ spent ms d (T.time a x)=3)

variable {T : Clock c ms} {S : List (Fin p)}

private theorem Bracket.step (h : Bracket T d a b x) :
    spent ms d (T.time a x)=spent ms d (T.time b x)+1 := by
  rcases h.side with q|q <;> omega

private theorem Bracket.lt (h : Bracket T d a b x) : T.time b x<T.time a x :=
  earlier (ms:=ms) c d (by have := h.step; omega)

private theorem Bracket.off (h : Bracket T d a b x)
    (ha : pos c ms u d≠a) (hb : pos c ms u d≠b) :
    (spent ms d (T.time b x)=0 → T.time a x<u) ∧
    (spent ms d (T.time b x)=2 → u<T.time b x) := by
  have e : spent ms d u≠spent ms d (T.time b x) :=
    fun e => ha ((same_stage c e).trans h.first)
  have f : spent ms d u≠spent ms d (T.time a x) :=
    fun f => hb ((same_stage c f).trans h.last)
  have := spent_le ms d u
  have := h.step
  have := h.count
  constructor <;> intro hh <;> apply earlier (ms:=ms) c d <;> omega

private theorem Bracket.endpoints (h : Bracket T d a b x) (leg : LegalPath c ms) :
    ∃ u, pos c ms u d=x ∧ (spent ms d (T.time b x)=0 → T.time a x<u) ∧
      (spent ms d (T.time b x)=2 → u<T.time b x) := by
  obtain ⟨u,ux⟩ := visit leg h.third
  exact ⟨u,ux,h.off (by rw [ux]; exact h.ax.symm) (by rw [ux]; exact h.bx.symm)⟩

private theorem Bracket.no_exact (h : Bracket T d a b x) (leg : LegalPath c ms)
    (none : ¬ HasPair c ms d) (ci : movesOf [i] ms ≤ 3) (many : 2 ≤ movesOf [i] ms)
    (ne : d≠i) (exact3 : ∀ v, v∈itinerary i c ms ↔ v=a ∨ v=b ∨ v=x) : False := by
  have va := visit leg ((exact3 a).mpr (.inl rfl))
  have vb := visit leg ((exact3 b).mpr (.inr (.inl rfl)))
  have vx := visit leg ((exact3 x).mpr (.inr (.inr rfl)))
  have inside (u : Nat) := (exact3 _).mp (List.mem_of_getElem? (look c ms i u))
  have l := (T.mark _ _ h.pb).clear leg many vb vx
  have r := (T.mark _ _ h.pa).clear leg many va vx
  have ai := (inside _).resolve_right (fun e => l.2 (e.resolve_left l.1))
  have bi := ((inside _).resolve_left r.1).resolve_right r.2
  by_cases lt : d<i
  · exact direct leg lt h.lt h.step (h.first.trans ai.symm) (h.last.trans bi.symm)
  have id : i<d := by omega
  have size := h.count
  have step := h.step
  have room := spent_le ms d (T.time a x)
  obtain ⟨_,_,ev⟩ := witnessed leg d (spent ms d (T.time b x)) (by omega) (a:=a) (b:=b)
    (show (itinerary d c ms)[spent ms d (T.time b x)]?=some a by rw [look,h.first])
    (show (itinerary d c ms)[spent ms d (T.time b x)+1]?=some b by rw [←step,look,h.last])
  obtain ⟨v,off⟩ := witness none ev
  have ods := off d (Nat.le_refl _)
  have oi := off i (Nat.le_of_lt id)
  have vi := ((inside _).resolve_left oi.1).resolve_left oi.2
  obtain ⟨u,ux,uf,ul⟩ := h.endpoints leg
  have side := h.off ods.1 ods.2
  have st := Nat.le_of_lt h.lt
  rcases h.side with early|late
  · exact ne (hit_unique leg h.ab h.bx (i:=d) (j:=i)
      ⟨h.last,⟨_,st,h.first⟩,⟨u,Nat.le_of_lt (uf early.1),ux⟩⟩
      ⟨bi,⟨_,st,ai⟩,⟨v,Nat.le_of_lt (side.1 early.1),vi⟩⟩ (by omega) ci)
  · exact ne (hit_unique leg h.ax.symm h.ab (i:=d) (j:=i)
      ⟨h.first,⟨u,Nat.le_of_lt (ul late.1),ux⟩,⟨_,st,h.last⟩⟩
      ⟨ai,⟨v,Nat.le_of_lt (side.2 late.1),vi⟩,⟨_,st,bi⟩⟩ (by omega) ci)

private def OpenLabel (T : Clock c ms) (d : Fin n) (S : List (Fin p)) :=
  ∃ a b x, Bracket T d a b x ∧ ¬Paired c ms a b ∧
    ∀ v, v∈S ↔ v=a ∨ v=b ∨ v=x

private theorem Paired.flip (h : Paired c ms a b) : Paired c ms b a := by
  obtain ⟨t,m⟩ := h
  exact ⟨t,m.swap⟩

private theorem OpenLabel.notIntact (h : OpenLabel T d S) : ¬Intact c ms S := by
  obtain ⟨a,b,_,g,no,m⟩ := h
  exact fun hc => no (hc _ ((m a).mpr (.inl rfl)) _ ((m b).mpr (.inr (.inl rfl))) g.ab)

private theorem OpenLabel.disjoint (h : OpenLabel T d S) (leg : LegalPath c ms)
    (none : ¬HasPair c ms d) (ci : movesOf [i] ms ≤ 3)
    (many : 2 ≤ movesOf [i] ms) (ne : d≠i) (support : ExactSupport c ms i S) : False := by
  obtain ⟨_,_,_,g,_,mem⟩ := h
  exact g.no_exact leg none ci many ne (fun v => (support v).symm.trans (mem v))

private theorem OpenLabel.unique (l : OpenLabel T i S) (r : OpenLabel T d S)
    (leg : LegalPath c ms) (lt : i<d) : False := by
  obtain ⟨a,b,x,h,no,m⟩ := l
  obtain ⟨u,v,w,g,bad,q⟩ := r
  have ne := g.ab
  have nu := g.ax
  have nv := g.bx
  have hu := (m _).mp ((q u).mpr (.inl rfl))
  have hv := (m _).mp ((q v).mpr (.inr (.inl rfl)))
  have hw := (m _).mp ((q w).mpr (.inr (.inr rfl)))
  have ab := h.ab
  have ax := h.ax
  have bx := h.bx
  have key : (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
    rcases hu with e|e|e <;> rcases hv with f|f|f <;> subst u v <;>
      first | exact False.elim (bad h.pa) | exact False.elim (bad h.pb) | exact False.elim (bad h.pa.flip) | exact False.elim (bad h.pb.flip) | omega
  have wx : w=x := by omega
  subst w
  rcases key with ⟨e,f⟩|⟨e,f⟩ <;> subst u v
  · exact direct leg lt h.lt h.step (h.first.trans g.first.symm) (h.last.trans g.last.symm)
  · exact Nat.lt_asymm h.lt g.lt

private theorem Bracket.complete (h : Bracket T d a b x) (leg : LegalPath c ms)
    (mem : ∀ v, v∈S ↔ v=a ∨ v=b ∨ v=x)
    (ab : Paired c ms a b) : Intact c ms S ∧ Slot T d S := by
  have va : ∃ s, pos c ms s d=a := ⟨_,h.first⟩
  have vb : ∃ s, pos c ms s d=b := ⟨_,h.last⟩
  have size := h.count
  have off := (T.mark _ _ ab).clear leg (d:=d) (by omega) va vb
  have side := h.off off.1 off.2
  obtain ⟨u,ux,uf,ul⟩ := h.endpoints leg
  have st := Nat.le_of_lt h.lt
  constructor
  · intro r hr v hv ne
    rcases (mem r).mp hr with e|e|e <;> rcases (mem v).mp hv with f|f|f <;>
      subst r v <;> first | exact ab | exact ab.flip | exact h.pa | exact h.pa.flip | exact h.pb | exact h.pb.flip | exact False.elim (ne rfl)
  rcases h.side with early|late
  · exact ⟨a,b,x,h.ab,h.ax,h.bx,h.lt,side.1 early.1,
      ⟨h.last,⟨_,st,h.first⟩,⟨u,Nat.le_of_lt (uf early.1),ux⟩⟩,mem⟩
  · refine ⟨x,a,b,h.ax.symm,h.bx.symm,h.ab,?_,?_,?_,?_⟩
    · rw [T.symm x b]; exact side.2 late.1
    · rw [T.symm x b,T.symm x a]; exact h.lt
    · rw [T.symm x b]
      exact ⟨h.first,⟨u,Nat.le_of_lt (ul late.1),ux⟩,⟨_,st,h.last⟩⟩
    · intro v
      rw [mem]
      simp [or_comm,or_assoc,or_left_comm]

/-- The first pair ab and last pair xy need not be marked. -/
theorem bracket_of_four (T : Clock c ms) (leg : LegalPath c ms)
    (word : itinerary d c ms=[a,b,x,y]) (nd : (itinerary d c ms).Nodup)
    (ac : Paired c ms a x) (ad : Paired c ms a y)
    (bc : Paired c ms b x) (bd : Paired c ms b y) :
    ∃ i j k, Bracket T d i j k := by
  have len := itinerary_length d c ms
  rw [word] at len nd
  have size : movesOf [d] ms=3 := by simp at len; omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,true_and,and_true] at nd
  have ab : a≠b := by omega
  have ax : a≠x := by omega
  have ay : a≠y := by omega
  have bx : b≠x := by omega
  have by' : b≠y := by omega
  have xy : x≠y := by omega
  have ha : a∈itinerary d c ms := by simp [word]
  have hb : b∈itinerary d c ms := by simp [word]
  have hx : x∈itinerary d c ms := by simp [word]
  have hy : y∈itinerary d c ms := by simp [word]
  have mac := T.mark _ _ ac
  have mad := T.mark _ _ ad
  have mbc := T.mark _ _ bc
  have mbd := T.mark _ _ bd
  have cac := mac.clear leg (d:=d) (by omega) (visit leg ha) (visit leg hx)
  have cad := mad.clear leg (d:=d) (by omega) (visit leg ha) (visit leg hy)
  have cbc := mbc.clear leg (d:=d) (by omega) (visit leg hb) (visit leg hx)
  have cbd := mbd.clear leg (d:=d) (by omega) (visit leg hb) (visit leg hy)
  have sac := position_cases word (T.time a x)
  have sad := position_cases word (T.time a y)
  have sbc := position_cases word (T.time b x)
  have sbd := position_cases word (T.time b y)
  have orig : (spent ms d (T.time a x)=1 ∧ pos c ms (T.time a x) d=b) ∨
      (spent ms d (T.time a x)=3 ∧ pos c ms (T.time a x) d=y) := by
    rcases sac with h|h|h|h
    · exact False.elim (cac.1 h.2)
    · exact .inl h
    · exact False.elim (cac.2 h.2)
    · exact .inr h
  have endpts : (spent ms d (T.time a y)=1 ∧ pos c ms (T.time a y) d=b) ∨
      (spent ms d (T.time a y)=2 ∧ pos c ms (T.time a y) d=x) := by
    exact (sad.resolve_left (fun h => cad.1 h.2)).imp_right
      (fun r => r.resolve_right (fun h => cad.2 h.2))
  have inner : (spent ms d (T.time b x)=0 ∧ pos c ms (T.time b x) d=a) ∨
      (spent ms d (T.time b x)=3 ∧ pos c ms (T.time b x) d=y) := by
    exact sbc.imp_right (fun r => (r.resolve_left (fun h => cbc.1 h.2)).resolve_left
      (fun h => cbc.2 h.2))
  have dest : (spent ms d (T.time b y)=0 ∧ pos c ms (T.time b y) d=a) ∨
      (spent ms d (T.time b y)=2 ∧ pos c ms (T.time b y) d=x) := by
    exact sbd.imp_right (fun r => (r.resolve_left (fun h => cbd.1 h.2)).resolve_right
      (fun h => cbd.2 h.2))
  have abc (l : spent ms d (T.time b x)=0 ∧ pos c ms (T.time b x) d=a)
      (r : spent ms d (T.time a x)=1 ∧ pos c ms (T.time a x) d=b) :
      ∃ i j k, Bracket T d i j k :=
    ⟨a,b,x,ab,ax,bx,ac,bc,l.2,r.2,hx,size,.inl ⟨l.1,r.1⟩⟩
  have abd (l : spent ms d (T.time b y)=0 ∧ pos c ms (T.time b y) d=a)
      (r : spent ms d (T.time a y)=1 ∧ pos c ms (T.time a y) d=b) :
      ∃ i j k, Bracket T d i j k :=
    ⟨a,b,y,ab,ay,by',ad,bd,l.2,r.2,hy,size,.inl ⟨l.1,r.1⟩⟩
  have acd (l : spent ms d (T.time a y)=2 ∧ pos c ms (T.time a y) d=x)
      (r : spent ms d (T.time a x)=3 ∧ pos c ms (T.time a x) d=y) :
      ∃ i j k, Bracket T d i j k := by
    rw [T.symm a y] at l
    rw [T.symm a x] at r
    exact ⟨x,y,a,xy,ax.symm,ay.symm,ac.flip,ad.flip,l.2,r.2,ha,size,.inr ⟨l.1,r.1⟩⟩
  have bcd (l : spent ms d (T.time b y)=2 ∧ pos c ms (T.time b y) d=x)
      (r : spent ms d (T.time b x)=3 ∧ pos c ms (T.time b x) d=y) :
      ∃ i j k, Bracket T d i j k := by
    rw [T.symm b y] at l
    rw [T.symm b x] at r
    exact ⟨x,y,b,xy,bx.symm,by'.symm,bc.flip,bd.flip,l.2,r.2,hb,size,.inr ⟨l.1,r.1⟩⟩
  clear sac sad sbc sbd
  rcases inner with q|q
  · rcases orig with g|g
    · exact abc q g
    rcases endpts with f|f
    · rcases dest with e|e
      · exact abd e f
      exfalso
      apply four_cycle mad mbc mac mbd <;> apply earlier (ms:=ms) c d <;> omega
    · exact acd f g
  · rcases dest with g|g
    · rcases endpts with f|f
      · exact abd g f
      rcases orig with e|e
      · exfalso
        apply four_cycle mac mbd mad mbc <;> apply earlier (ms:=ms) c d <;> omega
      · exact acd f e
    · exact bcd g q

/-- An exceptional disk makes three moves, visits four distinct pegs,
is not the largest user of any traversed pair, and has no bracket
at either end. The four cross pairs cannot all be marked. -/
def Exceptional (c : Board n p) (ms : List (Move n p)) (d : Fin n) :=
  movesOf [d] ms=3 ∧ (itinerary d c ms).Nodup ∧ ¬ HasPair c ms d ∧
  ¬ ∃ a b x, Bracket (clock c ms) d a b x

theorem Exceptional.missing (h : Exceptional c ms d) (leg : LegalPath c ms)
    (word : itinerary d c ms=[a,b,x,y]) :
    ¬Paired c ms a x ∨ ¬Paired c ms a y ∨ ¬Paired c ms b x ∨ ¬Paired c ms b y := by
  by_cases ac : Paired c ms a x
  · by_cases ad : Paired c ms a y
    · by_cases bc : Paired c ms b x
      · exact .inr (.inr (.inr (fun bd =>
          h.2.2.2 (bracket_of_four _ leg word h.2.1 ac ad bc bd))))
      · exact .inr (.inr (.inl bc))
    · exact .inr (.inl ad)
  · exact .inl ac

private theorem classify (leg : LegalPath c ms) (none : ¬HasPair c ms d)
    (moved : 0 < movesOf [d] ms) (few : movesOf [d] ms ≤ 3)
    (ok : ¬Exceptional c ms d) :
    2 ≤ movesOf [d] ms ∧ ((∃ a b x, Bracket (clock c ms) d a b x) ∨ Isolated c ms d) := by
  have len := itinerary_length d c ms
  match word : itinerary d c ms with
  | [] | [_] | _::_::_::_::_::_ =>
    rw [word] at len; simp only [List.length_cons,List.length_nil] at len; omega
  | [a,b] =>
    obtain ⟨_,_,e⟩ := witnessed leg d 0 moved (a:=a) (b:=b)
      (show (itinerary d c ms)[0]?=some a by rw [word]; rfl)
      (show (itinerary d c ms)[1]?=some b by rw [word]; rfl)
    obtain ⟨r,h⟩ := witness none e
    have off := h d (Nat.le_refl _)
    have m := List.mem_of_getElem? (look c ms d r)
    simp [word,off.1,off.2] at m
  | [a,b,x] =>
    rw [word] at len
    simp only [List.length_cons,List.length_nil] at len
    exact ⟨by omega,.inr (short_two leg none word)⟩
  | [a,b,x,y] =>
    rw [word] at len
    simp only [List.length_cons,List.length_nil] at len
    refine ⟨by omega,?_⟩
    obtain ⟨t,u,v,_,_,_,e,f,g⟩ := schedule leg word
    have ab : a≠b := e.source ▸ e.allowed.1
    have bx : b≠x := f.source ▸ f.allowed.1
    have xy : x≠y := g.source ▸ g.allowed.1
    by_cases ax : a=x
    · subst x
      by_cases by' : b=y
      · subst y
        obtain ⟨r,h⟩ := witness none e
        have off := h d (Nat.le_refl _)
        have m := List.mem_of_getElem? (look c ms d r)
        simp [word,off.1,off.2] at m
      exact .inr (back_start leg none word by')
    by_cases by' : b=y
    · subst y
      exact .inr (back_end leg none word ax)
    by_cases ay : a=y
    · subst y
      right
      apply isolate leg ab ax bx (by simp [word,or_left_comm,or_assoc,or_comm])
      exact fun _ lt ci ins _ => closed_trip leg none lt ci ins word
    left
    refine Classical.byContradiction (fun bad => ok ⟨by omega,?_,none,bad⟩)
    simp [word,ab,ax,ay,bx,by',xy]

private inductive Ticket (T : Clock c ms) (d : Fin n) (S : List (Fin p)) : Prop where
  | pair : S.length=2 → Owner c ms d S → Ticket T d S
  | marked : S.length=3 → Intact c ms S → Slot T d S → Ticket T d S
  | broken : S.length=3 → ¬Intact c ms S → Exclusive c ms d S → 2 ≤ movesOf [d] ms → Ticket T d S
  | openEdge : S.length=3 → OpenLabel T d S → ¬HasPair c ms d → Ticket T d S

theorem two_of_no_pair (leg : LegalPath c ms) (none : ¬HasPair c ms d)
    (moved : 0 < movesOf [d] ms) (few : movesOf [d] ms ≤ 3) : 2 ≤ movesOf [d] ms := by
  by_cases e : Exceptional c ms d
  · have := e.1
    omega
  exact (classify leg none moved few e).1

private theorem ticket (leg : LegalPath c ms)
    (moved : 0 < movesOf [d] ms) (few : movesOf [d] ms ≤ 3) (ok : ¬Exceptional c ms d) :
    ∃ S ∈ labels p 2 ++ labels p 3, Ticket (clock c ms) d S := by
  classical
  by_cases pair : HasPair c ms d
  · obtain ⟨S,mem,size,owner⟩ := pair
    exact ⟨S,List.mem_append_left _ mem,.pair size owner⟩
  let T := clock c ms
  have tag (many : 2 ≤ movesOf [d] ms) (cov : Covered c ms d) :
      ∃ S ∈ labels p 2 ++ labels p 3, Ticket T d S := by
    obtain ⟨a,b,x,ab,ax,bx,lt,gt,h⟩ := tagged T leg many few cov
    obtain ⟨S,mem,size,eq⟩ := get_label [a,b,x] (by simp [ab,ax,bx])
    have slot : Slot T d S := ⟨a,b,x,ab,ax,bx,lt,gt,h,by simpa using eq⟩
    exact ⟨S,List.mem_append_right _ mem,.marked size (slot.intact cov) slot⟩
  obtain ⟨many,⟨a,b,x,h⟩ | ⟨S,mem,size,ex⟩⟩ := classify leg pair moved few ok
  · obtain ⟨S,mem,size,eq⟩ := get_label [a,b,x] (by simp [h.ab,h.ax,h.bx])
    have rep : ∀ v, v∈S ↔ v=a ∨ v=b ∨ v=x := by simpa using eq
    by_cases marked : Paired c ms a b
    · have ready := h.complete leg rep marked
      exact ⟨S,List.mem_append_right _ mem,.marked size ready.1 ready.2⟩
    exact ⟨S,List.mem_append_right _ mem,.openEdge size ⟨a,b,x,h,marked,rep⟩ pair⟩
  by_cases intact : Intact c ms S
  · exact tag many (fun a ha b hb => intact a ((ex.1 a).mpr ha) b ((ex.1 b).mpr hb))
  exact ⟨S,List.mem_append_right _ mem,.broken size intact ex many⟩

/-- The pair and triple labels are disjoint and no two retained disks
receive the same label. No restriction is imposed on other disks. -/
theorem support_capacity (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (budget : ∀ d ∈ ds, 0 < movesOf [d] ms ∧ movesOf [d] ms ≤ 3 ∧ ¬ Exceptional c ms d) :
    ds.length ≤ tet p := by
  classical
  let T := clock c ms
  let slots := labels (p+1) 2 ++ labels (p+1) 3
  have existsLabel (d : Fin n) (mem : d∈ds) : ∃ S ∈ slots, Ticket T d S :=
    ticket leg (budget d mem).1 (budget d mem).2.1 (budget d mem).2.2
  let label (d : Fin n) := if h : d∈ds then (existsLabel d h).choose else []
  have cert (d : Fin n) (mem : d∈ds) : label d ∈ slots ∧ Ticket T d (label d) := by
    simpa [label,mem] using (existsLabel d mem).choose_spec
  have nd : (ds.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sorted
    intro i d hi hd lt eq
    have l := (cert i hi).2
    rw [eq] at l
    have ci := (budget i hi).2.1
    have cd := (budget d hd).2.1
    cases l with
    | pair two owner =>
      cases (cert d hd).2 with
      | pair _ larger => exact owner.2 d lt larger.1
      | marked three _ _ | broken three _ _ _ | openEdge three _ _ => omega
    | marked three intact sl =>
      cases (cert d hd).2 with
      | pair two _ => omega
      | marked _ _ sr => exact Fin.ne_of_lt lt (slot_unique leg ci cd sl sr)
      | broken _ no _ _ => exact no intact
      | openEdge _ h _ => exact h.notIntact intact
    | broken three no left mi =>
      cases (cert d hd).2 with
      | pair two _ => omega
      | marked _ intact _ => exact no intact
      | broken _ _ right _ => exact right.2 i lt ci left.1
      | openEdge _ h none => exact h.disjoint leg none ci mi (Fin.ne_of_gt lt) left.1
    | openEdge three h none =>
      cases (cert d hd).2 with
      | pair two _ => omega
      | marked _ intact _ => exact h.notIntact intact
      | broken _ _ right md => exact h.disjoint leg none cd md (Fin.ne_of_lt lt) right.1
      | openEdge _ g _ => exact h.unique g leg lt
  have seen := Grosu.distinct_count _ slots nd (by
    intro S mem; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem; exact (cert d hd).1)
  have sizes := (choice_lengths (List.finRange (p+1))).2.2
  simp only [List.length_finRange,tet] at sizes
  simp only [List.length_map,slots,labels,List.length_append] at seen
  omega

noncomputable def outliers (c : Board n p) (ms : List (Move n p)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun d => decide (Exceptional c ms d)

def singles (ms : List (Move n p)) :=
  ((List.finRange n).filter (fun d => decide (movesOf [d] ms=1))).length

def twiceOrLess (ms : List (Move n p)) :=
  ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤2))).length

def thriceOrLess (ms : List (Move n p)) :=
  ((List.finRange n).filter (fun d => decide (movesOf [d] ms≤3))).length

private theorem countCost (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (vis : ∀ d ∈ ds, 0 < movesOf [d] ms) :
    4*ds.length ≤ movesOf ds ms +
      (ds.filter (fun d => decide (movesOf [d] ms=1))).length +
      (ds.filter (fun d => decide (movesOf [d] ms≤2))).length +
      (ds.filter (fun d => decide (movesOf [d] ms≤3))).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have one := vis d List.mem_cons_self
    have rest := ih (List.nodup_cons.mp nd).2 (fun i h => vis i (List.mem_cons_of_mem _ h))
    rw [movesOf_cons ms d ds nd]
    by_cases s : movesOf [d] ms=1 <;> by_cases t : movesOf [d] ms≤2 <;>
      by_cases u : movesOf [d] ms≤3 <;> simp [List.filter_cons,s,t,u] <;> omega

/-- An unconditional count and cost inequality, with the only loss
given explicitly by the number of exceptional four-peg itineraries. -/
theorem support_bounds (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (all : ∀ d, Visits ms d) :
    thriceOrLess ms ≤ tet p + (outliers c ms).length ∧
    4*n + (tri p - singles ms) + (tet p - twiceOrLess ms) ≤
      ms.length + 2*tet p + tri p + (outliers c ms).length := by
  classical
  let ds := List.finRange n
  let keep := fun d : Fin n => decide (movesOf [d] ms≤3 ∧ ¬Exceptional c ms d)
  have vis (d : Fin n) : 0 < movesOf [d] ms := by
    obtain ⟨m,hm,eq⟩ := all d
    exact List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  have pairCap : singles ms ≤ tri p := Grosu.singles_count n p c ms leg all
  have twoCap : twiceOrLess ms ≤ tet p := ShortTrips.capacity p c ms leg
    (ds.filter (fun d => decide (movesOf [d] ms≤2))) ((Grosu.ranks_sorted n).filter _)
    (fun d hd => ⟨vis d,of_decide_eq_true (List.mem_filter.mp hd).2⟩)
  have cap := support_capacity p c ms leg (ds.filter keep) ((Grosu.ranks_sorted n).filter keep)
    (fun d hd => ⟨vis d,of_decide_eq_true (List.mem_filter.mp hd).2⟩)
  have split (ls : List (Fin n)) :
      (ls.filter (fun d => decide (movesOf [d] ms≤3))).length =
      (ls.filter keep).length + (ls.filter (fun d => decide (Exceptional c ms d))).length := by
    induction ls with
    | nil => simp
    | cons d ls ih =>
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      by_cases h : Exceptional c ms d
      · have t := h.1
        simp [keep,h,t] at ih ⊢
        omega
      by_cases cheap : movesOf [d] ms≤3 <;>
        simp [keep,h,cheap] at ih ⊢ <;> omega
  have h3 : thriceOrLess ms = (ds.filter keep).length + (outliers c ms).length := split ds
  have price := countCost ms ds ((Grosu.ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => vis d)
  have count : movesOf ds ms ≤ ms.length := List.countP_le_length
  change 4*ds.length ≤ movesOf ds ms + singles ms + twiceOrLess ms + thriceOrLess ms at price
  rw [show ds.length=n by simp [ds]] at price
  constructor <;> omega

theorem necessary (p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (leg : LegalPath c ms) (all : ∀ d, Visits ms d)
    (short : ms.length + 2*tet p + tri p < 4*n) :
    (tri p - singles ms) + (tet p - twiceOrLess ms) + 1 ≤ (outliers c ms).length := by
  have := (support_bounds p c ms leg all).2
  omega

/-- If the claimed offset bound fails, the number of missing singles m
plus the counts h,u of vacant triple and pair labels is below both t and k.
There are at least 2*(m+h)+u+1 disks to count after taking out singles
and triple owners. The remaining two-move pair owners number m-u.
This is independent of the particular choice of labels. -/
theorem offset_obstruction (p t k m h u : Nat) (c : Board n (p+1))
    (ms : List (Move n (p+1))) (leg : LegalPath c ms) (all : ∀ d, Visits ms d)
    (size : n = tet p + t) (miss : tri p = singles ms + m)
    (empty : tet p = twiceOrLess ms + h + u) (sub : u ≤ m)
    (short : ms.length + tri p < 2*tet p + 3*t + min t k) :
    ¬Full c ms ∧ m+h+u+1 ≤ min t k ∧
    twiceOrLess ms + (2*(m+h)+u+1) ≤ thriceOrLess ms + (m-u) ∧
    m+h+u+1 ≤ (outliers c ms).length := by
  have line : ms.length + 2*tet p + tri p < 4*n := by omega
  have loss := necessary p c ms leg all line
  have notFull : ¬Full c ms := fun full =>
    (Nat.not_le_of_lt line) (full_bounds p c ms leg all full).2
  let ds := List.finRange n
  have vis (d : Fin n) : 0 < movesOf [d] ms := by
    obtain ⟨v,hv,eq⟩ := all d
    exact List.countP_pos_iff.mpr ⟨v,hv,by simp [eq]⟩
  have price := countCost ms ds ((Grosu.ranks_sorted n).imp (fun h => Fin.ne_of_lt h))
    (fun d _ => vis d)
  have count : movesOf ds ms ≤ ms.length := List.countP_le_length
  have cap : thriceOrLess ms ≤ ds.length := List.length_filter_le ..
  change 4*ds.length ≤ movesOf ds ms + singles ms + twiceOrLess ms + thriceOrLess ms at price
  have len : ds.length = n := by simp [ds]
  exact ⟨notFull, by omega, by omega, by omega⟩

end Hanoi.ShortTrips.Middle
