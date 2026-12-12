import HanoiPropagation

/-! Count the missing moves, relative to four moves per disk, in a tower
evacuation. Cut at an arrival of the final bottom on each occupied peg. -/
namespace Hanoi.EvacuationCredits

variable {n p : Nat} {A : Fin p} {ms : List (Move n p)}

abbrev boardAt (A : Fin p) (ms : List (Move n p)) (t : Nat) :=
  run (fun _ => A) (ms.take t)
abbrev finish (A : Fin p) (ms : List (Move n p)) := run (fun _ => A) ms
abbrev used (A : Fin p) (ms : List (Move n p)) (C : Fin p) := ∃ d, finish A ms d=C
abbrev before (ms : List (Move n p)) (t : Nat) (d : Fin n) := movesOf [d] (ms.take t)
abbrev afterCut (ms : List (Move n p)) (t : Nat) (d : Fin n) := movesOf [d] (ms.drop t)

theorem counts (t : Nat) (d : Fin n) :
    before ms t d + afterCut ms t d = movesOf [d] ms := by
  rw [←movesOf_append,List.take_append_drop]

theorem segments (legal : LegalPath (fun _ => A) ms) (t : Nat) :
    LegalPath (fun _ => A) (ms.take t) ∧ LegalPath (boardAt A ms t) (ms.drop t) :=
  (legalPath_append ..).mp (by simpa using legal)

theorem finish_split (t : Nat) : run (boardAt A ms t) (ms.drop t)=finish A ms := by
  rw [boardAt,←run_append,List.take_append_drop]

theorem count_between {s t : Nat} (st : s ≤ t) (d : Fin n) :
    before ms s d ≤ before ms t d ∧
    (boardAt A ms s d ≠ boardAt A ms t d → before ms s d < before ms t d) := by
  have split : ms.take t = ms.take s ++ (ms.drop s).take (t-s) := by
    conv => lhs; rw [show t=s+(t-s) by omega, List.take_add]
  simp only [before, boardAt, split,movesOf_append,run_append]
  refine ⟨by omega,fun ne => ?_⟩
  by_cases h : movesOf [d] ((ms.drop s).take (t-s))=0
  · exact False.elim (ne (Grosu.stationary_of_zero _ _ _ h).symm)
  · omega

theorem positive_changes {c : Board n p} {ks : List (Move n p)} (d : Fin n)
    (ne : c d ≠ run c ks d) : 0 < movesOf [d] ks := by
  by_cases h : movesOf [d] ks=0
  · exact False.elim (ne (Grosu.stationary_of_zero _ _ _ h).symm)
  · omega

theorem once_off_source (legal : LegalPath (fun _ => A) ms) {t : Nat} {d : Fin n}
    (one : before ms t d=1) : boardAt A ms t d ≠ A := by
  have pos : 0 < before ms t d := by omega
  obtain ⟨m,hm,h⟩ := List.countP_pos_iff.mp pos
  exact Ne.symm (Grosu.single_changes _ _ (segments legal t).1 d ⟨m,hm,by simpa using h⟩ one)

private theorem arrival_mem {c : Board n p} {b : Fin n} {C : Fin p} (ks : List (Move n p))
    (off : c b ≠ C) (onPeg : run c ks b=C) : (b,C) ∈ ks := by
  induction ks generalizing c with
  | nil => exact False.elim (off onPeg)
  | cons m ks ih =>
    by_cases hit : m=(b,C)
    · simp [hit]
    · apply List.mem_cons_of_mem _ (ih (c := place c m.1 m.2) _ onPeg)
      by_cases same : b=m.1
      · exact fun eq => hit (Prod.ext same.symm (by simpa [place,same] using eq))
      · simpa [place,same] using off

structure Cuts (A : Fin p) (ms : List (Move n p)) where
  time : Fin p → Nat
  bottom : Fin p → Fin n
  missing : ∀ C, ¬used A ms C → time C=ms.length
  step : ∀ C, used A ms C → ms[time C]?=some (bottom C,C)
  lastPeg : ∀ C, used A ms C → finish A ms (bottom C)=C
  largest : ∀ C, used A ms C → ∀ t d, boardAt A ms t d=C → d ≤ bottom C

theorem make_cuts {B : Fin p → Prop} (hn : 0<n) (off : ¬ B A)
    (h : Pruned B (fun _ => A) ms) : Nonempty (Cuts A ms) := by
  classical
  have chooseCut (C : Fin p) (occ : used A ms C) : ∃ (b : Fin n) (t : Nat),
      ms[t]?=some (b,C) ∧ finish A ms b=C ∧ ∀ s d, boardAt A ms s d=C → d ≤ b := by
    obtain ⟨b,bc,maximal⟩ := Grosu.pick_bottom _ _ occ
    have allow : B C := by rw [←bc]; exact h.evacuated b
    have ac : A ≠ C := fun e => off (e.symm ▸ allow)
    obtain ⟨t,ht,e⟩ := List.mem_iff_getElem.mp (arrival_mem ms ac bc)
    refine ⟨b,t,(List.getElem?_eq_getElem ht).trans (congrArg some e),bc,?_⟩
    have all := h.larger_avoid allow (b := b)
      (fun d gt eq => (Nat.not_lt_of_ge (maximal d eq)) gt)
    intro s d atPeg
    have tail := throughout_suffix _ _ (ms.take s) (ms.drop s) (by simpa using all)
    have now : LargerAvoid b C (boardAt A ms s) := by
      cases eq : ms.drop s with
      | nil => simpa [eq,Throughout] using tail
      | cons m ks => rw [eq] at tail; exact tail.1
    by_cases le : d ≤ b
    · exact le
    · exact False.elim (now d (by omega) atPeg)
  let b (C : Fin p) := if hC : used A ms C then (chooseCut C hC).choose else ⟨0,hn⟩
  let t (C : Fin p) := if hC : used A ms C then (chooseCut C hC).choose_spec.choose else ms.length
  exact ⟨⟨t,b,fun C nc => by simp [t,nc],
    fun C oc => by simpa [t,b,oc] using (chooseCut C oc).choose_spec.choose_spec.1,
    fun C oc => by simpa [b,oc] using (chooseCut C oc).choose_spec.choose_spec.2.1,
    fun C oc => by simpa [b,oc] using (chooseCut C oc).choose_spec.choose_spec.2.2⟩⟩

theorem Cuts.valid (k : Cuts A ms) {C : Fin p} (oc : used A ms C) :
    k.time C < ms.length := (List.getElem?_eq_some_iff.mp (k.step C oc)).choose

theorem Cuts.legal_step (k : Cuts A ms) (legal : LegalPath (fun _ => A) ms)
    {C : Fin p} (oc : used A ms C) : Legal (boardAt A ms (k.time C)) (k.bottom C,C) := by
  obtain ⟨ht,eq⟩ := List.getElem?_eq_some_iff.mp (k.step C oc)
  have tail := (segments legal (k.time C)).2
  rw [←List.getElem_cons_drop ht,eq] at tail
  exact tail.1

theorem Cuts.before_positive (k : Cuts A ms) (legal : LegalPath (fun _ => A) ms)
    {C : Fin p} (oc : used A ms C) {d : Fin n} (small : d < k.bottom C) :
    0 < before ms (k.time C) d := by
  by_cases zero : before ms (k.time C) d=0
  · have fixed : ∀ m ∈ ms.take (k.time C), m.1 ≠ d := by
      simpa [before,movesOf,List.countP_eq_zero] using zero
    have hold := larger_wait_for_departure (fun _ => A) d A _ (by intros; rfl)
      (segments legal _).1 fixed
    exact False.elim (((k.legal_step legal oc).2 d small).1
      ((hold d (Fin.le_refl _)).trans (hold _ (Fin.le_of_lt small)).symm))
  · omega

theorem Cuts.earlier_visit (k : Cuts A ms) (legal : LegalPath (fun _ => A) ms)
    {U : Fin p} (ou : used A ms U) {t : Nat} (le : k.time U ≤ t) {d : Fin n}
    (atU : boardAt A ms t d=U) (other : d ≠ k.bottom U) :
    0 < before ms (k.time U) d ∧ before ms (k.time U) d < before ms t d := by
  have small : d < k.bottom U := by have := k.largest U ou t d atU; omega
  have diff := ((k.legal_step legal ou).2 d small).2
  exact ⟨k.before_positive legal ou small,(count_between (A := A) le d).2 (by rwa [atU])⟩

private inductive Credit (p : Nat) where
  | base (peg : Fin p) (unit : Fin 3)
  | pair (fromPeg toPeg : Fin p)
  deriving DecidableEq

private abbrev orderedPrefix (k : Cuts A ms) (C U : Fin p) (d : Fin n) :=
  boardAt A ms (k.time C) d=U ∧ before ms (k.time C) d=1
private abbrev orderedSuffix (k : Cuts A ms) (C U : Fin p) (d : Fin n) :=
  boardAt A ms (k.time C) d=U ∧ finish A ms d=C ∧ afterCut ms (k.time C) d=1

private def pays (k : Cuts A ms) (d : Fin n) : Credit p → Prop
  | .base C i => used A ms C ∧
      ((d=k.bottom C ∧ (i.val < 2 ∨ movesOf [k.bottom C] ms=1)) ∨
        (i.val=2 ∧ 2 ≤ movesOf [k.bottom C] ms ∧ orderedSuffix k C A d))
  | .pair C U => C ≠ A ∧ U ≠ A ∧
      ((k.time C < k.time U ∧ orderedPrefix k C U d) ∨
       (k.time U < k.time C ∧ orderedSuffix k U C d))

private theorem suffix_unique (legal : LegalPath (fun _ => A) ms) (k : Cuts A ms)
    {C U : Fin p} {d e : Fin n} (hd : orderedSuffix k C U d) (he : orderedSuffix k C U e) : d=e := by
  apply Grosu.one_move_unique (segments legal (k.time C)).2 (hd.1.trans he.1.symm) _ hd.2.2 he.2.2
  rw [finish_split]
  exact hd.2.1.trans he.2.1.symm

private theorem pays_unique (legal : LegalPath (fun _ => A) ms) (k : Cuts A ms)
    (c : Credit p) {d e : Fin n} (hd : pays k d c) (he : pays k e c) : d=e := by
  cases c with
  | base C i =>
    rcases hd.2 with ⟨bd,low | one⟩ | ⟨last,two,sd⟩ <;>
      rcases he.2 with ⟨be,low' | one'⟩ | ⟨last',two',se⟩
    all_goals first | exact bd.trans be.symm | exact suffix_unique legal k sd se | omega
  | pair C U =>
    rcases hd.2.2 with ⟨lt,pd⟩ | ⟨gt,sd⟩ <;> rcases he.2.2 with ⟨lt',pe⟩ | ⟨gt',se⟩
    · exact Grosu.one_move_unique (segments legal (k.time C)).1 rfl (pd.1.trans pe.1.symm) pd.2 pe.2
    · omega
    · omega
    · exact suffix_unique legal k sd se

private def Covered (k : Cuts A ms) (d : Fin n) := ∃ cs : List (Credit p),
  cs.Nodup ∧ (∀ c ∈ cs, pays k d c) ∧ 4 ≤ movesOf [d] ms + cs.length

private theorem cover_one {k : Cuts A ms} {d : Fin n} {c : Credit p}
    (h : pays k d c) (cost : 3 ≤ movesOf [d] ms) : Covered k d := by
  exact ⟨[c],by simp,by simpa using h,by simp; omega⟩

private theorem cover_two {k : Cuts A ms} {d : Fin n} {c e : Credit p}
    (ne : c ≠ e) (hc : pays k d c) (he : pays k d e) (cost : 2 ≤ movesOf [d] ms) : Covered k d := by
  exact ⟨[c,e],by simp [ne],by simpa using And.intro hc he,by simp; omega⟩

private theorem cover_disk {B : Fin p → Prop} (offA : ¬B A) (h : Shortest B (fun _ => A) ms)
    (k : Cuts A ms) (d : Fin n) : Covered k d := by
  let C := finish A ms d
  have oc : used A ms C := ⟨d,rfl⟩
  have ca : C ≠ A := fun e => offA (e ▸ (show B C from h.evacuated d))
  have moved : 0 < movesOf [d] ms := positive_changes d (Ne.symm ca)
  by_cases enough : 4 ≤ movesOf [d] ms
  · exact ⟨[],by simp,by simp,by simpa using enough⟩
  by_cases bot : d=k.bottom C
  · have b0 : pays k d (.base C 0) := ⟨oc,Or.inl ⟨bot,Or.inl (by decide)⟩⟩
    have b1 : pays k d (.base C 1) := ⟨oc,Or.inl ⟨bot,Or.inl (by decide)⟩⟩
    by_cases one : movesOf [d] ms=1
    · have b2 : pays k d (.base C 2) := ⟨oc,Or.inl ⟨bot,Or.inr (bot ▸ one)⟩⟩
      refine ⟨[.base C 0,.base C 1,.base C 2],by simp +decide,?_,by simp [one]⟩
      simpa using And.intro b0 (And.intro b1 b2)
    · exact cover_two (by simp) b0 b1 (by omega)
  have other {U : Fin p} (ou : used A ms U) : d ≠ k.bottom U := by
    intro eq
    have cu : C=U := (congrArg (finish A ms) eq).trans (k.lastPeg U ou)
    exact bot (cu ▸ eq)
  have small : d < k.bottom C := by
    have atEnd : boardAt A ms ms.length d=C := by simp [boardAt,C,finish]
    have := k.largest C oc ms.length d atEnd
    omega
  let t := k.time C
  let U := boardAt A ms t d
  have off : U ≠ C := ((k.legal_step h.legal oc).2 d small).2
  have pre : 0 < before ms t d := k.before_positive h.legal oc small
  have post : 0 < afterCut ms t d := positive_changes d (by rw [finish_split]; exact off)
  have sum := counts (ms := ms) t d
  have atLeast : 2 ≤ movesOf [d] ms := by omega
  by_cases back : U=A
  · have more : before ms t d ≠ 1 := fun one => once_off_source h.legal one back
    have bOff : boardAt A ms t (k.bottom C) ≠ A := by
      have clear := ((k.legal_step h.legal oc).2 d small).1
      exact fun eq => clear (back.trans eq.symm)
    have bpre : 0 < before ms t (k.bottom C) :=
      positive_changes (c := fun _ => A) _ bOff.symm
    obtain ⟨ht,eq⟩ := List.getElem?_eq_some_iff.mp (k.step C oc)
    have bpost : 0 < afterCut ms t (k.bottom C) := by
      rw [afterCut,show ms.drop t=(k.bottom C,C)::ms.drop (t+1) by rw [←eq]; exact (List.getElem_cons_drop ht).symm]
      simp [movesOf,List.countP_cons]
    have bsum := counts (ms := ms) t (k.bottom C)
    apply cover_one (c := .base C 2) _ (by omega)
    have one : afterCut ms t d=1 := by omega
    exact ⟨oc,Or.inr ⟨rfl,by omega,back,rfl,one⟩⟩
  by_cases later : t < k.time U
  · have left (one : before ms t d=1) : pays k d (.pair C U) :=
      ⟨ca,back,Or.inl ⟨later,rfl,one⟩⟩
    have right (one : afterCut ms t d=1) : pays k d (.pair U C) :=
      ⟨back,ca,Or.inr ⟨later,rfl,rfl,one⟩⟩
    by_cases l : before ms t d=1
    · by_cases r : afterCut ms t d=1
      · exact cover_two (by simp [Ne.symm off]) (left l) (right r) atLeast
      · exact cover_one (left l) (by omega)
    · exact cover_one (right (by omega)) (by omega)
  · have ou : used A ms U := by
      by_cases ou : used A ms U
      · exact ou
      · exact False.elim (later ((k.missing U ou).symm ▸ k.valid oc))
    have early := k.earlier_visit h.legal ou (Nat.le_of_not_lt later) (d := d) rfl (other ou)
    have one : before ms (k.time U) d=1 := by omega
    let V := boardAt A ms (k.time U) d
    have va : V ≠ A := once_off_source h.legal one
    have uv : k.time U < k.time V := by
      by_cases laterV : k.time U < k.time V
      · exact laterV
      · have ov : used A ms V := by
          by_cases v : used A ms V
          · exact v
          · exact False.elim (laterV ((k.missing V v).symm ▸ k.valid ou))
        have impossible := k.earlier_visit h.legal ov (Nat.le_of_not_lt laterV) (d := d) rfl (other ov)
        omega
    apply cover_one (c := .pair U V) _ (by omega)
    exact ⟨back,va,Or.inl ⟨uv,rfl,one⟩⟩

private theorem sum_credits {k : Cuts A ms} (legal : LegalPath (fun _ => A) ms)
    (covered : ∀ d, Covered k d) (pool : List (Credit p))
    (room : ∀ d c, pays k d c → c ∈ pool) : 4*n ≤ ms.length + pool.length := by
  have collect (ds : List (Fin n)) (distinct : ds.Nodup) : ∃ cs : List (Credit p),
      cs.Nodup ∧ (∀ c ∈ cs, ∃ d ∈ ds, pays k d c) ∧ 4*ds.length ≤ movesOf ds ms+cs.length := by
    induction ds with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons d ds ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
      obtain ⟨xs,nx,hx,cx⟩ := covered d
      obtain ⟨ys,ny,hy,cy⟩ := ih tail
      refine ⟨xs++ys,List.pairwise_append.mpr ⟨nx,ny,?_⟩,?_,?_⟩
      · intro a ha b hb eq
        obtain ⟨e,he,pe⟩ := hy b hb
        have same := pays_unique legal k b (eq ▸ hx a ha) pe
        exact fresh (same ▸ he)
      · intro c hc
        rcases List.mem_append.mp hc with x | y
        · exact ⟨d,List.mem_cons_self,hx c x⟩
        · obtain ⟨e,he,pe⟩ := hy c y
          exact ⟨e,List.mem_cons_of_mem _ he,pe⟩
      · rw [movesOf_cons ms d ds distinct,List.length_append,List.length_cons]
        omega
  obtain ⟨cs,nd,each,total⟩ := collect (List.finRange n) ((Grosu.ranks_sorted n).imp Fin.ne_of_lt)
  have bound := Grosu.distinct_count cs pool nd (fun c hc => by
    obtain ⟨d,_,pay⟩ := each c hc
    exact room d c pay)
  have steps : movesOf (List.finRange n) ms ≤ ms.length := List.countP_le_length
  rw [List.length_finRange] at total
  omega

private theorem uniform_length {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (size : ∀ x ∈ xs, (f x).length=m) : (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [size x List.mem_cons_self,ih (fun y hy => size y (List.mem_cons_of_mem _ hy))]
    omega

theorem fin_mem {m : Nat} (i : Fin m) : i ∈ List.finRange m :=
  List.mem_iff_get.mpr ⟨⟨i,by simp⟩,by simp⟩

theorem earlier_used (k : Cuts A ms) {C U : Fin p} (lt : k.time C < k.time U) :
    used A ms C := by
  by_cases occ : used A ms C
  · exact occ
  · rw [k.missing C occ] at lt
    by_cases ou : used A ms U
    · have := k.valid ou; omega
    · rw [k.missing U ou] at lt; omega

private theorem shortest_bound (qs rs : List (Fin p)) (noA : A ∉ qs)
    (span : ∀ u, u ≠ A → u ∈ qs ∨ u ∈ rs)
    (h : Shortest (fun C => C ∈ qs) (fun _ => A) ms) :
    4*n ≤ ms.length + qs.length*(3+(p-2)+rs.length) := by
  by_cases hn : 0<n
  · obtain ⟨k⟩ := make_cuts hn noA h.pruned
    let ps := (List.finRange p).erase A
    have all {u : Fin p} (ne : u ≠ A) : u ∈ ps := (List.mem_erase_of_ne ne).mpr (fin_mem u)
    have size : ps.length=p-1 := by simp [ps,List.length_erase_of_mem (fin_mem A)]
    let base := qs.flatMap (fun C => (List.finRange 3).map (Credit.base C))
    let forward := qs.flatMap (fun C => (ps.erase C).map (Credit.pair C))
    let backward := rs.flatMap (fun U => qs.map (Credit.pair U))
    have count := sum_credits h.legal (cover_disk noA h k) (base++forward++backward) (by
      intro d c hd
      have dest {C : Fin p} (oc : used A ms C) : C ∈ qs := by
        obtain ⟨e,rfl⟩ := oc
        exact h.evacuated e
      cases c with
      | base C i =>
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨C,dest hd.1,List.mem_map.mpr ⟨i,fin_mem i,rfl⟩⟩))
      | pair C U =>
        have ne : U ≠ C := by
          intro eq
          cases eq
          rcases hd.2.2 with ⟨lt,_⟩ | ⟨lt,_⟩ <;> omega
        by_cases first : C ∈ qs
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨C,first,List.mem_map.mpr ⟨U,(List.mem_erase_of_ne ne).mpr (all hd.2.1),rfl⟩⟩))
        · have second : U ∈ qs := by
            rcases hd.2.2 with ⟨lt,_⟩ | ⟨lt,_⟩
            · exact False.elim (first (dest (earlier_used k lt)))
            · exact dest (earlier_used k lt)
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨C,(span C hd.1).resolve_left first,List.mem_map.mpr ⟨U,second,rfl⟩⟩))
    have lb : base.length=qs.length*3 := uniform_length _ _ _ (fun _ _ => by simp)
    have lf : forward.length=qs.length*(p-2) := by
      apply uniform_length
      intro C hc
      have inPs := all (show C ≠ A from fun e => noA (e ▸ hc))
      simp only [List.length_map,List.length_erase_of_mem inPs,size]
      omega
    have lr : backward.length=rs.length*qs.length := uniform_length _ _ _ (fun _ _ => by simp)
    simpa only [List.length_append,lb,lf,lr,Nat.mul_add,Nat.add_assoc,Nat.mul_comm rs.length] using count
  · have : n=0 := by omega
    simp [this]

/-- For any legal evacuation into q prescribed pegs, 4N ≤ L+q(2p-q).
The two lists enumerate the destinations and the remaining pegs outside the source. -/
theorem evacuation_four (qs rs : List (Fin p)) (noA : A ∉ qs)
    (span : ∀ u, u ≠ A → u ∈ qs ∨ u ∈ rs) (size : qs.length+rs.length+1=p)
    (legal : LegalPath (fun _ => A) ms) (endOn : Evacuated (fun C => C ∈ qs) (finish A ms)) :
    4*n ≤ ms.length + qs.length*(2*p-qs.length) := by
  obtain ⟨_,⟨path,leg,last,rfl⟩,best⟩ := least_witness
    (A := fun l => ∃ xs : List (Move n p), LegalPath (fun _ => A) xs ∧
      Evacuated (fun C => C ∈ qs) (finish A xs) ∧ xs.length=l) ⟨_,ms,legal,endOn,rfl⟩
  have opt : Shortest (fun C => C ∈ qs) (fun _ => A) path :=
    ⟨leg,last,fun xs l e => best _ ⟨xs,l,e,rfl⟩⟩
  have lower := shortest_bound qs rs noA span opt
  have le := best _ ⟨ms,legal,endOn,rfl⟩
  by_cases hp : 2 ≤ p
  · rw [show 3+(p-2)+rs.length=2*p-qs.length by omega] at lower
    omega
  · have : qs.length=0 := by omega
    simp only [this,Nat.zero_mul,Nat.add_zero] at lower ⊢
    omega

/-- The usual evacuation leaves two specified pegs empty. -/
theorem evacuation_two_empty {i : Nat} (A X : Fin (i+3)) (ax : A ≠ X)
    (xs : List (Move n (i+3))) (legal : LegalPath (fun _ => A) xs)
    (endOn : Evacuated (fun C => C ≠ A ∧ C ≠ X) (run (fun _ => A) xs)) :
    4*n ≤ xs.length+(i+1)*(i+5) := by
  let ps := (List.finRange (i+3)).erase A
  let qs := ps.erase X
  have nd : (List.finRange (i+3)).Nodup := (Grosu.ranks_sorted (i+3)).imp Fin.ne_of_lt
  have psMem {u : Fin (i+3)} (ne : u ≠ A) : u ∈ ps := (List.mem_erase_of_ne ne).mpr (fin_mem u)
  have qsMem {u : Fin (i+3)} (ua : u ≠ A) (ux : u ≠ X) : u ∈ qs :=
    (List.mem_erase_of_ne ux).mpr (psMem ua)
  have noA : A ∉ qs := fun mem => nd.not_mem_erase (List.mem_of_mem_erase mem)
  have span (u : Fin (i+3)) (ne : u ≠ A) : u ∈ qs ∨ u ∈ [X] := by
    by_cases eq : u=X
    · simp [eq]
    · exact Or.inl (qsMem ne eq)
  have size : qs.length=i+1 := by
    rw [show qs=ps.erase X from rfl,List.length_erase_of_mem (psMem ax.symm)]
    simp [ps,List.length_erase_of_mem (fin_mem A)]
  have bound := evacuation_four qs [X] noA span (by simp [size]) legal
    (fun d => qsMem (endOn d).1 (endOn d).2)
  rw [size,show 2*(i+3)-(i+1)=i+5 by omega] at bound
  exact bound

/-- Uniform supporting line for genuine tower transfers on p=i+3 pegs. -/
theorem tower_eight (i n : Nat) : TowerLowerBound n (i+3) (8*n+1-2*((i+3)*(i+3))) := by
  cases n with
  | zero =>
    intro _ _ _ _ _ _
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  | succ n =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨A,X,xs,ax,best,short⟩ := short_evacuation_of_tower_failure bad
    have lower := evacuation_two_empty A X ax xs best.legal best.evacuated
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at lower short
    omega

end Hanoi.EvacuationCredits

namespace Hanoi.Propagation

theorem cubic_start (i : Nat) : start i 4=FrameLevels.tet (i+2) := by
  induction i with
  | zero => simp [start,FrameLevels.tet,IntervalBound.tri]
  | succ i ih =>
    rw [start]
    change start (i+1) 3+start i 4=FrameLevels.tet (i+2)+IntervalBound.tri (i+3)
    rw [ih,(early_levels (i+1)).2.2.2.2.1]
    exact Nat.add_comm _ _

/-- On p=i+3 pegs, FS is optimal through C(p+1,3) disks. -/
theorem optimal_through_cubic (i n : Nat) (room : n ≤ FrameLevels.tet (i+2)) :
    ∃ l e, n=start i l+e ∧ e ≤ width i l ∧ distance i n=cost i l e := by
  by_cases early : n ≤ IntervalBound.tri (i+2)
  · exact optimal_through_pairs i n early
  obtain ⟨_,_,_,_,s,b⟩ := early_levels i
  let e := n-start i 3
  have eq : n=start i 3+e := by dsimp [e]; omega
  have fit : e ≤ width i 3 := by
    have next := next_start i 3
    rw [cubic_start] at next
    omega
  refine ⟨3,e,eq,fit,?_⟩
  have upper := (distance_spec i n).2 _ (show Towers i n (cost i 3 e) by
    exact eq.symm ▸ (cell_plan i 3 e fit).transfer)
  obtain ⟨xs,legal,last,short⟩ := (distance_spec i n).1 (⟨0,by omega⟩ : Fin (i+3)) ⟨1,by omega⟩
  have lower := EvacuationCredits.tower_eight i n _ _ (by simp [Fin.ext_iff]) xs legal last
  have twice := FrameLevels.twice_tri (i+2)
  rw [←s] at twice
  change distance i n=base i 3+8*e
  change distance i n ≤ base i 3+8*e at upper
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at lower twice
  omega

end Hanoi.Propagation
