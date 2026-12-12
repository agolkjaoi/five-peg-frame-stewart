import HanoiEvacuationCredits

/-! Bounds on how many disks can be evacuated under a per-disk move cap. -/
namespace Hanoi.MoveCapacity
open EvacuationCredits

variable {n p : Nat} {A : Fin p} {ms : List (Move n p)}

private theorem stays_together {c : Board n p} {s b : Fin n} (lt : s < b)
    (same : c s=c b) (xs : List (Move n p)) (legal : LegalPath c xs)
    (fixed : ∀ m ∈ xs, m.1 ≠ s) : run c xs b=c b := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih =>
    have ns : m.1 ≠ s := fixed m List.mem_cons_self
    have nb : m.1 ≠ b := by
      intro eq
      exact (legal.1.2 s (eq ▸ lt)).1 (eq ▸ same)
    have hs : place c m.1 m.2 s=c s := by simp [place,ns.symm]
    have hb : place c m.1 m.2 b=c b := by simp [place,nb.symm]
    exact (ih (hs.trans (same.trans hb.symm)) legal.2
      (fun k hk => fixed k (List.mem_cons_of_mem _ hk))).trans hb

/-- Two disks together at each end of a transfer between distinct pegs
force at least two moves of the smaller disk. -/
theorem smaller_twice {c : Board n p} {xs : List (Move n p)} (legal : LegalPath c xs)
    {s b : Fin n} (lt : s < b) (initial : c s=c b) (terminal : run c xs s=run c xs b)
    (different : c s ≠ run c xs s) : 2 ≤ movesOf [s] xs := by
  have pos := positive_changes s different
  obtain ⟨m,mem,moved⟩ := List.countP_pos_iff.mp pos
  obtain ⟨pre,D,post,rfl,idle⟩ := first_disk_move s xs ⟨m,mem,by simpa using moved⟩
  obtain ⟨l,r⟩ := (legalPath_append ..).mp legal
  have bs := stays_together lt initial pre l idle
  have ss := run_stationary c s pre idle
  have apart : place (run c pre) s D b ≠ place (run c pre) s D s := by
    simpa [place,Fin.ne_of_gt lt,bs,←initial,ss] using (show run c pre s ≠ D from r.1.1)
  by_cases stay : movesOf [s] post=0
  · have noMore : ∀ m ∈ post, m.1 ≠ s := by simpa [movesOf,List.countP_eq_zero] using stay
    have off := blocked_larger_stays_off _ lt post r.2 noMore apart
    rw [run_append,run] at terminal
    exact False.elim (off (terminal.symm.trans (run_stationary _ s post noMore)))
  · have count : movesOf [s] (pre++(s,D)::post)=movesOf [s] pre+(movesOf [s] post+1) := by
      simp [movesOf,List.countP_cons]
    omega

private theorem between_split (s t : Nat) (le : s ≤ t) :
    ms.take t=ms.take s++(ms.drop s).take (t-s) := by
  conv => lhs; rw [show t=s+(t-s) by omega,List.take_add]

/-- If a smaller disk goes directly from U to its final peg C, a larger
disk underneath it on U cannot visit C at any later board. -/
private theorem direct_blocks {t v : Nat} {s b : Fin n} (lt : s < b) (tv : t ≤ v)
    (legal : LegalPath (fun _ => A) ms) (same : boardAt A ms t s=boardAt A ms t b)
    (one : afterCut ms t s=1) (changed : boardAt A ms t s ≠ finish A ms s) :
    boardAt A ms v b ≠ finish A ms s := by
  let part := (ms.drop t).take (v-t)
  let tail := (ms.drop t).drop (v-t)
  have split : ms.take v=ms.take t++part := between_split t v tv
  have full : part++tail=ms.drop t := List.take_append_drop ..
  have lp := (legalPath_append ..).mp (show LegalPath (boardAt A ms t) (part++tail) by
    rw [full]; exact (segments legal t).2)
  have endPart : run (boardAt A ms t) part=boardAt A ms v := by
    change _ = run (fun _ => A) (ms.take v)
    rw [split,run_append]
  have endAll : run (run (boardAt A ms t) part) tail=finish A ms := by rw [←run_append,full,finish_split]
  have sum : movesOf [s] part+movesOf [s] tail=1 := by rw [←movesOf_append,full]; exact one
  intro eq
  by_cases zero : movesOf [s] part=0
  · have fixed : ∀ m ∈ part, m.1 ≠ s := by simpa [movesOf,List.countP_eq_zero] using zero
    have stay := stays_together lt same part lp.1 fixed
    rw [endPart] at stay
    exact changed (same.trans (stay.symm.trans eq))
  · have still := Grosu.stationary_of_zero s (run (boardAt A ms t) part) tail (by omega)
    rw [endAll] at still
    have two := smaller_twice lp.1 lt same (still.symm.trans (by rw [endPart]; exact eq.symm))
      (fun e => changed (e.trans still.symm))
    omega

private abbrev pairOwner (k : Cuts A ms) (C U : Fin p) (d : Fin n) :=
  boardAt A ms (k.time C) d=U ∧
    ((before ms (k.time C) d=1 ∧ ∃ v, k.time C ≤ v ∧ boardAt A ms v d=C) ∨
      (afterCut ms (k.time C) d=1 ∧ finish A ms d=C))

private theorem pair_unique (k : Cuts A ms) (leg : LegalPath (fun _ => A) ms)
    {C U : Fin p} (ua : U ≠ A) (uc : U ≠ C) {d e : Fin n}
    (hd : pairOwner k C U d) (he : pairOwner k C U e) : d=e := by
  have cross {x y : Fin n} (px : boardAt A ms (k.time C) x=U) (py : boardAt A ms (k.time C) y=U)
      (one : before ms (k.time C) x=1) (vis : ∃ v, k.time C ≤ v ∧ boardAt A ms v x=C)
      (last : afterCut ms (k.time C) y=1) (yc : finish A ms y=C) : x=y := by
    by_cases xy : x < y
    · have two := smaller_twice (segments leg (k.time C)).1 xy rfl (px.trans py.symm)
        (show A ≠ boardAt A ms (k.time C) x by rwa [px,ne_comm])
      change 2 ≤ before ms (k.time C) x at two
      omega
    by_cases yx : y < x
    · obtain ⟨v,vt,vc⟩ := vis
      exact False.elim (direct_blocks yx vt leg (py.trans px.symm) last (by rwa [py,yc]) (vc.trans yc.symm))
    omega
  rcases hd.2 with ⟨pD,vD⟩ | ⟨sD,fD⟩ <;> rcases he.2 with ⟨pE,vE⟩ | ⟨sE,fE⟩
  · exact Grosu.one_move_unique (segments leg _).1 rfl (hd.1.trans he.1.symm) pD pE
  · exact cross hd.1 he.1 pD vD sE fE
  · exact (cross he.1 hd.1 pE vE sD fD).symm
  · apply Grosu.one_move_unique (segments leg _).2 (hd.1.trans he.1.symm) _ sD sE
    rw [finish_split]; exact fD.trans fE.symm

private def owns (k : Cuts A ms) (d : Fin n) (C U : Fin p) :=
  if C=U then finish A ms d=C ∧ boardAt A ms (k.time C) d=A
  else k.time C < k.time U ∧ C ≠ A ∧ U ≠ A ∧ pairOwner k C U d

private theorem off_cut (k : Cuts A ms) (leg : LegalPath (fun _ => A) ms) {C : Fin p} {d : Fin n}
    (dest : finish A ms d=C) : boardAt A ms (k.time C) d ≠ C := by
  have oc : used A ms C := ⟨d,dest⟩
  by_cases b : d=k.bottom C
  · exact b ▸ (k.legal_step leg oc).1
  · have atEnd : boardAt A ms ms.length d=C := by simpa [boardAt,finish] using dest
    have := k.largest C oc _ _ atEnd
    exact ((k.legal_step leg oc).2 d (show d < k.bottom C by omega)).2

private theorem base_suffix (k : Cuts A ms) (leg : LegalPath (fun _ => A) ms) {C : Fin p} {d : Fin n}
    (dest : finish A ms d=C) (src : boardAt A ms (k.time C) d=A) (cap : movesOf [d] ms ≤ 3)
    (other : d ≠ k.bottom C) : afterCut ms (k.time C) d=1 := by
  have oc : used A ms C := ⟨d,dest⟩
  have atEnd : boardAt A ms ms.length d=C := by simpa [boardAt,finish] using dest
  have := k.largest C oc _ _ atEnd
  have pos := k.before_positive leg oc (d := d) (by omega)
  have ne : before ms (k.time C) d ≠ 1 := fun one => once_off_source leg one src
  have suffixPos : 0 < afterCut ms (k.time C) d := positive_changes d (by
    rw [finish_split,dest]; exact off_cut k leg dest)
  have sum := counts (ms := ms) (k.time C) d
  omega

private theorem unique (k : Cuts A ms) (leg : LegalPath (fun _ => A) ms)
    (cap : ∀ d, movesOf [d] ms ≤ 3) {C U : Fin p} {d e : Fin n}
    (hd : owns k d C U) (he : owns k e C U) : d=e := by
  by_cases diag : C=U
  · simp only [owns,if_pos diag] at hd he
    have oc : used A ms C := ⟨d,hd.1⟩
    have atEnd (x : Fin n) (xc : finish A ms x=C) : x ≤ k.bottom C := k.largest C oc ms.length x
      (by simpa [boardAt,finish] using xc)
    by_cases eq : d=e
    · exact eq
    have notBoth {x y : Fin n} (xy : x ≠ y) (xc : finish A ms x=C)
        (px : boardAt A ms (k.time C) x=A) (py : boardAt A ms (k.time C) y=A) : y ≠ k.bottom C := by
      intro yb
      have small : x < k.bottom C := by have := atEnd x xc; omega
      exact ((k.legal_step leg oc).2 x small).1 (px.trans ((yb ▸ py).symm))
    apply Grosu.one_move_unique (segments leg _).2 (hd.2.trans he.2.symm) _
      (base_suffix k leg hd.1 hd.2 (cap d) (notBoth (Ne.symm eq) he.1 he.2 hd.2))
      (base_suffix k leg he.1 he.2 (cap e) (notBoth eq hd.1 hd.2 he.2))
    rw [finish_split]; exact hd.1.trans he.1.symm
  · simp only [owns,if_neg diag] at hd he
    exact pair_unique k leg hd.2.2.1 (Ne.symm diag) hd.2.2.2 he.2.2.2

private theorem owner_exists (k : Cuts A ms) (leg : LegalPath (fun _ => A) ms)
    (outside : ∀ d, finish A ms d ≠ A) (d : Fin n) (cap : movesOf [d] ms ≤ 3) :
    ∃ C U, owns k d C U := by
  let C := finish A ms d
  let t := k.time C
  let U := boardAt A ms t d
  have oc : used A ms C := ⟨d,rfl⟩
  have uc : U ≠ C := off_cut k leg rfl
  by_cases atA : U=A
  · exact ⟨C,C,by simpa [owns] using And.intro (show finish A ms d=C from rfl) atA⟩
  have pre : 0 < before ms t d := positive_changes (c := fun _ => A) d (Ne.symm atA)
  have post : 0 < afterCut ms t d := positive_changes d (by rw [finish_split]; exact uc)
  have sum := counts (ms := ms) t d
  by_cases later : t < k.time U
  · refine ⟨C,U,?_⟩
    simp only [owns,if_neg uc.symm]
    refine ⟨later,outside d,atA,rfl,?_⟩
    by_cases one : before ms t d=1
    · exact Or.inl ⟨one,ms.length,Nat.le_of_lt (k.valid oc),by simp [boardAt,C,finish]⟩
    · exact Or.inr ⟨by change afterCut ms t d=1; omega,rfl⟩
  · have ou : used A ms U := by
      by_cases h : used A ms U
      · exact h
      · exact False.elim (later ((k.missing U h).symm ▸ k.valid oc))
    have other : d ≠ k.bottom U := fun eq => uc ((congrArg (finish A ms) eq).trans (k.lastPeg U ou) |>.symm)
    have early := k.earlier_visit leg ou (Nat.le_of_not_lt later) (d := d) rfl other
    have one : before ms (k.time U) d=1 := by omega
    let V := boardAt A ms (k.time U) d
    have va : V ≠ A := once_off_source leg one
    have uv : k.time U < k.time V := by
      by_cases lt : k.time U < k.time V
      · exact lt
      · have ov : used A ms V := by
          by_cases h : used A ms V
          · exact h
          · exact False.elim (lt ((k.missing V h).symm ▸ k.valid ou))
        have vc : V ≠ C := by
          intro eq
          have times : k.time V=k.time C := congrArg k.time eq
          have unequal : t ≠ k.time U := by intro e; rw [←e] at early; omega
          change k.time C ≠ k.time U at unequal
          dsimp [t] at later
          omega
        have nb : d ≠ k.bottom V := fun eq => vc ((congrArg (finish A ms) eq).trans (k.lastPeg V ov) |>.symm)
        have impossible := k.earlier_visit leg ov (Nat.le_of_not_lt lt) (d := d) rfl nb
        omega
    have ne : U ≠ V := fun eq => (Nat.ne_of_lt uv) (congrArg k.time eq)
    refine ⟨U,V,?_⟩
    simp only [owns,if_neg ne]
    exact ⟨uv,atA,va,rfl,Or.inl ⟨one,t,Nat.le_of_not_lt later,rfl⟩⟩

private def orient (k : Cuts A ms) (C U : Fin p) :=
  if k.time C < k.time U then (C,U) else (U,C)

private def slots (k : Cuts A ms) (spare : List (Fin p)) : List (Fin p) → List (Fin p × Fin p)
  | [] => []
  | C::cs => (C,C)::((cs++spare).map (orient k C) ++ slots k spare cs)

private theorem slots_size (k : Cuts A ms) (rs qs : List (Fin p)) :
    2*(slots k rs qs).length=qs.length*(qs.length+2*rs.length+1) := by
  induction qs with
  | nil => simp [slots]
  | cons c cs ih =>
    simp only [slots,List.length_cons,List.length_append,List.length_map,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega

private theorem base_mem (k : Cuts A ms) (rs qs : List (Fin p)) {C : Fin p}
    (hc : C ∈ qs) : (C,C) ∈ slots k rs qs := by
  induction qs with
  | nil => simp at hc
  | cons u us ih =>
    rcases List.mem_cons.mp hc with e | h
    · simp [slots,e]
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

private theorem edge_mem (k : Cuts A ms) (rs qs : List (Fin p)) {C U : Fin p}
    (lt : k.time C < k.time U) (hc : C ∈ qs) (hu : U ∈ qs ∨ U ∈ rs) : (C,U) ∈ slots k rs qs := by
  have ne : C ≠ U := fun e => (Nat.ne_of_lt lt) (congrArg k.time e)
  induction qs with
  | nil => simp at hc
  | cons x xs ih =>
    apply List.mem_cons_of_mem
    by_cases cx : C=x
    · subst x
      have mem : U ∈ xs++rs := List.mem_append.mpr
        (hu.imp_left (fun h => (List.mem_cons.mp h).resolve_left ne.symm))
      exact List.mem_append_left _ (List.mem_map.mpr ⟨U,mem,by simp [orient,lt]⟩)
    · have next := (List.mem_cons.mp hc).resolve_left cx
      by_cases ux : U=x
      · subst x
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨C,List.mem_append_left _ next,by simp [orient,Nat.not_lt_of_ge (Nat.le_of_lt lt)]⟩)
      · exact List.mem_append_right _ (ih next (hu.imp_left (fun h => (List.mem_cons.mp h).resolve_left ux)))

private theorem prune {B : Fin p → Prop} {c : Board n p} (legal : LegalPath c ms)
    (last : Evacuated B (run c ms)) : ∃ ks, ks.Sublist ms ∧ Pruned B c ks := by
  obtain ⟨_,⟨ks,sub,hl,he,rfl⟩,least⟩ := least_witness
    (A := fun l => ∃ ks : List (Move n p),
      ks.Sublist ms ∧ LegalPath c ks ∧ Evacuated B (run c ks) ∧ ks.length=l)
    ⟨_,ms,List.Sublist.refl _,legal,last,rfl⟩
  exact ⟨ks,sub,hl,he,fun ys shorter ly ey => least _ ⟨ys,shorter.trans sub,ly,ey,rfl⟩⟩

/-- With q destinations and r remaining non-source pegs, at most
q(q+2r+1)/2 disks can have at most three moves each. -/
theorem three_moves (qs rs : List (Fin p)) (noA : A ∉ qs)
    (span : ∀ u, u ≠ A → u ∈ qs ∨ u ∈ rs)
    (legal : LegalPath (fun _ => A) ms) (last : Evacuated (fun u => u ∈ qs) (finish A ms))
    (cap : ∀ d, movesOf [d] ms ≤ 3) : 2*n ≤ qs.length*(qs.length+2*rs.length+1) := by
  classical
  by_cases hn : 0<n
  · obtain ⟨ks,sub,pr⟩ := prune legal last
    obtain ⟨k⟩ := make_cuts hn noA pr
    have cheap (d : Fin n) : movesOf [d] ks ≤ 3 := Nat.le_trans sub.countP_le (cap d)
    have label (d : Fin n) : ∃ v : Fin p × Fin p, owns k d v.1 v.2 := by
      obtain ⟨C,U,h⟩ := owner_exists k pr.legal (fun d eq => noA (eq ▸ pr.evacuated d)) d (cheap d)
      exact ⟨(C,U),h⟩
    let f := fun d => (label d).choose
    have assigned (d : Fin n) : owns k d (f d).1 (f d).2 := (label d).choose_spec
    have nd : ((List.finRange n).map f).Nodup := by
      apply List.pairwise_map.mpr
      apply (Grosu.ranks_sorted n).imp
      intro d e lt eq
      have h := assigned d
      rw [eq] at h
      exact Fin.ne_of_lt lt (unique k pr.legal cheap h (assigned e))
    have bound := Grosu.distinct_count _ (slots k rs qs) nd (fun v mem => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨C,U,h⟩ : ∃ C U, f d=(C,U) := ⟨_,_,Prod.ext rfl rfl⟩
      have pay := assigned d
      rw [h] at pay ⊢
      change owns k d C U at pay
      by_cases e : C=U
      · subst U
        simp only [owns,if_pos rfl] at pay
        exact base_mem k rs qs (pay.1 ▸ pr.evacuated d)
      · simp only [owns,if_neg e] at pay
        obtain ⟨b,bc⟩ := earlier_used k pay.1
        exact edge_mem k rs qs pay.1 (bc ▸ pr.evacuated b) (span U pay.2.2.1))
    simp only [List.length_map,List.length_finRange] at bound
    rw [←slots_size k rs qs]; omega
  · have : n=0 := by omega
    simp [this]

theorem other_pegs {p : Nat} (A X : Fin (p+2)) (ax : A ≠ X) :
    ∃ qs : List (Fin (p+2)), qs.length=p ∧ qs.Nodup ∧ A ∉ qs ∧ ∀ u, (u ∈ qs ↔ u ≠ A ∧ u ≠ X) := by
  let ps := (List.finRange (p+2)).erase A
  have nd : (List.finRange (p+2)).Nodup := (Grosu.ranks_sorted _).imp Fin.ne_of_lt
  have mem (u : Fin (p+2)) : u ∈ ps ↔ u ≠ A := by simp [ps,nd.mem_erase_iff,fin_mem]
  have nd' : ps.Nodup := nd.erase A
  have spec (u : Fin (p+2)) : u ∈ ps.erase X ↔ u ≠ A ∧ u ≠ X := by
    rw [nd'.mem_erase_iff,mem,and_comm]
  refine ⟨ps.erase X,?_,nd'.erase X,fun h => ((spec A).mp h).1 rfl,spec⟩
  rw [List.length_erase_of_mem ((mem X).mpr ax.symm)]
  simp [ps,List.length_erase_of_mem (fin_mem A)]

/-- For usual p-peg evacuation (p=k+2), three moves per disk allow at
most C(p,2)-1 disks. -/
theorem three_two_empty {k : Nat} (A X : Fin (k+2)) (ax : A ≠ X) (xs : List (Move n (k+2)))
    (leg : LegalPath (fun _ => A) xs) (endOn : Evacuated (fun u => u ≠ A ∧ u ≠ X) (finish A xs))
    (cap : ∀ d, movesOf [d] xs ≤ 3) : n+1 ≤ IntervalBound.tri (k+1) := by
  obtain ⟨qs,sz,_,noA,spec⟩ := other_pegs A X ax
  have bound := three_moves qs [X] noA (fun u ua => by
    by_cases ux : u=X
    · simp [ux]
    · exact Or.inl ((spec u).mpr ⟨ua,ux⟩)) leg (fun d => (spec _).mpr (endOn d)) cap
  have tri := FrameLevels.twice_tri (k+1)
  simp only [sz,List.length_cons,List.length_nil,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at bound tri
  omega

private theorem small_before_departure {k : Nat} {A : Fin (k+2)} {xs : List (Move n (k+2))}
    (b : Fin n) (legal : LegalPath (fun _ => A) xs) (off : finish A xs b ≠ A)
    (cover : ∀ d, ∃ u, b ≤ u ∧ finish A xs u=finish A xs d)
    (cap : ∀ d, movesOf [d] xs ≤ 4) : b.val+1 ≤ IntervalBound.tri (k+1) := by
  have pos := positive_changes (c := fun _ => A) b off.symm
  obtain ⟨m,hm,eq⟩ := List.countP_pos_iff.mp pos
  obtain ⟨pre,X,post,rfl,fixed⟩ := first_disk_move b xs ⟨m,hm,by simpa using eq⟩
  have moves := all_smaller_move_after_first_departure A X b pre post fixed legal cover
  obtain ⟨left,right⟩ := (legalPath_append ..).mp legal
  have still := run_stationary (fun _ => A) b pre fixed
  obtain ⟨ys,leg,last,_,counts⟩ := Essential.replay_counts (belowIndex b)
    (fun _ _ lt => lt) (fun _ => True) id (fun _ _ _ _ eq => eq) (fun _ => A) pre left
    (Essential.everywhere _ _ (by intros; trivial))
  apply three_two_empty A X (by simpa [still] using right.1.1) ys leg
  · intro j
    have board := congrFun last j
    change run (fun _ => A) ys j=run (fun _ => A) pre (belowIndex b j) at board
    change run (fun _ => A) ys j ≠ A ∧ run (fun _ => A) ys j ≠ X
    rw [board]
    simpa [still] using right.1.2 (belowIndex b j) j.isLt
  · intro j
    obtain ⟨m,hm,eq⟩ := moves (belowIndex b j) j.isLt
    have spent : 0 < movesOf [belowIndex b j] post := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
    have total := cap (belowIndex b j)
    have ne : b ≠ belowIndex b j := Fin.ne_of_gt j.isLt
    simp only [movesOf_append] at total
    rw [show movesOf [belowIndex b j] ((b,X)::post)=movesOf [belowIndex b j] post by
      simp [movesOf,List.countP_cons,ne]] at total
    rw [counts]; omega

private theorem tet_shift (r q : Nat) : FrameLevels.tet r ≤ FrameLevels.tet (r+q) := by
  induction q with
  | zero => exact Nat.le_refl _
  | succ q ih =>
    change _ ≤ FrameLevels.tet (r+q)+IntervalBound.tri (r+q+1)
    omega

/-- On p=r+q+1 pegs, evacuation into q destinations with at most four
moves per disk requires N ≤ C(p+1,3)-C(p-q+1,3). -/
theorem four_moves (r q : Nat) (A : Fin (r+q+1)) (qs : List (Fin (r+q+1)))
    (sz : qs.length=q) (nd : qs.Nodup) (noA : A ∉ qs) (xs : List (Move n (r+q+1)))
    (legal : LegalPath (fun _ => A) xs) (endOn : Evacuated (fun u => u ∈ qs) (finish A xs))
    (cap : ∀ d, movesOf [d] xs ≤ 4) : n+FrameLevels.tet r ≤ FrameLevels.tet (r+q) := by
  induction q generalizing n with
  | zero =>
    have empty : qs=[] := List.length_eq_zero_iff.mp sz
    by_cases hn : 0<n
    · have no := endOn ⟨0,hn⟩; simp [empty] at no
    · have : n=0 := by omega
      simp [this]
  | succ q ih =>
    by_cases hn : 0<n
    · obtain ⟨ks,sub,pr⟩ := prune legal endOn
      have cheap (d : Fin n) : movesOf [d] ks ≤ 4 := Nat.le_trans sub.countP_le (cap d)
      obtain ⟨b,bottom,cover⟩ := smallest_bottom (finish A ks) hn
      let C := finish A ks b
      have allowed : C ∈ qs := pr.evacuated b
      have ca : C ≠ A := fun eq => noA (eq ▸ allowed)
      have left := small_before_departure b pr.legal ca cover cheap
      let big (j : Fin (n-(b.val+1))) : Fin n := ⟨b.val+1+j.val,by have := j.isLt; omega⟩
      have larger (j) : b < big j := by change b.val < b.val+1+j.val; omega
      have off := pr.larger_avoid allowed bottom
      have valid := off.mono (fun _ h j => h (big j) (larger j))
      obtain ⟨path,leg,last,_,counts⟩ := Essential.replay_counts big
        (fun i j lt => by change b.val+1+i.val < b.val+1+j.val; omega) (· ≠ C)
        (omitPeg C) (fun _ _ _ _ e => omit_inj ‹_› ‹_› e) (fun _ => A) ks pr.legal valid
      let rest := qs.erase C
      have staysOff {u : Fin (r+(q+1)+1)} (h : u ∈ rest) : u ≠ C := (nd.mem_erase_iff.mp h).1
      have uniq : (rest.map (omitPeg C)).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp_of_mem (fun hu hv ne eq => ne (omit_inj (staysOff hu) (staysOff hv) eq)) (nd.erase C)
      have src : omitPeg C A ∉ rest.map (omitPeg C) := by
        intro mem
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
        have same := omit_inj (staysOff hu) ca.symm eq
        exact noA (same ▸ List.mem_of_mem_erase hu)
      have lower := ih (omitPeg C A) (rest.map (omitPeg C)) (by
        simp [rest,List.length_erase_of_mem allowed,sz]) uniq src path leg (by
          intro d
          have eq := congrFun last d
          change run (fun _ => omitPeg C A) path d=omitPeg C (finish A ks (big d)) at eq
          exact List.mem_map.mpr ⟨_,nd.mem_erase_iff.mpr ⟨bottom _ (larger d),pr.evacuated _⟩,eq.symm⟩)
        (fun d => (counts d).symm ▸ cheap (big d))
      change n+FrameLevels.tet r ≤ FrameLevels.tet (r+q)+IntervalBound.tri (r+q+1)
      change b.val+1 ≤ IntervalBound.tri (r+q+1) at left
      have := b.isLt
      omega
    · have : n=0 := by omega
      simpa [this] using tet_shift r (q+1)

theorem four_two_empty {k : Nat} (A X : Fin (k+2)) (ax : A ≠ X) (xs : List (Move n (k+2)))
    (legal : LegalPath (fun _ => A) xs) (last : Evacuated (fun u => u ≠ A ∧ u ≠ X) (finish A xs))
    (cap : ∀ d, movesOf [d] xs ≤ 4) : n+1 ≤ FrameLevels.tet (k+1) := by
  have changeSize {p : Nat} (hp : p=1+k+1) (A : Fin p) (qs : List (Fin p)) (sz : qs.length=k)
      (nd : qs.Nodup) (noA : A ∉ qs) (ys : List (Move n p)) (leg : LegalPath (fun _ => A) ys)
      (endOn : Evacuated (fun u => u ∈ qs) (finish A ys)) (cheap : ∀ d, movesOf [d] ys ≤ 4) :
      n+1 ≤ FrameLevels.tet (k+1) := by
    subst p
    simpa only [Nat.add_comm 1 k,show FrameLevels.tet 1=1 by decide] using
      four_moves 1 k A qs sz nd noA ys leg endOn cheap
  obtain ⟨qs,sz,nd,noA,spec⟩ := other_pegs A X ax
  exact changeSize (by omega) A qs sz nd noA xs legal (fun d => (spec _).mpr (last d)) cap

private theorem delete_one (i : Nat) (A X : Fin (i+3)) (ax : A ≠ X) (xs : List (Move n (i+3)))
    (legal : LegalPath (fun _ => A) xs) (endOn : Evacuated (fun u => u ≠ A ∧ u ≠ X) (finish A xs))
    (d : Fin n) : Propagation.distance i n + 2*movesOf [d] xs ≤ 2*xs.length+1 := by
  let ds := (List.finRange n).erase d
  have nd : (List.finRange n).Nodup := (Grosu.ranks_sorted n).imp Fin.ne_of_lt
  have order : ds.Pairwise (· < ·) := (Grosu.ranks_sorted n).sublist (List.erase_sublist ..)
  obtain ⟨ys,leg,last,cost⟩ := project_selected ds.get (Essential.order_get ds order)
    (fun a => a != d) (fun j => by
      have ne := (nd.mem_erase_iff.mp (List.get_mem ds j)).1
      simpa using ne) _ xs legal
  have ev : EvacuationLength ds.length A X ys.length := ⟨ys,leg,fun j => by
    have eq := congrFun last j
    exact eq.symm ▸ endOn (ds.get j),rfl⟩
  have lower := tower_bound_at_evacuation ax ev (Propagation.tower_lower i (ds.length+1))
  have size : ds.length+1=n := by
    simp only [ds,List.length_erase_of_mem (fin_mem d),List.length_finRange]
    have := d.isLt; omega
  rw [size] at lower
  have total := List.length_eq_countP_add_countP (fun m : Move n (i+3) => m.1 == d) (l := xs)
  have yes : (fun m : Move n (i+3) => decide (m.1 ∈ [d])) = (fun m => m.1 == d) := by
    funext m; by_cases eq : m.1=d <;> simp [eq]
  have no : (fun m : Move n (i+3) => decide (¬(m.1 == d)=true))=(fun m => m.1 != d) := by
    funext m; by_cases eq : m.1=d <;> simp [eq]
  rw [no] at total
  rw [movesOf,yes]
  omega

/-- The true transfer distance goes up by at least ten at every step
strictly beyond the cubic boundary, without any FS optimality hypothesis. -/
theorem increment_ten (i n : Nat) (room : FrameLevels.tet (i+2) ≤ n) :
    Propagation.distance i n+10 ≤ Propagation.distance i (n+1) := by
  obtain ⟨A,X,xs,ax,best,cost⟩ := Propagation.evacuation_at_distance i n
  have high : ∃ d, 5 ≤ movesOf [d] xs := by
    apply Classical.byContradiction
    intro low
    have bound := four_two_empty A X ax xs best.legal best.evacuated
      (fun d => by have h : ¬5 ≤ movesOf [d] xs := fun hd => low ⟨d,hd⟩; omega)
    change n+1 ≤ FrameLevels.tet (i+2) at bound
    omega
  obtain ⟨d,hd⟩ := high
  have lower := delete_one i A X ax xs best.legal best.evacuated d
  omega

/-- An upper bound on the number of disks under a uniform per-disk cap. -/
def Capacity (p c K : Nat) := ∀ {n} (A X : Fin p) (xs : List (Move n p)), A ≠ X →
  LegalPath (fun _ => A) xs → Evacuated (fun u => u ≠ A ∧ u ≠ X) (finish A xs) →
  (∀ d, movesOf [d] xs ≤ c) → n ≤ K

theorem project_bound {c K h : Nat} (bound : Capacity p c K) (A X : Fin p) (ax : A ≠ X)
    (xs : List (Move n p)) (legal : LegalPath (fun _ => A) xs) (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (last : ∀ d, finish A xs (f d) ≠ A ∧ finish A xs (f d) ≠ X)
    (cap : ∀ d, movesOf [f d] xs ≤ c) : h ≤ K := by
  obtain ⟨ys,leg,endOn,_,counts⟩ := Essential.replay_counts f order (fun _ => True) id
    (fun _ _ _ _ e => e) (fun _ => A) xs legal (Essential.everywhere _ _ (by intros; trivial))
  apply bound A X ys ax leg _ (fun d => (counts d).symm ▸ cap d)
  intro d
  have eq : finish A ys d=finish A xs (f d) := congrFun endOn d
  rw [eq]; exact last d

/-- If a tower transfer uses at most c+2 moves per disk, at most p-2
of its smaller disks can exceed c moves before the largest first moves.
Each of these has just one remaining move to the common destination. -/
theorem tower_two_more {k c K : Nat} (bound : Capacity (k+2) c K)
    (A D : Fin (k+2)) (ad : A ≠ D) (xs : List (Move n (k+2)))
    (leg : LegalPath (fun _ => A) xs) (endOn : finish A xs=fun _ => D)
    (cap : ∀ d, movesOf [d] xs ≤ c+2) : n ≤ K+k+1 := by
  cases n with
  | zero => omega
  | succ n =>
    let b := Fin.last n
    have pos := positive_changes (c := fun _ => A) (ks := xs) b
      (by change A ≠ finish A xs b; rw [endOn]; exact ad)
    obtain ⟨m,mem,moved⟩ := List.countP_pos_iff.mp pos
    obtain ⟨pre,X,post,rfl,idle⟩ := first_disk_move b xs ⟨m,mem,by simpa using moved⟩
    obtain ⟨left,right⟩ := (legalPath_append ..).mp leg
    have src := run_stationary (fun _ => A) b pre idle
    have ax : A ≠ X := by simpa [src] using right.1.1
    have holes (d : Fin n) : finish A pre d.castSucc ≠ A ∧ finish A pre d.castSucc ≠ X := by
      simpa [src] using right.1.2 d.castSucc (Fin.castSucc_lt_last d)
    let sel (d : Fin n) := decide (movesOf [d.castSucc] pre ≤ c)
    let cheap := (List.finRange n).filter sel
    let other := (List.finRange n).filter (fun d => !sel d)
    have lo := project_bound bound A X ax pre left (fun j => (cheap.get j).castSucc)
      (fun i j lt => Essential.order_get cheap ((Grosu.ranks_sorted n).filter _) i j lt)
      (fun j => holes (cheap.get j))
      (fun j => of_decide_eq_true (List.mem_filter.mp (List.get_mem cheap j)).2)
    let tail := (b,X)::post
    have full : run (finish A pre) tail=fun _ => D := (run_append ..).symm.trans endOn
    have again := all_smaller_move_after_first_departure A X b pre post idle leg
      (fun i => ⟨b,Nat.le_refl _,by change finish A _ b=finish A _ i; rw [endOn]⟩)
    have once (d : Fin n) (hd : d ∈ other) : movesOf [d.castSucc] tail=1 := by
      have more : ¬movesOf [d.castSucc] pre ≤ c := by simpa [sel] using (List.mem_filter.mp hd).2
      have sum : movesOf [d.castSucc] pre+movesOf [d.castSucc] tail ≤ c+2 := by
        rw [←movesOf_append]; exact cap _
      obtain ⟨u,hu,eq⟩ := again d.castSucc (Fin.castSucc_lt_last _)
      have hp : 0 < movesOf [d.castSucc] tail :=
        List.countP_pos_iff.mpr ⟨u,List.mem_cons_of_mem _ hu,by simp [eq]⟩
      omega
    let peg (d : Fin n) := finish A pre d.castSucc
    have distinct : (other.map peg).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ((Grosu.ranks_sorted n).filter _)
      intro d e hd he lt eq
      have same := Grosu.one_move_unique right eq
        (show run (finish A pre) tail d.castSucc=run (finish A pre) tail e.castSucc by rw [full])
        (once d hd) (once e he)
      exact Fin.ne_of_lt (show d.castSucc < e.castSucc from lt) same
    obtain ⟨qs,sz,_,_,spec⟩ := other_pegs A X ax
    have hi := Grosu.distinct_count (other.map peg) qs distinct (fun u mem => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
      exact (spec _).mpr (holes d))
    rw [List.length_map,sz] at hi
    have sizes := List.length_eq_countP_add_countP sel (l := List.finRange n)
    have flip : (fun d => decide (¬sel d=true))=(fun d => !sel d) := by
      funext d; cases sel d <;> rfl
    simp only [List.length_finRange,List.countP_eq_length_filter,flip] at sizes
    change n=cheap.length+other.length at sizes
    change cheap.length ≤ K at lo
    omega

/-- Full transfers under the five-move cap have at most C(p,2)+p-2 disks. -/
theorem tower_five {k : Nat} (A D : Fin (k+2)) (ad : A ≠ D)
    (xs : List (Move n (k+2))) (leg : LegalPath (fun _ => A) xs)
    (endOn : finish A xs=fun _ => D) (cap : ∀ d, movesOf [d] xs ≤ 5) :
    n ≤ IntervalBound.tri (k+1)+k := by
  have three : Capacity (k+2) 3 (IntervalBound.tri (k+1)-1) := by
    intro w u v ys uv ly ey cy
    have := three_two_empty u v uv ys ly ey cy
    omega
  have := tower_two_more three A D ad xs leg endOn cap
  have one : 0 < IntervalBound.tri (k+1) := by
    rw [IntervalBound.tri_succ]; omega
  omega

theorem count_as_beq (d : Fin n) (xs : List (Move n p)) :
    movesOf [d] xs=xs.countP (fun m => m.1 == d) := by
  have eq : (fun m : Move n p => decide (m.1 ∈ [d]))=(fun m => m.1 == d) := by
    funext m; by_cases same : m.1=d <;> simp [same]
  rw [movesOf,eq]

/-- At the first and last move of the largest disk, every smaller disk
costs at most c on at least one of the two evacuation segments. -/
theorem tower_capacity {c K : Nat} (bound : Capacity p c K) (A D : Fin p) (ad : A ≠ D)
    (xs : List (Move n p)) (leg : LegalPath (fun _ => A) xs) (endOn : finish A xs=fun _ => D)
    (cap : ∀ d, movesOf [d] xs ≤ 2*c+1) : n ≤ 2*K+1 := by
  cases n with
  | zero => omega
  | succ n =>
    let b := Fin.last n
    have hit {u : Fin p} {ys : List (Move (n+1) p)} (ne : finish u ys b ≠ u) : Essential.Visits ys b := by
      have pos := positive_changes (c := fun _ => u) b ne.symm
      obtain ⟨m,hm,h⟩ := List.countP_pos_iff.mp pos
      exact ⟨m,hm,by simpa using h⟩
    obtain ⟨pre,X,tail,rfl,idle⟩ := first_disk_move b xs (hit (by rw [endOn]; exact ad.symm))
    let rest := (b,X)::tail
    obtain ⟨lp,rp⟩ := (legalPath_append ..).mp leg
    have leftPeg := run_stationary (fun _ => A) b pre idle
    have joined : run (run (fun _ => A) pre) rest=fun _ => D := (run_append ..).symm.trans endOn
    obtain ⟨back,lb,eb,_,counts⟩ := path_backwards_counts _ rest rp
    rw [joined] at lb eb
    obtain ⟨post,Y,mid,backSplit,idle₂⟩ := first_disk_move b back (hit (by
      change run (fun _ => D) back b ≠ D; rw [eb,leftPeg]; exact ad))
    have val := (legalPath_append ..).mp (backSplit ▸ lb)
    have rightPeg := run_stationary (fun _ => D) b post idle₂
    let sel (d : Fin n) := decide (movesOf [d.castSucc] pre ≤ c)
    let cheap := (List.finRange n).filter sel
    let other := (List.finRange n).filter (fun d => !sel d)
    have left := project_bound bound A X (by simpa [leftPeg] using rp.1.1) pre lp
      (fun j => (cheap.get j).castSucc)
      (fun i j lt => Essential.order_get cheap ((Grosu.ranks_sorted n).filter _) i j lt)
      (fun j => by simpa [leftPeg] using rp.1.2 (cheap.get j).castSucc (Fin.castSucc_lt_last _))
      (fun j => of_decide_eq_true (List.mem_filter.mp (List.get_mem cheap j)).2)
    have right := project_bound bound D Y (by simpa [rightPeg] using val.2.1.1) post val.1
      (fun j => (other.get j).castSucc)
      (fun i j lt => Essential.order_get other ((Grosu.ranks_sorted n).filter _) i j lt)
      (fun j => by simpa [rightPeg] using val.2.1.2 (other.get j).castSucc (Fin.castSucc_lt_last _)) (by
        intro j
        let d := (other.get j).castSucc
        have expensive : ¬movesOf [d] pre ≤ c := by
          simpa [sel,d] using (List.mem_filter.mp (List.get_mem other j)).2
        have total : movesOf [d] pre + movesOf [d] rest ≤ 2*c+1 := by
          rw [←movesOf_append]; exact cap d
        have eq : movesOf [d] back=movesOf [d] rest := by simp only [count_as_beq,counts]
        rw [backSplit,movesOf_append] at eq
        change movesOf [d] post ≤ c; omega)
    have sizes := List.length_eq_countP_add_countP sel (l := List.finRange n)
    have flip : (fun d => decide (¬sel d=true))=(fun d => !sel d) := by
      funext d; cases sel d <;> rfl
    simp only [List.length_finRange,List.countP_eq_length_filter,flip] at sizes
    change cheap.length ≤ K at left
    change other.length ≤ K at right
    change n=cheap.length+other.length at sizes
    omega

theorem flat_bound {α β : Type} (f : α → List β) (xs : List α) (K : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length*K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := h x List.mem_cons_self
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- Each final pile projects to a full transfer. -/
theorem capacity_double {k c K : Nat} (bound : Capacity (k+2) c K) :
    Capacity (k+2) (2*c+1) (k*(2*K+1)) := by
  intro n A X xs ax leg last cap
  obtain ⟨qs,sz,_,noA,spec⟩ := other_pegs A X ax
  let group (C : Fin (k+2)) := (List.finRange n).filter (fun d => finish A xs d == C)
  have each (C : Fin (k+2)) (hc : C ∈ qs) : (group C).length ≤ 2*K+1 := by
    let ds := group C
    obtain ⟨ys,hl,he,_,counts⟩ := Essential.replay_counts ds.get
      (Essential.order_get ds ((Grosu.ranks_sorted n).filter _)) (fun _ => True) id
      (fun _ _ _ _ e => e) (fun _ => A) xs leg (Essential.everywhere _ _ (by intros; trivial))
    exact tower_capacity bound A C (fun e => noA (e.symm ▸ hc)) ys hl
      (he.trans (funext (fun d => beq_iff_eq.mp (List.mem_filter.mp (List.get_mem ds d)).2)))
      (fun d => (counts d).symm ▸ cap _)
  have all := Grosu.distinct_count (List.finRange n) (qs.flatMap group) ((Grosu.ranks_sorted n).imp Fin.ne_of_lt)
    (fun d hd => List.mem_flatMap.mpr ⟨_,(spec _).mpr (last d),List.mem_filter.mpr ⟨hd,beq_self_eq_true _⟩⟩)
  rw [List.length_finRange] at all
  have total := flat_bound group qs (2*K+1) each
  rw [sz] at total; omega

/-- Starting with cap 3, this bounds the number of disks with fewer
than 4*2^h moves on an evacuation using k+2 pegs. -/
def limit (k : Nat) : Nat → Nat
  | 0 => IntervalBound.tri (k+1)-1
  | h+1 => k*(2*limit k h+1)

theorem dyadic_capacity (k h : Nat) : Capacity (k+2) (4*2^h-1) (limit k h) := by
  induction h with
  | zero =>
    intro n A X xs ax leg last cap
    have lower := three_two_empty A X ax xs leg last cap
    simp only [limit]; omega
  | succ h ih =>
    have eq : 4*2^(h+1)-1=2*(4*2^h-1)+1 := by
      have := Nat.two_pow_pos h
      rw [Nat.pow_succ]; omega
    rw [eq,limit]
    intro n A X xs
    exact capacity_double ih A X xs

theorem dyadic_increment (i h n : Nat) (enough : limit (i+1) h < n) :
    Propagation.distance i n + 8*2^h ≤ Propagation.distance i (n+1) := by
  obtain ⟨A,X,xs,ax,best,cost⟩ := Propagation.evacuation_at_distance i n
  have high : ∃ d, 4*2^h ≤ movesOf [d] xs := by
    apply Classical.byContradiction
    intro low
    have few := dyadic_capacity (i+1) h A X xs ax best.legal best.evacuated
      (fun d => by have : ¬4*2^h ≤ movesOf [d] xs := fun hd => low ⟨d,hd⟩; omega)
    omega
  obtain ⟨d,hd⟩ := high
  have lower := delete_one i A X ax xs best.legal best.evacuated d
  omega

/-- A single exact value above the move-cap bound certifies the rest of
its FS cell on the same peg count. -/
theorem exact_cell_tail (i h s e : Nat) (se : s ≤ e) (fit : e ≤ Propagation.width i (h+3))
    (room : limit (i+1) h < Propagation.start i (h+3)+s)
    (atStart : Propagation.distance i (Propagation.start i (h+3)+s)=Propagation.cost i (h+3) s) :
    Propagation.distance i (Propagation.start i (h+3)+e)=Propagation.cost i (h+3) e := by
  let N := Propagation.start i (h+3)+s
  have grow (j : Nat) : Propagation.distance i N+(8*2^h)*j ≤ Propagation.distance i (N+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := dyadic_increment i h (N+j) (Nat.lt_of_lt_of_le room (Nat.le_add_right _ _))
      rw [Nat.mul_succ,←Nat.add_assoc N j 1]
      omega
  have lower := grow (e-s)
  have eq : N+(e-s)=Propagation.start i (h+3)+e := by dsimp [N]; omega
  rw [eq,show Propagation.distance i N=Propagation.cost i (h+3) s from atStart] at lower
  have factor : 2^(h+3)=8*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  have sum : 8*2^h*s+8*2^h*(e-s)=8*2^h*e := by rw [←Nat.mul_add,show s+(e-s)=e by omega]
  have upper := (Propagation.distance_spec _ _).2 _ (Propagation.cell_plan _ _ _ fit).transfer
  simp only [Propagation.cost,factor] at lower upper ⊢
  omega

end Hanoi.MoveCapacity
