import HanoiReplayAsymmetric

/-! Reducing the asymmetric stage to the case of a small packet on
three common pegs, followed by opposite exclusive owners. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n t : Nat} {P Q B : Fin 6} {S : List (Fin 6)}
  {c : Board n 6} {as bs rs : List (Move n 6)} {a b : Arm 6}
  {L R U V W Z : Word 6}

structure Common (P Q B : Fin 6) (S : List (Fin 6)) : Prop where
  ne : P ≠ Q
  bp : B ≠ P
  bq : B ≠ Q
  nd : S.Nodup
  size : S.length = 3
  mem : ∀ i, i ∈ S ↔ i ≠ P ∧ i ≠ Q ∧ i ≠ B

theorem common_pegs (ne : P ≠ Q) (bp : B ≠ P) (bq : B ≠ Q) :
    ∃ S, Common P Q B S := by
  let D := List.finRange 6
  have nd : D.Nodup := (Grosu.ranks_sorted 6).imp Fin.ne_of_lt
  have all (i : Fin 6) : i ∈ D := List.mem_iff_get.mpr ⟨⟨i.val,by simp [D]⟩,by simp [D]⟩
  have q : Q ∈ D.erase P := nd.mem_erase_iff.mpr ⟨ne.symm,all _⟩
  have b : B ∈ (D.erase P).erase Q :=
    (nd.erase _).mem_erase_iff.mpr ⟨bq,nd.mem_erase_iff.mpr ⟨bp,all _⟩⟩
  refine ⟨((D.erase P).erase Q).erase B,ne,bp,bq,((nd.erase _).erase _).erase _,?_,?_⟩
  · rw [List.length_erase_of_mem b,List.length_erase_of_mem q,
        List.length_erase_of_mem (all P),List.length_finRange]
  intro i
  rw [((nd.erase _).erase _).mem_erase_iff,(nd.erase _).mem_erase_iff,nd.mem_erase_iff]
  exact ⟨fun ⟨ib,iq,ip,_⟩ => ⟨ip,iq,ib⟩,fun ⟨ip,iq,ib⟩ => ⟨ib,iq,ip,all i⟩⟩

theorem Common.out (m : Common P Q B S) : P ∉ S ∧ Q ∉ S ∧ B ∉ S :=
  ⟨fun x => ((m.mem _).mp x).1 rfl,fun x => ((m.mem _).mp x).2.1 rfl,
    fun x => ((m.mem _).mp x).2.2 rfl⟩

private theorem divide_sublist {α : Type} {u v w : List α} (sub : w.Sublist (u++v)) :
    ∃ x y, w = x++y ∧ x.Sublist u ∧ y.Sublist v := by
  induction u generalizing w with
  | nil => exact ⟨[],w,rfl,.refl _,sub⟩
  | cons a u ih =>
    rw [List.cons_append] at sub
    cases sub with
    | cons _ sub =>
      obtain ⟨x,y,rfl,l,r⟩ := ih sub
      exact ⟨x,y,rfl,l.cons _,r⟩
    | cons₂ _ sub =>
      obtain ⟨x,y,rfl,l,r⟩ := ih sub
      exact ⟨a::x,y,rfl,l.cons₂ _,r⟩

/-- After projecting the arm, exactly the part of the retained word
that came from the paid prefix must remain forbidden. -/
theorem prepared_split {i : Nat}
    (sub : V.Sublist (L++W)) (play : Plays i (U++V)) (ne : P ≠ Q)
    (op : Avoids P (U++V)) (oq : Avoids Q U) (away : Avoids Q L) (t : Nat) :
    Score (2^(t+1)) W (2*2^(t+1)*i + ((L++W).length - V.length))
      (General.A 2 t + U.length + L.length) := by
  obtain ⟨x,y,rfl,sx,sy⟩ := divide_sublist sub
  rw [← List.append_assoc] at op play
  have h : Prepares i (U.length+x.length) (U++x) y W :=
    ⟨sy,play,⟨P,Q,ne,op,oq.append (away.sub sx)⟩,List.length_append⟩
  apply (prepared_arm (t := t) five h).weaken
  rw [List.length_append,List.length_append]
  have := sx.length_le
  have := sy.length_le
  omega

theorem short_prepared {i : Nat} (m : Common P Q B S)
    (play : Plays i (U++V)) (inside : Inside S U) (sub : V.Sublist Z)
    (rq : Avoids Q Z) (rb : Avoids B Z) (t : Nat) :
    Score (2^(t+1)) Z (2*2^(t+1)*i + (Z.length-V.length)) (General.A 1 t + U.length) := by
  have off := (inside B m.out.2.2).append (rb.sub sub)
  have aq := off.mapOmit ((inside Q m.out.2.1).append (rq.sub sub)) m.bq
  have ap := (inside B m.out.2.2).mapOmit (inside P m.out.1) m.bp
  have aug := play.omit off
  rw [List.map_append] at aug aq
  have diff : omitPeg B Q ≠ omitPeg B P :=
    fun e => m.ne (omit_inj m.bp.symm m.bq.symm e.symm)
  have prep : Prepares i U.length (U.map (renameEdge (omitPeg B)))
      (V.map (renameEdge (omitPeg B))) (V.map (renameEdge (omitPeg B))) :=
    ⟨.refl _,aug,⟨_,_,diff,aq,ap⟩,by simp⟩
  have sc := (prepared_arm (t := t) four prep).map (liftPeg B) (fun _ _ => lift_inj B)
  obtain ⟨d,ms,_,_,e⟩ := play
  rw [← e] at off
  have rest := off.restore
  rw [e,List.map_append,List.map_append] at rest
  rw [List.append_inj_right rest (by simp)] at sc
  apply sc.sub sub
  have := sub.length_le
  omega

theorem asymmetric_budget {credit : Nat} {X Y : Word 6}
    (m : Common P Q B S) (op : Avoids P (L++W)) (oq : Avoids Q L)
    (rq : Avoids Q Z) (rb : Avoids B Z)
    (left : Prep S a (L++W) U X) (right : Prep S b Z V Y)
    (fund : Virtual.Budget S t a b credit)
    (budget : 2*2^(t+1)*n + U.length + V.length + credit ≤
      2*2^(t+1)*(a.size+b.size) + ((L++W).length-X.length) + (Z.length-Y.length)) :
    General.Paid (2^(t+1)) (stagedCharge 0 t + L.length) n W Z := by
  obtain ⟨x,y,C,D,ex,ey,pay⟩ := fund
  have l : Plays x.size (C++U++X) :=
    ⟨_,_,x.legal,x.live,by change x.w = _; rw [ex.trace,left.trace,List.append_assoc]⟩
  have r : Plays y.size (D++V++Y) :=
    ⟨_,_,y.legal,y.live,by change y.w = _; rw [ey.trace,right.trace,List.append_assoc]⟩
  have cl : Inside S (C++U) := fun _ h => (ex.inside _ h).append (left.inside _ h)
  have dr : Inside S (D++V) := fun _ h => (ey.inside _ h).append (right.inside _ h)
  have lprice := prepared_split left.sub l m.ne
    ((cl _ m.out.1).append (op.sub left.sub)) (cl _ m.out.2.1) oq t
  have rprice := short_prepared m r dr right.sub rq rb t
  apply pair_of_scores lprice rprice
  rw [m.size,need,Nat.mul_add _ x.size] at pay
  simp only [List.length_append] at budget ⊢
  change _ ≤ _ + (General.A 2 t + towerChargeAt 1 t + L.length)
  have gap : General.A 1 t = towerChargeAt 1 t + General.K 0 (t+1) := free_charge 0 t
  omega

structure Stage (c : Board n 6) (as bs rs : List (Move n 6))
    (P Q B : Fin 6) (S : List (Fin 6)) : Prop extends Common P Q B S where
  left : LegalPath c (as++bs)
  right : LegalPath c rs
  op : Avoids P (word c (as++bs))
  oq : Avoids Q (word c as)
  rq : Avoids Q (word c rs)
  rb : Avoids B (word c rs)
  cover : ∀ i, Visits (as++bs) i ∨ Visits rs i

def GoalAt (t : Nat) (c : Board n 6) (as bs rs : List (Move n 6)) :=
  General.Paid (2^(t+1)) (stagedCharge 0 t + as.length) n
    (word (run c as) bs) (word c rs)

theorem Stage.assigned (h : Stage c as bs rs P Q B S)
    (assign : Assigned S n (word c (as++bs)) (word c rs)) (t : Nat) :
    GoalAt t c as bs rs := by
  obtain ⟨a,b,U,V,X,Y,l,r,sz,len,ready⟩ := assign
  have op := h.op
  rw [word_append] at op l len
  have pay := asymmetric_budget (n := n) h.toCommon op h.oq h.rq h.rb l r
    (ready.fund h.nd t) (by rw [sz]; omega)
  simpa only [length_word] using pay

theorem Stage.small (h : Stage c as bs rs P Q B S)
    (few : count (fun i => Visits (as++bs) i ∧ Visits rs i) ≤ 1) (t : Nat) :
    GoalAt t c as bs rs := by
  apply h.assigned _ t
  by_cases ex : ∃ i, Visits (as++bs) i ∧ Visits rs i
  · obtain ⟨i,x,y⟩ := ex
    have mem := (h.mem _).mpr ⟨h.op.start x,h.rq.start y,h.rb.start y⟩
    apply one_shared h.left h.right h.cover x y mem
    intro j v w
    apply Classical.byContradiction
    intro ne
    have := count_at_least_two (A := fun i => Visits (as++bs) i ∧ Visits rs i)
      (i := j) (j := i) ⟨v,w⟩ ⟨x,y⟩ ne
    omega
  exact disjoint S h.left h.right h.cover (fun i v w => ex ⟨i,v,w⟩)

theorem Stage.pay_retained {credit : Nat} {X : Fin n → Prop}
    (h : Stage c as bs rs P Q B S)
    (l : Virtual.Retain c (as++bs) X a) (r : Virtual.Retain c rs (Visits rs) b)
    (fund : Virtual.Budget S t a b credit)
    (bound : 2*2^(t+1)*n + credit ≤ 2*2^(t+1)*(count X+count (Visits rs))) :
    GoalAt t c as bs rs := by
  have op := h.op
  have sub := l.letters
  rw [word_append] at op sub
  have prepL : Prep S a _ [] a.w := ⟨rfl,fun _ _ => by simp [Avoids],sub⟩
  have prepR : Prep S b _ [] b.w := ⟨rfl,fun _ _ => by simp [Avoids],r.letters⟩
  have pay := asymmetric_budget (n := n) h.toCommon op h.oq h.rq h.rb prepL prepR fund
    (by rw [l.size,r.size]; simp only [List.length_nil]; omega)
  simpa only [length_word] using pay

theorem empty_budget {credit : Nat} (le : need t S.length ≤ credit) :
    Virtual.Budget S t a b credit :=
  ⟨a,b,[],[],.refl ..,.refl ..,by simp only [List.length_nil]; omega⟩

/-- The first owner is the arm on which g moves. Any smaller initial
resident of the common pegs is shared. -/
structure RightFirst (c : Board n 6) (xs rs : List (Move n 6)) (S : List (Fin 6))
    (g : Fin n) : Prop where
  mem : c g ∈ S
  idle : ¬Visits xs g
  below : ∀ i, i < g → c i ∈ S → Visits xs i ∧ Visits rs i

variable {g : Fin n}

theorem first_rank {A : Fin n → Prop} (ex : ∃ i, A i) :
    ∃ i, A i ∧ ∀ j, j < i → ¬A j := by
  obtain ⟨i,hi⟩ := ex
  have nn : ∃ k, ∃ j, A j ∧ j.val = k := ⟨_,i,hi,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,least⟩ := least_witness nn
  exact ⟨f,hf,fun j lt hj => Nat.not_lt_of_ge (least _ ⟨j,hj,rfl⟩) lt⟩

theorem Stage.orientation (h : Stage c as bs rs P Q B S)
    (no : ¬EarlierLeft c (as++bs) rs P Q B) :
    ∃ g, RightFirst c (as++bs) rs S g := by
  have hit : ∃ g, c g ∈ S ∧ ¬Visits (as++bs) g := by
    apply Classical.byContradiction
    intro miss
    apply no
    intro g idle p
    have v := (h.cover g).resolve_left idle
    exact False.elim (miss ⟨g,(h.mem _).mpr ⟨p,h.rq.start v,h.rb.start v⟩,idle⟩)
  obtain ⟨g,⟨mem,idle⟩,least⟩ := first_rank hit
  refine ⟨g,mem,idle,?_⟩
  intro i lt si
  refine ⟨Classical.byContradiction (fun nv => least i lt ⟨si,nv⟩),?_⟩
  apply Classical.byContradiction
  intro fixed
  apply no
  intro j nj pj
  have v := (h.cover j).resolve_left nj
  have sj := (h.mem _).mpr ⟨pj,h.rq.start v,h.rb.start v⟩
  have ge : ¬j < g := fun l => least j l ⟨sj,nj⟩
  exact ⟨i,by omega,fixed,((h.mem _).mp si).2⟩

/-- Retain one larger share as credit, erase the other shares on the
left, and use the protected slot beneath the first exclusive disk. -/
theorem Stage.high_share (h : Stage c as bs rs P Q B S)
    (first : RightFirst c (as++bs) rs S g)
    {i : Fin n} (x : Visits (as++bs) i) (y : Visits rs i) (lt : g < i) (t : Nat) :
    GoalAt t c as bs rs := by
  let X := fun j => ¬Visits rs j ∨ j = i
  obtain ⟨a,l⟩ := retain h.left (X := X) (fun j v =>
    v.elim (h.cover _).resolve_right (fun e => e.symm ▸ x))
  obtain ⟨b,r,_⟩ := retain_all h.right
  have slot := l.fixed h.left first.idle (T := S) (by
    intro j v jg mem
    have jx := first.below j jg mem
    exact v.elim (fun n => n jx.2) (fun e => by omega))
  have size : count X = count (fun j => ¬Visits rs j)+1 := by
    unfold X
    rw [count_add (fun j (n : ¬Visits rs j) (e : j = i) => n (e.symm ▸ y)),count_one]
  apply h.pay_retained (t := t) (credit := 2*2^(t+1)) l r
  · apply Virtual.Budget.more h.nd (by rw [h.size]; decide) first.mem slot
    apply empty_budget
    rw [List.length_erase_of_mem first.mem,h.size]
    change 2*2^(t+1)-1 ≤ _
    omega
  · rw [size,show count (fun j => ¬Visits rs j)+1 + count (Visits rs) = n+1 by
      have := count_compl (Visits rs); omega,Nat.mul_succ]
    exact Nat.le_refl _

/-- If the second slot after erasing all shares is still on the left,
two consecutive virtual towers pay the entire gap. -/
theorem Stage.second_slot (h : Stage c as bs rs P Q B S)
    (first : RightFirst c (as++bs) rs S g)
    (second : ∀ a : Arm 6, Virtual.Retain c (as++bs) (fun j => ¬Visits rs j) a →
      ∃ A ∈ S.erase (c g), Slot (S.erase (c g)) A a.c a.xs) (t : Nat) :
    GoalAt t c as bs rs := by
  obtain ⟨a,l⟩ := retain h.left (X := fun j => ¬Visits rs j)
    (fun j v => (h.cover _).resolve_right v)
  obtain ⟨b,r,_⟩ := retain_all h.right
  have slot := l.fixed h.left first.idle (T := S)
    (fun i v lt mem => v (first.below i lt mem).2)
  obtain ⟨A,mem,next⟩ := second a l
  apply h.pay_retained (t := t) (credit := 0) l r
  · apply Virtual.Budget.more h.nd (by rw [h.size]; decide) first.mem slot
    have sz : (S.erase (c g)).length = 2 := by rw [List.length_erase_of_mem first.mem,h.size]
    apply Virtual.Budget.more (h.nd.erase _) (by omega) mem next
    apply empty_budget
    rw [List.length_erase_of_mem mem,sz]
    exact Nat.le_refl _
  · rw [Nat.add_comm (count _),count_compl,Nat.add_zero]
    exact Nat.le_refl _

/-- On removing the first owner's peg, either another slot is available
or the next exclusive owner is the other arm. -/
def SecondLeft (c : Board n 6) (xs rs : List (Move n 6)) (S : List (Fin 6))
    (g f : Fin n) :=
  c f ∈ S.erase (c g) ∧ ¬Visits rs f ∧
    ∀ i, i < f → c i ∈ S.erase (c g) → Visits xs i ∧ Visits rs i

theorem Stage.second (h : Stage c as bs rs P Q B S)
    (first : RightFirst c (as++bs) rs S g) (t : Nat) :
    GoalAt t c as bs rs ∨ ∃ f, SecondLeft c (as++bs) rs S g f := by
  let T := S.erase (c g)
  let A := fun i => c i ∈ T ∧ ¬(Visits (as++bs) i ∧ Visits rs i)
  by_cases ex : ∃ i, A i
  · obtain ⟨f,⟨mem,own⟩,low⟩ := first_rank ex
    have below : ∀ i, i < f → c i ∈ T → Visits (as++bs) i ∧ Visits rs i :=
      fun i lt si => Classical.byContradiction (fun no => low i lt ⟨si,no⟩)
    by_cases x : Visits (as++bs) f
    · exact .inr ⟨f,mem,fun v => own ⟨x,v⟩,below⟩
    left
    apply h.second_slot first _ t
    intro a l
    exact ⟨_,mem,l.fixed h.left x (fun i v lt mi => v (below i lt mi).2)⟩
  left
  apply h.second_slot first _ t
  intro a l
  have len : T.length = 2 := by unfold T; rw [List.length_erase_of_mem first.mem,h.size]
  have any : ∃ A, A ∈ T := by
    cases e : T with
    | nil => rw [e] at len; contradiction
    | cons i is => exact ⟨i,List.mem_cons_self⟩
  obtain ⟨i,mem⟩ := any
  exact ⟨i,mem,l.vacant (fun j v mj => ex ⟨j,mj,fun s => v s.2⟩)⟩

/-- The remaining corner has a single packet of shares strictly
smaller than both of the opposite exclusive residents. -/
structure Corner (t : Nat) (c : Board n 6) (as bs rs : List (Move n 6))
    (P Q B : Fin 6) (S : List (Fin 6)) (g f : Fin n) : Prop
    extends Stage c as bs rs P Q B S where
  first : RightFirst c (as++bs) rs S g
  next : SecondLeft c (as++bs) rs S g f
  order : g < f
  small : ∀ i, Visits (as++bs) i → Visits rs i → i < g
  min_size : 2 ≤ count (fun i => Visits (as++bs) i ∧ Visits rs i)
  max_size : count (fun i => Visits (as++bs) i ∧ Visits rs i) ≤ t+2

def CornerPrice (t : Nat) :=
  ∀ {n} {c : Board n 6} {as bs rs : List (Move n 6)} {P Q B} {S} {g f},
    Corner t c as bs rs P Q B S g f → GoalAt t c as bs rs

theorem short_of_corner (corner : CornerPrice t) : ShortStage 0 t := by
  intro n c as bs rs P Q B ne bp bq leg right op oq rq rb cover few
  obtain ⟨S,m⟩ := common_pegs ne bp bq
  have h : Stage c as bs rs P Q B S := ⟨m,leg,right,op,oq,rq,rb,cover⟩
  have upper := (short_six_iff t _).mp few
  by_cases small : count (fun i => Visits (as++bs) i ∧ Visits rs i) ≤ 1
  · exact h.small small t
  by_cases before : EarlierLeft c (as++bs) rs P Q B
  · exact earlier_left ne bp bq leg right op oq rq rb cover upper before
  obtain ⟨g,first⟩ := h.orientation before
  by_cases ex : ∃ i, Visits (as++bs) i ∧ Visits rs i ∧ g < i
  · obtain ⟨i,x,y,lt⟩ := ex
    exact h.high_share first x y lt t
  rcases h.second first t with done | ⟨f,next⟩
  · exact done
  have gf : g < f := by
    have neq : f ≠ g := fun e => (m.nd.mem_erase_iff.mp next.1).1 (congrArg c e)
    have ng : ¬f < g := fun l =>
      next.2.1 (first.below f l (List.erase_subset next.1)).2
    omega
  apply corner (g := g) (f := f) (S := S) (P := P) (Q := Q) (B := B)
  refine ⟨h,first,next,gf,?_,by omega,upper⟩
  intro i x y
  have neq : i ≠ g := fun e => first.idle (e ▸ x)
  have ng : ¬g < i := fun l => ex ⟨i,x,y,l⟩
  omega

open Propagation

theorem six_fs_of_corner (cap : SlotCapacity.FiveCap)
    (corner : ∀ t, 1 ≤ t → CornerPrice t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_switch cap (fun t pos => short_of_corner (corner t pos)) schedules n

end Hanoi.Replay.Switch
