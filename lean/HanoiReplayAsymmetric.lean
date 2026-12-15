import HanoiReplaySwitchPrice

/-! Folding unused pegs and transferring a four-peg replay estimate to
an asymmetric pair. The long arm is represented by its visited disks only
while working on the folded board. -/
namespace Hanoi.Replay.Switch
open Essential General

variable {n k p q : Nat}

def sendMoves (F : Fin p → Fin q) (xs : List (Move n p)) : List (Move n q) :=
  xs.map fun a => (a.1,F a.2)

@[simp] theorem visits_send (F : Fin p → Fin q) (xs : List (Move n p)) (i : Fin n) :
    Visits (sendMoves F xs) i ↔ Visits xs i := by
  induction xs with
  | nil => simp [sendMoves,Visits]
  | cons a xs ih =>
    change Visits ((a.1,F a.2) :: sendMoves F xs) i ↔ _
    rw [visits_cons,visits_cons,ih]

@[simp] theorem length_send (F : Fin p → Fin q) (xs : List (Move n p)) :
    (sendMoves F xs).length = xs.length := List.length_map _

def foldPeg (B Q x : Fin (k+2)) : Fin (k+1) :=
  if x = B then omitPeg B Q else omitPeg B x

section Fold
variable {B P Q x y : Fin (k+2)} {c : Board n (k+2)} {xs : List (Move n (k+2))}

theorem fold_unique (bq : B ≠ Q) (xb : x ≠ B) (xq : x ≠ Q) (eq : foldPeg B Q y = foldPeg B Q x) :
    y = x := by
  have qb := bq.symm
  by_cases yb : y = B
  · subst y
    exact False.elim (xq (omit_inj qb xb (by simpa [foldPeg,xb] using eq)).symm)
  exact omit_inj yb xb (by simpa [foldPeg,yb,xb] using eq)

theorem fold_place (B Q : Fin (k+2)) (c : Board n (k+2)) (i : Fin n) (a : Fin (k+2)) :
    foldPeg B Q ∘ place c i a = place (foldPeg B Q ∘ c) i (foldPeg B Q a) := by
  funext j
  by_cases h : j = i <;> simp [place,h]

theorem fold_path (bq : B ≠ Q) (leg : LegalPath c xs)
    (ob : Avoids B (word c xs)) (oq : Avoids Q (word c xs)) :
    LegalPath (foldPeg B Q ∘ c) (sendMoves (omitPeg B) xs) ∧
    word (foldPeg B Q ∘ c) (sendMoves (omitPeg B) xs) =
      (word c xs).map (renameEdge (omitPeg B)) := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl⟩
  | cons a xs ih =>
    rw [word] at ob oq
    obtain ⟨⟨sb,db⟩,tb⟩ := ob.step
    obtain ⟨⟨sq,dq⟩,tq⟩ := oq.step
    have dst : foldPeg B Q a.2 = omitPeg B a.2 := if_neg db
    have src : (foldPeg B Q ∘ c) a.1 = omitPeg B (c a.1) := if_neg sb
    have head : Legal (foldPeg B Q ∘ c) (a.1,omitPeg B a.2) := by
      rw [← dst]
      refine ⟨fun e => leg.1.1 (fold_unique bq db dq e),?_⟩
      intro j lt
      exact ⟨fun e => (leg.1.2 j lt).1 (fold_unique bq sb sq e),
        fun e => (leg.1.2 j lt).2 (fold_unique bq db dq e)⟩
    have tail := ih leg.2 tb tq
    rw [fold_place,dst] at tail
    refine ⟨⟨head,tail.1⟩,?_⟩
    change word _ ((a.1,omitPeg B a.2)::sendMoves (omitPeg B) xs) = _
    rw [word,word,List.map_cons,rename_edge,src,tail.2]

theorem fold_lift (B Q : Fin (k+2)) (a : Fin (k+1)) :
    foldPeg B Q (liftPeg B a) = a := by
  rw [foldPeg,if_neg (lift_off B a)]
  exact lift_inj B (lift_omit _ _ (lift_off B a))

/-- The reverse direction only requires the shorter path to avoid the
merged peg. Its sources therefore still have unique preimages. -/
theorem unfold_path {ys : List (Move n (k+1))}
    (leg : LegalPath (foldPeg B Q ∘ c) ys)
    (off : Avoids (omitPeg B Q) (word (foldPeg B Q ∘ c) ys))
    (away : Avoids (omitPeg B P) (word (foldPeg B Q ∘ c) ys)) :
    LegalPath c (sendMoves (liftPeg B) ys) ∧
    Avoids Q (word c (sendMoves (liftPeg B) ys)) ∧
    Avoids P (word c (sendMoves (liftPeg B) ys)) := by
  induction ys generalizing c with
  | nil => exact ⟨trivial,by simp [sendMoves,word,Avoids],by simp [sendMoves,word,Avoids]⟩
  | cons a ys ih =>
    rw [word] at off away
    obtain ⟨⟨sq,dq⟩,tq⟩ := off.step
    obtain ⟨⟨sp,dp⟩,tp⟩ := away.step
    have sb : c a.1 ≠ B := fun e => sq (by simp [Function.comp_apply,e,foldPeg])
    have src : (foldPeg B Q ∘ c) a.1 = omitPeg B (c a.1) := if_neg sb
    have head : Legal c (a.1,liftPeg B a.2) := by
      refine ⟨fun e => leg.1.1 ((congrArg (foldPeg B Q) e).trans (fold_lift ..)),?_⟩
      intro j lt
      exact ⟨fun e => (leg.1.2 j lt).1 (congrArg (foldPeg B Q) e),
        fun e => (leg.1.2 j lt).2 ((congrArg (foldPeg B Q) e).trans (fold_lift ..))⟩
    have eq : foldPeg B Q ∘ place c a.1 (liftPeg B a.2) =
        place (foldPeg B Q ∘ c) a.1 a.2 := by rw [fold_place,fold_lift]
    have tail := ih (c := place c a.1 (liftPeg B a.2))
      (by rw [eq]; exact leg.2) (by rw [eq]; exact tq) (by rw [eq]; exact tp)
    have dst : omitPeg B (liftPeg B a.2) = a.2 := lift_inj B (lift_omit _ _ (lift_off B _))
    rw [src] at sq sp
    refine ⟨⟨head,tail.1⟩,?_,?_⟩
    · exact (Avoids.single (fun e => sq (congrArg (omitPeg B) e))
        (fun e => dq (dst.symm.trans (congrArg (omitPeg B) e)))).append tail.2.1
    · exact (Avoids.single (fun e => sp (congrArg (omitPeg B) e))
        (fun e => dp (dst.symm.trans (congrArg (omitPeg B) e)))).append tail.2.2
end Fold

variable {t : Nat}

/-- A legal extra preparation that adds exactly one disk to the long
arm, at a price matched by the short arm. -/
def Extra (c : Board n p) (xs : List (Move n p)) (P Q : Fin p) (H : Nat) :=
  ∃ us, LegalPath c us ∧ Avoids P (word c us) ∧ Avoids Q (word c us) ∧
    us.length = H+1 ∧ count (Visits (us++xs)) = count (Visits xs)+1

section Smaller
variable {c : Board n 5} {xs ys : List (Move n 5)} {P Q : Fin 5}

theorem extra_of_gather {f g : Fin n} (h : RightData t c xs ys P Q f g)
    {us : List (Move n 5)} (ga : Gather (Shared xs ys) c P Q (c f) us) :
    Extra c xs P Q us.length := by
  obtain ⟨J,out,ji,jt⟩ := thirdOutside P Q (c f) (c g)
  have step := h.prepare us ga out ji jt
  have held := ga.fixed (i := g) (fun s => h.outerR.1 s.1)
  obtain ⟨op,oq⟩ := ga.clean (fun i s => ⟨h.startL s.1,h.offR.start s.2⟩)
  refine ⟨us++[(g,J)],(legalPath_append ..).mpr ⟨ga.legal,step,trivial⟩,?_,?_,by simp,?_⟩
  · rw [word_append,word,word,held]
    exact op.append (Avoids.single h.rightOut.1 out.1)
  · rw [word_append,word,word,held]
    exact oq.append (Avoids.single h.rightOut.2 out.2)
  rw [← count_one g,← count_add (fun i (v : Visits xs i) (e : i = g) => h.outerR.1 (e ▸ v))]
  apply count_congr
  intro i
  rw [visits_append,visits_append,show Visits [(g,J)] i ↔ i = g by simp [Visits,eq_comm]]
  have sub : Visits us i → Visits xs i := by
    rintro ⟨d,hd,rfl⟩
    exact (ga.moves d hd).1.1
  exact ⟨fun v => v.elim (fun w => w.imp sub id) Or.inl,
    fun v => v.elim Or.inr (fun e => .inl (.inr e))⟩

theorem firstExt {c : Board n 5} {ys : List (Move n 5)} {Q : Fin 5}
    (ex : ∃ i, Exterior c ys Q i) :
    ∃ f, Exterior c ys Q f ∧ ∀ i, Exterior c ys Q i → f ≤ i := by
  obtain ⟨i,hi⟩ := ex
  have nn : ∃ k, ∃ j, Exterior c ys Q j ∧ j.val = k := ⟨_,i,hi,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,least⟩ := least_witness nn
  exact ⟨f,hf,fun j hj => least _ ⟨j,hj,rfl⟩⟩

/-- The left trajectory need not be legal on this board. Only its visits
and its initial avoidance of P enter the proof. -/
theorem smaller_price (ne : P ≠ Q) (right : LegalPath c ys)
    (offR : Avoids Q (word c ys)) (startL : ∀ {i}, Visits xs i → c i ≠ P)
    (cover : ∀ i, Visits xs i ∨ Visits ys i)
    (few : count (fun i => Visits xs i ∧ Visits ys i) ≤ t+2)
    (before : ∀ g, Exterior c xs P g → ∃ f, f < g ∧ Exterior c ys Q f) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) ∨
      ∃ H, Extra c xs P Q H ∧ Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  by_cases ex : ∃ i, Exterior c xs P i
  · obtain ⟨g,eg,firstR⟩ := firstExt ex
    obtain ⟨j,jg,ej⟩ := before g eg
    obtain ⟨f,ef,firstL⟩ := firstExt (c := c) (ys := ys) (Q := Q) ⟨j,ej⟩
    have fg : f < g := Nat.lt_of_le_of_lt (firstL _ ej) jg
    by_cases two : ∃ i, i < g ∧ Exterior c ys Q i ∧ c i ≠ c f
    · obtain ⟨i,ig,ei,apart⟩ := two
      exact .inl (towerFourOff t (twoBlocked_tower ne right offR startL cover
        ef ei eg firstR fg ig apart) offR)
    have h : RightData t c xs ys P Q f g :=
      ⟨ne,right,offR,startL,cover,few,ef,eg,firstL,firstR,fg,
        fun i ig ei => Classical.byContradiction (fun d => two ⟨i,ig,ei,d⟩)⟩
    by_cases big : ∃ i, Shared xs ys i ∧ f < i
    · exact .inl (mixed_price.large_right h big)
    have small : ∀ i, Shared xs ys i → i < f := by
      intro i s
      have a : ¬f < i := fun l => big ⟨i,s,l⟩
      have b : i ≠ f := fun e => ef.1 (e ▸ s.2)
      omega
    obtain ⟨H,cost,short⟩ := h.shortest small
    obtain ⟨us,ga,len⟩ := cost.1
    exact .inr ⟨H,len ▸ extra_of_gather h ga,mixed_price.small_right h small H cost short⟩
  left
  apply towerFourOff t (A := P) _ offR
  exact towerGroup _ _ _ right (fun i hi => (cover i).resolve_left hi) P
    (fun i hi ni => False.elim (ex ⟨i,hi,ni⟩))

end Smaller

section Larger
variable {c : Board n 6} {as bs rs xs : List (Move n 6)} {P Q B : Fin 6}

theorem extra_lift {H : Nat}
    (extra : Extra (foldPeg B Q ∘ c) (sendMoves (omitPeg B) xs) (omitPeg B P) (omitPeg B Q) H) :
    Extra c xs P Q H := by
  obtain ⟨us,leg,op,oq,len,num⟩ := extra
  obtain ⟨leg',oq',op'⟩ := unfold_path leg oq op
  refine ⟨_,leg',op',oq',by rwa [length_send],?_⟩
  have e : count (Visits (sendMoves (omitPeg B) xs)) = count (Visits xs) :=
    count_congr (visits_send _ _)
  rw [e] at num
  exact Eq.trans (count_congr (fun i => by rw [visits_append,visits_append,
    visits_send,visits_send])) num

theorem tower_charge (t : Nat) : towerChargeAt 1 t = towerCharge t := by
  have a := free_charge 0 t
  rw [free_constant,startFour,General.K] at a
  have k := three_exact (t+1)
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2] at k
  rw [show t+1+2 = t+3 by omega] at k
  have g := charge_gap t
  unfold freeCharge at g
  rw [a,Nat.add_assoc,k] at g
  exact Nat.add_right_cancel g

/-- The preparation on the original left arm is already sunk. Its
letters must not be selected by the replay. -/
theorem longer (t : Nat) (ne : P ≠ Q) (legal : LegalPath c (as++bs))
    (op : Avoids P (word c (as++bs))) (oq : Avoids Q (word c as)) :
    Score (2^(t+1)) (word (run c as) bs) (2*2^(t+1)*count (Visits (as++bs)))
      (General.A 2 t + as.length) := by
  have play := active _ _ legal
  rw [word_append] at op play
  have prep : Prepares _ as.length (word c as) (word (run c as) bs) (word (run c as) bs) :=
    ⟨.refl _,play,⟨P,Q,ne,op,oq⟩,length_word ..⟩
  simpa only [Nat.sub_self,Nat.add_zero] using prepared_arm (t := t) five prep

theorem longer_extra {H : Nat} (t : Nat) (ne : P ≠ Q) (legal : LegalPath c (as++bs))
    (op : Avoids P (word c (as++bs))) (oq : Avoids Q (word c as))
    (extra : Extra c (as++bs) P Q H) :
    Score (2^(t+1)) (word (run c as) bs) (2*2^(t+1)*(count (Visits (as++bs))+1))
      (General.A 2 t + ((H+1)+as.length)) := by
  obtain ⟨us,lu,pu,qu,len,num⟩ := extra
  obtain ⟨vs,lv,last,w,seen⟩ := backwards _ _ lu
  have lenV : vs.length = H+1 := by
    have h := congrArg List.length w
    simpa only [length_word,List.length_reverse,len] using h
  have leg : LegalPath (run c us) (vs++as++bs) := by
    rw [List.append_assoc]
    exact (legalPath_append ..).mpr ⟨lv,by rwa [last]⟩
  have offP : Avoids P (word (run c us) (vs++as++bs)) := by
    rw [List.append_assoc,word_append,w,last]
    exact pu.reverse.append op
  have offQ : Avoids Q (word (run c us) (vs++as)) := by
    rw [word_append,w,last]
    exact qu.reverse.append oq
  have size : count (Visits (vs++as++bs)) = count (Visits (as++bs))+1 := by
    rw [List.append_assoc,← num]
    exact count_congr (fun i => by simp only [visits_append,seen])
  have s := longer t ne leg offP offQ
  rwa [size,run_append,last,List.length_append,lenV] at s

/-- Every right-only resident off P has a smaller left-only resident
on one of the three common pegs. This includes the vacuous case. -/
def EarlierLeft (c : Board n 6) (xs rs : List (Move n 6)) (P Q B : Fin 6) :=
  ∀ g, ¬Visits xs g → c g ≠ P → ∃ f, f < g ∧ ¬Visits rs f ∧ c f ≠ Q ∧ c f ≠ B

theorem earlier_left (ne : P ≠ Q) (bp : B ≠ P) (bq : B ≠ Q)
    (leg : LegalPath c (as++bs)) (right : LegalPath c rs)
    (op : Avoids P (word c (as++bs))) (oq : Avoids Q (word c as))
    (rq : Avoids Q (word c rs)) (rb : Avoids B (word c rs))
    (cover : ∀ i, Visits (as++bs) i ∨ Visits rs i)
    (few : count (fun i => Visits (as++bs) i ∧ Visits rs i) ≤ t+2)
    (early : EarlierLeft c (as++bs) rs P Q B) :
    General.Paid (2^(t+1)) (stagedCharge 0 t + as.length) n
      (word (run c as) bs) (word c rs) := by
  obtain ⟨ly,eq⟩ := fold_path bq right rb rq
  have off := rb.mapOmit rq bq
  rw [← eq] at off
  have diff : omitPeg B P ≠ omitPeg B Q := fun e => ne (omit_inj bp.symm bq.symm e)
  let xs := sendMoves (omitPeg B) (as++bs)
  let ys := sendMoves (omitPeg B) rs
  have start : ∀ {i}, Visits xs i → (foldPeg B Q ∘ c) i ≠ omitPeg B P := by
    intro i v e
    apply op.start ((visits_send _ _ _).mp v)
    exact fold_unique bq bp.symm ne (e.trans (if_neg bp.symm).symm)
  have all : ∀ i, Visits xs i ∨ Visits ys i := by simpa only [xs,ys,visits_send] using cover
  have size : count (fun i => Visits xs i ∧ Visits ys i) ≤ t+2 := by
    simpa only [xs,ys,visits_send] using few
  have before : ∀ g, Exterior (foldPeg B Q ∘ c) xs (omitPeg B P) g →
      ∃ f, f < g ∧ Exterior (foldPeg B Q ∘ c) ys (omitPeg B Q) f := by
    intro g eg
    obtain ⟨f,fg,fix,fq,fb⟩ := early g
      (fun v => eg.1 ((visits_send _ _ _).mpr v))
      (fun e => eg.2 (by simp [e,foldPeg,bp.symm]))
    refine ⟨f,fg,fun v => fix ((visits_send _ _ _).mp v),?_⟩
    intro e
    exact fq (omit_inj fb bq.symm (by simpa [foldPeg,fb] using e))
  have restore : (word (foldPeg B Q ∘ c) ys).map (renameEdge (liftPeg B)) = word c rs := by
    rw [eq,rb.restore]
  have num : count (fun i => ¬Visits xs i) = count (fun i => ¬Visits (as++bs) i) :=
    count_congr (fun i => not_congr (visits_send _ _ _))
  have total := count_compl (Visits (as++bs))
  have mul := congrArg (fun a => 2*2^(t+1)*a) total
  simp only [Nat.mul_add] at mul
  change General.Paid _ (General.A 2 t + towerChargeAt 1 t + as.length) _ _ _
  rw [tower_charge]
  rcases smaller_price diff ly off start all size before with full | ⟨H,extra,repay⟩
  · have y := Score.map full (liftPeg B) (fun _ _ => lift_inj B)
    rw [restore,num] at y
    exact pair_of_scores (longer t ne leg op oq) y (by omega)
  have y := Score.map repay (liftPeg B) (fun _ _ => lift_inj B)
  rw [restore,num] at y
  apply pair_of_scores (longer_extra t ne leg op oq (extra_lift extra)) y
  rw [Nat.mul_succ]
  omega

end Larger

end Hanoi.Replay.Switch
