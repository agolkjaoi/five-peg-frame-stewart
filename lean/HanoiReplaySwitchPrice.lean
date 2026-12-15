import HanoiReplayShift
import HanoiSixReplayConclusion

/-!
A switch reduction for the uncapped replay price on h+6 pegs.
The finite schedule estimates and the small-overlap asymmetric price
are separate hypotheses. Neither is assumed by the path constructions.
-/
namespace Hanoi.Replay.Switch
open Essential General

variable {h t n p r : Nat} {c : Board n p} {P Q B : Fin p}
    {xs ys pre post left : List (Move n p)} {f b : Fin n}

def towerChargeAt (i t : Nat) := General.K i t + (i+2)
def stagedCharge (h t : Nat) := General.A (h+2) t + towerChargeAt (h+1) t

theorem original_charge (h t : Nat) :
    charge (h+3) t = General.A (h+2) t + towerChargeAt (h+2) t := by
  rw [charge,General.A,towerChargeAt,step]
  omega

theorem free_charge (h t : Nat) :
    General.A (h+1) t = towerChargeAt (h+1) t + General.K h (t+1) := by
  rw [General.A,towerChargeAt,charge]
  omega

/-- The residual claim on the narrower arm. The preparation as is not
a source of selectable letters. Both arms are allowed to erase letters. -/
def ShortStage (h t : Nat) : Prop :=
  ∀ {m} (c : Board m (h+6)) (as bs rs : List (Move m (h+6))) (P Q B : Fin (h+6)),
    P ≠ Q → B ≠ P → B ≠ Q →
    LegalPath c (as++bs) → LegalPath c rs →
    Avoids P (word c (as++bs)) → Avoids Q (word c as) →
    Avoids Q (word c rs) → Avoids B (word c rs) →
    (∀ i, Visits (as++bs) i ∨ Visits rs i) →
    2*2^(t+1)*count (fun i => Visits (as++bs) i ∧ Visits rs i) < General.K h (t+1) →
    General.Paid (2^(t+1)) (stagedCharge h t + as.length) m
      (word (run c as) bs) (word c rs)

/-- The free prices suffice outside ShortStage. -/
theorem Staged.pay {P Q B : Fin (h+6)} {U L V : Word (h+6)}
    (s : Staged n P Q B U L V) (prev : AllPrices (h+2)) (lower : AllPrices (h+1))
    (short : ShortStage h t) :
    General.Paid (2^(t+1)) (stagedCharge h t + U.length) n L V := by
  obtain ⟨c,as,bs,rs,leg,lrs,rfl,rfl,rfl,cover⟩ := s.common
  have off := s.offL
  rw [← word_append] at off
  by_cases few : 2*2^(t+1)*count (fun i => Visits (as++bs) i ∧ Visits rs i) <
      General.K h (t+1)
  · rw [length_word]
    exact short c as bs rs _ _ _ s.private_ne s.thirdP s.thirdQ leg lrs off
      s.costOff s.offR s.barrier cover few
  have a := active c (as++bs) leg
  rw [word_append] at a
  have prep : Prepares _ (word c as).length (word c as) (word (run c as) bs)
      (word (run c as) bs) :=
    ⟨.refl _,a,⟨P,Q,s.private_ne,s.offL,s.costOff⟩,rfl⟩
  have x := prepared_arm (t := t) prev prep
  simp only [Nat.sub_self,Nat.add_zero] at x
  have rv := (active _ _ lrs).omit s.offR
  have o := s.offR.mapOmit s.barrier s.thirdQ.symm
  have y := Support.freeOff (line (h+1) t (fun j _ => lower j)) (by omega) (lower t) rv o
  have z := y.map (liftPeg Q) (fun _ _ => lift_inj Q)
  rw [s.offR.restore] at z
  apply pair_of_scores x z
  have ct := congrArg (fun a => 2*2^(t+1)*a) (count_union cover)
  simp only [Nat.mul_add] at ct
  unfold stagedCharge
  have rel := free_charge h t
  unfold General.A at rel
  omega

/-- The chosen orientation. f is the smallest exclusive common resident,
so every smaller common resident moves on both arms. -/
structure Oriented (c : Board n p) (left xs : List (Move n p)) (P Q : Fin p)
    (f : Fin n) : Prop where
  ne : P ≠ Q
  l : LegalPath c left
  q : LegalPath c xs
  offP : Avoids P (word c left)
  offQ : Avoids Q (word c xs)
  cover : ∀ i, Visits left i ∨ Visits xs i
  fixed : ¬Visits xs f
  fp : c f ≠ P
  fq : c f ≠ Q
  first : ∀ i, i < f → c i ≠ P → c i ≠ Q → Visits left i ∧ Visits xs i

theorem Oriented.below (o : Oriented c left xs P Q f) (le : r ≤ f.val)
    (i : Fin n) (lt : i.val < r) (no : ¬Visits xs i) : c i = Q := by
  have a := (o.cover i).resolve_right no
  exact Classical.byContradiction (fun h =>
    no (o.first i (by omega) (o.offP.start a) h).2)

theorem Oriented.shared (o : Oriented c left xs P Q f) (le : r ≤ f.val)
    (i : Fin n) (lo : Low xs r i) (op : c i ≠ P) : Visits left i :=
  (o.first i (Nat.lt_of_lt_of_le lo.1 le) op (o.offQ.start lo.2)).1

/-- Cost of a switch. The formulation keeps the full credit from
deleted left moves and uses no subtraction in the charge difference. -/
def Budget (h t : Nat) (xs left pre : List (Move n p)) (r : Nat) (J : Fin n → Prop)
    (W : Nat) : Prop :=
  2*2^(t+1)*(count (Low xs r) - count J) + W + towerChargeAt (h+1) t ≤
    2^(t+1)*count (Low xs r) + work (fun i => i.val < r) pre +
      work (fun i => ¬Keep xs r J i) left + towerChargeAt (h+2) t

/-- β splits pre into the copied and the rescheduled part. -/
def CanClear (h t : Nat) (c : Board n p) (xs left pre : List (Move n p))
    (r : Nat) (P Q B : Fin p) : Prop :=
  ∃ (J : Fin n → Prop) (start rest : List (Move n p)) (a : Nat),
    pre = start ++ rest ∧ (∀ i, J i → Low xs r i) ∧
    (∀ i, J i → ¬AtPeg c start i P) ∧
    Clearance J P Q B (run c start) (high r (run c start) rest) a ∧
    Budget h t xs left pre r J (work J start + a)

theorem skip (h t : Nat) (c : Board n p) (xs left pre : List (Move n p)) (r : Nat)
    (P Q B : Fin p) (room : 2^(t+1)*count (Low xs r) + towerChargeAt (h+1) t ≤
      work (fun i => i.val < r) pre + towerChargeAt (h+2) t) :
    CanClear h t c xs left pre r P Q B := by
  refine ⟨fun _ => False,[],pre,0,rfl,fun _ j => False.elim j,fun _ j => False.elim j,
    no_disks ..,?_⟩
  rw [Budget,count_none,Nat.sub_zero,Nat.mul_assoc]
  have zero : work (fun _ : Fin n => False) ([] : List (Move n p)) = 0 := rfl
  rw [zero]
  omega

theorem pay_at_cut {c : Board n (h+6)} {xs left pre post : List (Move n (h+6))}
    {P Q B : Fin (h+6)} (prev : AllPrices (h+2)) (lower : AllPrices (h+1))
    (short : ShortStage h t) (o : Oriented c left xs P Q f)
    (cut : Cut c xs P Q r pre post B) (le : r ≤ f.val)
    (clear : CanClear h t c xs left pre r P Q B) :
    General.Paid (2^(t+1)) (charge (h+3) t) n (word c left) (word c xs) := by
  obtain ⟨J,start,rest,a,rfl,inside,free,plan,budget⟩ := clear
  have below := o.below le
  obtain ⟨ys,cp⟩ := cut.copy below inside free plan
  have shared (i) (hi : J i) := o.shared le i (inside i hi)
    (fun e => free i hi ⟨[],start,rfl,e⟩)
  obtain ⟨U,len,stage⟩ := cut.shift o.ne o.l o.offP o.cover below shared cp
  apply cut.pay o.l o.offP inside len (stage.pay prev lower short)
  rw [original_charge,stagedCharge]
  unfold Budget at budget
  omega

/-- This test on the right arm alone is necessary before a schedule
is needed. In particular it is available for the size estimate at τ. -/
def ShortRight (h t : Nat) (c : Board n p) (left xs : List (Move n p)) : Prop :=
  ¬Score (2^(t+1)) (word c xs) (2*2^(t+1)*count (fun i => ¬Visits left i))
    (towerChargeAt (h+2) t)

theorem short_right {c : Board n (h+6)} {left xs : List (Move n (h+6))} {P : Fin (h+6)}
    (prev : AllPrices (h+2)) (leg : LegalPath c left) (off : Avoids P (word c left))
    (miss : ¬General.Paid (2^(t+1)) (charge (h+3) t) n (word c left) (word c xs)) :
    ShortRight h t c left xs := by
  intro y
  have x := Support.freeOff (line (h+2) t (fun j _ => prev j)) (by omega)
    (prev t) (active c left leg) off
  apply miss
  apply pair_of_scores x y
  rw [original_charge,General.A,← Nat.mul_add,count_compl]
  omega

/-- The remaining scheduling problem. No assumption of a failed
two-arm price is made. The empty choice has already been tested. -/
def Schedules (h t : Nat) : Prop :=
  ∀ {n} (c : Board n (h+6)) (left xs : List (Move n (h+6))) (P Q : Fin (h+6))
    (f b : Fin n) (pre mid post : List (Move n (h+6))) (r : Nat) (B : Fin (h+6)),
    Oriented c left xs P Q f → Obstructed t c left xs P Q →
    ShortRight h t c left xs → Located c xs P Q f b pre mid post r B →
    work (fun i => i.val < r) (pre ++ mid) + towerChargeAt (h+2) t <
      2^(t+1)*count (Low xs r) + towerChargeAt (h+1) t →
    CanClear h t c xs left (pre ++ mid) r P Q B

theorem oriented_price {c : Board n (h+6)} {xs left : List (Move n (h+6))}
    {P Q : Fin (h+6)} (prev : AllPrices (h+2)) (lower : AllPrices (h+1))
    (short : ShortStage h t) (schedules : Schedules h t)
    (o : Oriented c left xs P Q f) (obs : Obstructed t c left xs P Q) :
    General.Paid (2^(t+1)) (charge (h+3) t) n (word c left) (word c xs) := by
  apply Classical.byContradiction
  intro miss
  have small := short_right prev o.l o.offP miss
  obtain ⟨b,pre,mid,post,r,B,loc⟩ := locate o.q o.offQ o.fixed o.fp o.fq
  apply miss
  apply pay_at_cut prev lower short o loc.cut (Nat.le_trans loc.bound loc.upper)
  by_cases room : 2^(t+1)*count (Low xs r) + towerChargeAt (h+1) t ≤
      work (fun i => i.val < r) (pre ++ mid) + towerChargeAt (h+2) t
  · exact skip _ _ _ _ _ _ _ _ _ _ room
  exact schedules _ _ _ _ _ _ _ _ _ _ _ _ o obs small loc (Nat.lt_of_not_ge room)

/-- Choose the least exclusive disk on a common peg, in either orientation.
The existence of such a disk follows from the virtual-tower obstruction. -/
theorem orient (obs : Obstructed t c left xs P Q) (ne : P ≠ Q)
    (lx : LegalPath c left) (ly : LegalPath c xs)
    (ox : Avoids P (word c left)) (oy : Avoids Q (word c xs))
    (cover : ∀ i, Visits left i ∨ Visits xs i) :
    ∃ f, Oriented c left xs P Q f ∨ Oriented c xs left Q P f := by
  obtain ⟨d,_,idle,dp,dq⟩ := exclusive_peg obs lx cover
  let exclusive (i : Fin n) := c i ≠ P ∧ c i ≠ Q ∧ (¬Visits left i ∨ ¬Visits xs i)
  obtain ⟨_,⟨f,rfl,fp,fq,e⟩,least⟩ := least_witness
    (A := fun r => ∃ i : Fin n, i.val = r ∧ exclusive i) ⟨_,d,rfl,dp,dq,.inr idle⟩
  have first (i : Fin n) (lt : i < f) (ip : c i ≠ P) (iq : c i ≠ Q) :
      Visits left i ∧ Visits xs i := by
    have good (bad : ¬Visits left i ∨ ¬Visits xs i) : False :=
      Nat.not_le_of_lt lt (least _ ⟨i,rfl,ip,iq,bad⟩)
    exact ⟨Classical.byContradiction (fun no => good (.inl no)),
      Classical.byContradiction (fun no => good (.inr no))⟩
  refine ⟨f,?_⟩
  rcases e with fixed | fixed
  · exact .inr ⟨ne.symm,ly,lx,oy,ox,fun i => (cover i).symm,fixed,fq,fp,
      fun i lt iq ip => (first i lt ip iq).symm⟩
  exact .inl ⟨ne,lx,ly,ox,oy,cover,fixed,fp,fq,first⟩

/-- Return all the way to the unrestricted pair price. No length,
number of disks or number of moves per disk is bounded. -/
theorem price (prev : AllPrices (h+2)) (lower : AllPrices (h+1))
    (short : ShortStage h t) (schedules : Schedules h t) : Price (h+3) t := by
  intro n c left xs P Q ne lx ly ox oy cover
  suffices result : General.Paid (2^(t+1)) (charge (h+3) t) n (word c left) (word c xs) by
    simpa only [General.Paid,length_word] using result
  apply Classical.byContradiction
  intro miss
  have obs := obstructed (i := h+1) (fun j _ => prev j) ne lx ly ox oy miss
  obtain ⟨f,o|o⟩ := orient obs ne lx ly ox oy cover
  · exact miss (oriented_price prev lower short schedules o obs)
  obtain ⟨i,j,X,Y,px,sx,py,sy,pay⟩ := oriented_price prev lower short schedules o obs.swap
  apply miss
  exact ⟨j,i,Y,X,py,sy,px,sx,by rw [Nat.add_comm j i]; omega⟩

theorem six_price (short : ShortStage 0 t) (schedules : Schedules 0 t) : Price 3 t :=
  price five four short schedules

open Propagation

/-- Conditional six-peg conclusion with the path extraction, projection,
preparation and return to the actual words discharged. -/
theorem six_fs_of_switch (cap : SlotCapacity.FiveCap)
    (short : ∀ t, 1 ≤ t → ShortStage 0 t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_positive cap (fun t pos => six_price (short t pos) (schedules t pos)) n

/-- The small-overlap test refers to the *new* pair, after activation.
For six pegs the largest overlap still requiring the asymmetric argument
is t+2, i.e. l-2 in the manuscript. -/
theorem short_six_iff (t z : Nat) :
    2*2^(t+1)*z < General.K 0 (t+1) ↔ z ≤ t+2 := by
  have k := three_exact (t+1)
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2] at k
  have inc : 2 ≤ 2*2^(t+1) := by have := Nat.two_pow_pos (t+1); omega
  rw [General.K]
  constructor
  · intro lt
    by_cases le : t+1+2 ≤ z
    · have := Nat.mul_le_mul_left (2*2^(t+1)) le; omega
    omega
  · intro le
    have := Nat.mul_le_mul_left (2*2^(t+1)) le
    rw [show t+1+2 = t+2+1 by omega,Nat.mul_succ] at k
    omega

/-- Identify the small shares on the actual rank set, without counting
low left-only disks that happen to have smaller indices. -/
def Shares (c : Board n p) (xs : List (Move n p)) (P : Fin p) (r : Nat) (i : Fin n) :=
  Low xs r i ∧ c i ≠ P

theorem Located.group_size {mid : List (Move n p)}
    (loc : Located c xs P Q f b pre mid post r B) :
    count (Low xs r) = count (Ordinary c xs P b) + count (Shares c xs P r) := by
  apply count_union_disjoint
  · intro i
    constructor
    · intro low
      by_cases onP : c i = P
      · exact .inl ⟨Nat.lt_of_lt_of_le low.1 loc.bound,low.2,onP⟩
      exact .inr ⟨low,onP⟩
    · rintro (z|z)
      · exact ⟨loc.ordinary i z,z.2.1⟩
      exact z.1
  · exact fun _ ordinary share => share.2 ordinary.2.2

/-- Each erased small share was active on the original left arm. Its
projection is an essential play on one fewer peg. This credit is in
addition to paying for the upper prefix, never a reuse of that prefix. -/
theorem erased_play {c : Board n (p+2)} {xs left : List (Move n (p+2))}
    {P Q : Fin (p+2)} {J : Fin n → Prop}
    (o : Oriented c left xs P Q f) (le : r ≤ f.val)
    (inside : ∀ i, J i → Shares c xs P r i) :
    ∃ V : Word (p+1), Plays (count (Shares c xs P r) - count J) V ∧
      V.length ≤ work (fun i => ¬Keep xs r J i) left := by
  let E := fun i => Shares c xs P r i ∧ ¬J i
  have eq : count (Shares c xs P r) = count E + count J := by
    apply count_union_disjoint
    · intro i
      by_cases h : J i
      · exact ⟨fun _ => .inr h,fun _ => inside i h⟩
      simp [E,h]
    · exact fun _ e j => e.2 j
  obtain ⟨as,proj⟩ := focusRanks E o.l
  have seen (i) : Visits as i := by
    have e : E ((ranks E).get i) := (members E _).mpr ⟨i,rfl⟩
    exact proj.hit _ (o.shared le _ e.1.1 e.1.2)
  have path : Plays (count E) (word (c ∘ (ranks E).get) as) := ⟨_,_,proj.legal,seen,rfl⟩
  obtain ⟨V,v,len⟩ := path.shrink (o.offP.sub proj.letters)
  rw [eq,Nat.add_sub_cancel]
  refine ⟨V,v,?_⟩
  have size := congrArg List.length len
  rw [List.length_map,length_word,proj.len] at size
  rw [size]
  exact work_mono (fun _ e k => e.2 (k.resolve_left (fun no => no e.1.1))) left

theorem six_erased_credit {c : Board n 6} {xs left : List (Move n 6)}
    {P Q : Fin 6} {J : Fin n → Prop}
    (o : Oriented c left xs P Q f) (le : r ≤ f.val)
    (inside : ∀ i, J i → Shares c xs P r i) (t : Nat) :
    2^(t+1)*(count (Shares c xs P r) - count J) ≤
      work (fun i => ¬Keep xs r J i) left + General.K 2 t := by
  obtain ⟨V,v,len⟩ := erased_play o le inside
  exact Nat.le_trans (Support.play (General.line 2 t (fun j _ => five j)) v)
    (Nat.add_le_add_right len _)

theorem level_five_constants :
    charge 3 1 = 194 ∧ stagedCharge 0 1 = 169 ∧
    towerChargeAt 2 1 = towerChargeAt 1 1 + 25 := by
  simp [charge,stagedCharge,towerChargeAt,General.A,General.K,threeDeficit,IntervalBound.tri]

end Hanoi.Replay.Switch
