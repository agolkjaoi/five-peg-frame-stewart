import HanoiReplaySwitchLaunch
import HanoiReplaySlopes

/-! Project an interval to selected ranks and delete the unused peg.
The trace preserves the order of disk moves in both directions. This
lets us pull a visitor's first departure back to the original arm. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation

variable {n k p q : Nat} {c : Board n (p+2)} {Q : Fin (p+2)}
    {xs : List (Move n (p+2))} {ys : List (Move k (p+1))}
    {S : Fin n → Prop} {F : Fin k → Fin n}

inductive Trace (S : Fin n → Prop) (F : Fin k → Fin n) :
    List (Move n p) → List (Move k q) → Prop
  | nil : Trace S F [] []
  | drop {a xs ys} (no : ¬S a.1) (tail : Trace S F xs ys) : Trace S F (a::xs) ys
  | keep {a b xs ys} (yes : S a.1) (eq : F b.1 = a.1)
      (tail : Trace S F xs ys) : Trace S F (a::xs) (b::ys)

section
variable {as : List (Move n p)} {bs : List (Move k q)}

theorem Trace.length (tr : Trace S F as bs) : bs.length = work S as := by
  induction tr with
  | nil => rfl
  | drop no _ ih => simp [work,List.countP_cons,no] at ih ⊢; exact ih
  | keep yes _ _ ih => simp [work,List.countP_cons,yes] at ih ⊢; exact ih

theorem Trace.visits (tr : Trace S F as bs)
    (ord : ∀ i j, i < j → F i < F j) {j : Fin k} (mem : S (F j)) :
    Visits bs j ↔ Visits as (F j) := by
  induction tr with
  | nil => simp [Visits]
  | @drop a _ _ no _ ih =>
    rw [visits_cons,ih,or_iff_right (show a.1 ≠ F j from fun eq => no (eq ▸ mem))]
  | @keep a b _ _ yes eq _ ih =>
    have e : b.1 = j ↔ a.1 = F j := by
      have := ord b.1 j
      have := ord j b.1
      exact ⟨fun h => eq.symm.trans (congrArg F h),fun _ => by omega⟩
    rw [visits_cons,visits_cons,ih,e]

theorem Trace.cut {us vs : List (Move k q)} {b : Move k q}
    (tr : Trace S F as bs) (split : bs = us++b::vs) :
    ∃ a x z, as = x++a::z ∧ F b.1 = a.1 ∧ Trace S F x us ∧ Trace S F z vs := by
  induction tr generalizing us with
  | nil => simp at split
  | @drop a _ _ no _ ih =>
    obtain ⟨m,x,z,h,eq,front,back⟩ := ih split
    exact ⟨m,a::x,z,by rw [h]; rfl,eq,.drop no front,back⟩
  | @keep a d _ _ yes eq tr ih =>
    cases us with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at split
      obtain ⟨rfl,rfl⟩ := split
      exact ⟨a,[],_,rfl,eq,.nil,tr⟩
    | cons e us =>
      obtain ⟨rfl,h⟩ := List.cons.inj split
      obtain ⟨m,x,z,cut,src,front,back⟩ := ih h
      exact ⟨m,a::x,z,by rw [cut]; rfl,src,.keep yes eq front,back⟩

theorem Trace.departure {us vs : List (Move k q)} {j : Fin k} {D : Fin q}
    (tr : Trace S F as bs) (ord : ∀ i j, i < j → F i < F j)
    (mem : S (F j)) (split : bs = us++(j,D)::vs) (idle : ¬Visits us j) :
    ∃ x E z, as = x++(F j,E)::z ∧ ¬Visits x (F j) ∧ work S x = us.length := by
  obtain ⟨⟨a,E⟩,x,z,h,eq,front,_⟩ := tr.cut split
  change F j = a at eq
  subst a
  exact ⟨x,E,z,h,fun hit => idle ((front.visits ord mem).mpr hit),front.length.symm⟩
end

theorem trace_projection (ord : ∀ i j, i < j → F i < F j)
    (mem : ∀ i, S i ↔ ∃ j, F j = i)
    (leg : LegalPath c xs) (off : Avoids Q (word c xs)) (init : ∀ i, S i → c i ≠ Q) :
    ∃ ys : List (Move k (p+1)), Trace S F xs ys ∧
      LegalPath (omitPeg Q ∘ c ∘ F) ys := by
  induction xs generalizing c with
  | nil => exact ⟨[],.nil,trivial⟩
  | cons a xs ih =>
    rw [word] at off
    have dest := off.step.1.2
    obtain ⟨ys,tr,path⟩ := ih leg.2 off.step.2 (by
      intro i si
      by_cases eq : i = a.1 <;> simp [place,eq,dest,init i si])
    by_cases ha : S a.1
    · obtain ⟨j,eq⟩ := (mem _).mp ha
      have same (i) : F i = a.1 ↔ i = j := by
        have := ord i j
        have := ord j i
        exact ⟨fun _ => by omega,fun h => (congrArg F h).trans eq⟩
      have atQ (i) := init _ ((mem _).mpr ⟨i,rfl⟩)
      have update : omitPeg Q ∘ place c a.1 a.2 ∘ F =
          place (omitPeg Q ∘ c ∘ F) j (omitPeg Q a.2) := by
        funext i
        by_cases h : i = j <;> simp only [Function.comp_apply,place,same,h] <;> simp [h]
      rw [update] at path
      refine ⟨(j,omitPeg Q a.2)::ys,.keep ha eq tr,⟨?_,path⟩⟩
      simp only [Legal,Function.comp_apply,eq]
      refine ⟨fun h => leg.1.1 (omit_inj (init _ ha) dest h),?_⟩
      intro i lt
      have step := leg.1.2 (F i) (by rw [← eq]; exact ord i j lt)
      exact ⟨fun h => step.1 (omit_inj (atQ i) (init _ ha) h),
        fun h => step.2 (omit_inj (atQ i) dest h)⟩
    have same : place c a.1 a.2 ∘ F = c ∘ F := by
      funext j
      have neq : F j ≠ a.1 := fun h => ha ((mem _).mpr ⟨j,h⟩)
      simp [place,neq]
    rw [same] at path
    exact ⟨ys,.drop ha tr,path⟩

theorem Trace.split {a : Move n (p+2)} {us vs : List (Move n (p+2))}
    (tr : Trace S F (us++a::vs) ys) (keep : S a.1) :
    ∃ x b z, ys = x++b::z ∧ F b.1 = a.1 ∧ Trace S F us x ∧ Trace S F vs z := by
  induction us generalizing ys with
  | nil =>
    cases tr with
    | drop no _ => contradiction
    | @keep _ b _ _ _ eq back => exact ⟨[],b,_,rfl,eq,.nil,back⟩
  | cons d us ih =>
    cases tr with
    | drop no tail =>
      obtain ⟨x,b,z,h,eq,l,r⟩ := ih tail
      exact ⟨x,b,z,h,eq,.drop no l,r⟩
    | @keep _ e _ _ yes he tail =>
      obtain ⟨x,b,z,h,eq,l,r⟩ := ih tail
      exact ⟨e::x,b,z,by rw [h]; rfl,eq,.keep yes he l,r⟩

theorem transfer_slope (i t n : Nat) (prev : AllPrices i) :
    4*(2^(t+1)*n)+1 ≤ distance i n + 4*General.K i t + 2*(i+3) := by
  have lower : EssentialLowerBound n (i+3) (2^(t+1)*n - General.K i t) := by
    intro d us leg hit
    have := General.line i t (fun j _ => prev j) d us leg hit
    omega
  have := same_size i lower
  omega

/-- Changing slope at the projection cut. The half-slope intercept
is retained even at the first positive index. -/
theorem gate_slope (t : Nat) {r n a D X z : Nat} (rn : r ≤ n)
    (gate : distance 2 n + distance 1 (n-r) + 4*D ≤ 4*X)
    (paid : 2^(t+1)*r + towerChargeAt 1 t + z ≤ a+D+towerChargeAt 2 t) :
    2^(t+2)*n + towerChargeAt 1 (t+1) + z ≤ a+X+towerChargeAt 2 (t+1) := by
  have big := transfer_slope 2 t n five
  have small := transfer_slope 1 t (n-r) four
  have sum : 2^(t+1)*(n-r) + 2^(t+1)*r = 2^(t+1)*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel rn]
  have step := charge_difference 1 t
  rw [show 1+1=2 by rfl] at step
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc,step]
  unfold towerChargeAt at paid
  omega

/-- A linear bound that can be advanced across a gate. At the
bottom slope the predecessor is just the number of active disks. -/
def GateRule (u α β v γ δ : Nat) : Prop :=
  ∀ {r n a D X z : Nat}, r ≤ n →
    distance 2 n + distance 1 (n-r) + 4*D ≤ 4*X →
    u*r + α + z ≤ a+D+β → v*n + γ + z ≤ a+X+δ

theorem gate_power (t : Nat) :
    GateRule (2^(t+1)) (towerChargeAt 1 t) (towerChargeAt 2 t)
      (2^(t+2)) (towerChargeAt 1 (t+1)) (towerChargeAt 2 (t+1)) :=
  fun rn gate cost => gate_slope t rn gate cost

theorem gate_first : GateRule 1 0 1 2 0 5 := by
  intro r n a D X z rn gate paid
  have big := same_size 2 (show EssentialLowerBound n 5 n from fun c xs => Grosu.disk_count _ _ c xs)
  have small := same_size 1 (show EssentialLowerBound (n-r) 4 (n-r) from
    fun c xs => Grosu.disk_count _ _ c xs)
  omega

/-- S is selected on the original six pegs. Both predecessor
charges refer to that same six-peg path and its original ranks. -/
theorem traced_gate {u α β v γ δ a p z : Nat} (rule : GateRule u α β v γ δ) {c : Board n 6} {P Q X : Fin 6}
    {us vs : List (Move n 6)} {m : Fin k}
    (ord : ∀ i j, i < j → F i < F j) (mem : ∀ i, S i ↔ ∃ j, F j = i)
    (size : 4 ≤ k) (positive : 0 < a) (room : a ≤ m.val) (last : m.val+1 = k)
    (base : ∀ i, a ≤ i.val → c (F i) = P)
    (leg : LegalPath c (us++(F m,X)::vs)) (off : Avoids Q (word c (us++(F m,X)::vs)))
    (init : ∀ i, S i → c i ≠ Q) (idle : ¬Visits us (F m))
    (live : ∀ i, i.val < a → Visits (us++(F m,X)::vs) (F i))
    (now : u*a + α + z ≤ p + β)
    (later : ∀ d : Fin k, a ≤ d.val → d < m → ∀ x D y, us = x++(F d,D)::y →
      ¬Visits x (F d) → u*(d.val+1) + α + z ≤
        p + work S x + β) :
    v*k + γ + z ≤
      p + (work S us + work S vs) + δ := by
  have kept (j) : S (F j) := (mem _).mpr ⟨j,rfl⟩
  obtain ⟨ys,tr,path⟩ := trace_projection ord mem leg off init
  obtain ⟨x,⟨j,T⟩,y,split,eq,l,r⟩ := tr.split (kept m)
  change F j = F m at eq
  have jm : j = m := by
    have := ord j m
    have := ord m j
    omega
  subst j
  rw [split] at path
  have full : LegalPath (omitPeg Q ∘ c ∘ F) ((x++[(m,T)])++y) := by simpa
  have waiting (i : Fin k) (hi : a ≤ i.val) : (omitPeg Q ∘ c ∘ F) i = omitPeg Q P :=
    congrArg _ (base _ hi)
  have no : ¬Visits x m := fun h => idle ((l.visits ord (kept m)).mp h)
  have active : GrosuCut.Covers a ((x++[(m,T)])++y) := by
    intro i hi
    have v := (tr.visits ord (kept i)).mpr (live i hi)
    simpa [split] using v
  rcases Tail.gate_step (i := 1) positive room last waiting full no active
    (Tail.sharp_five size) with ready|⟨d,ge,lt,h,D,b,cut,fix,bound⟩
  · rw [show 1+1=2 by decide] at ready
    apply rule (r := a) (D := 0) (by omega)
    · rw [← l.length,← r.length]; omega
    simpa using now
  obtain ⟨v,E,w,hv,notYet,len⟩ := l.departure ord (kept d) cut fix
  have cost := later d ge lt v E w hv notYet
  rw [show 1+1=2 by decide] at bound
  rw [len] at cost
  exact rule (by omega) (by rw [← l.length,← r.length]; omega) cost

end Hanoi.Replay.Switch
