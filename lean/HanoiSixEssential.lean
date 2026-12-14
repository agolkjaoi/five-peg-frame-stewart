import HanoiReplayFiveExact

/-! Six-peg essential paths. Above the shared-disk threshold the price
is unconditional. A price with a prescribed error only needs to be
proved below that threshold. Errors compose by doubling. -/
namespace Hanoi.SixEssential
open Essential Replay Propagation IntervalBound

def charge (t : Nat) := deficit (t+1) + 4

def Paid (t m err : Nat) (U V : Word 6) : Prop :=
  ∃ i j, ∃ X Y : Word 6, Plays i X ∧ X.Sublist U ∧ Plays j Y ∧ Y.Sublist V ∧
    2*2^(t+1)*m + X.length + Y.length ≤
      U.length + V.length + 2^(t+1)*(i+j) + (charge t + err)

/-- Free five-peg scores already include a credit for each shared disk. -/
theorem overlap {t m a b z err : Nat} {U V : Word 6} {P Q : Fin 6}
    (x : Plays a U) (y : Plays b V) (offL : Avoids P U) (offR : Avoids Q V)
    (union : a+b = m+z)
    (enough : 2^(t+2)*(tri (t+3)+1) ≤ 2^(t+2)*z+2+err) :
    Paid t m err U V := by
  have l := Support.freeOff (k := 4) (qFive.support t) (by decide) (qFive t) x offL
  have r := Support.freeOff (k := 4) (qFive.support t) (by decide) (qFive t) y offR
  apply pair_of_scores l r
  have eq := congrArg (fun k => 2*2^(t+1)*k) union
  simp only [Nat.mul_add] at eq
  have twice : 2*2^(t+1)=2^(t+2) := by rw [Nat.pow_succ 2 (t+1),Nat.mul_comm]
  rw [twice] at eq ⊢
  unfold charge
  rw [deficit]
  omega

def SmallOverlap (t err : Nat) : Prop :=
  ∀ {m} (c : Board m 6) (xs ys : List (Move m 6)) (P Q : Fin 6),
    P ≠ Q → LegalPath c xs → LegalPath c ys →
    Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    2^(t+2)*count (fun i => Visits xs i ∧ Visits ys i)+2+err <
      2^(t+2)*(tri (t+3)+1) →
    Paid t m err (word c xs) (word c ys)

theorem price {t err : Nat} (small : SmallOverlap t err) :
    PairPrice 6 (2^(t+1)) (charge t+err) := by
  intro m c xs ys P Q diff lx ly ax ay all
  have result : Paid t m err (word c xs) (word c ys) := by
    by_cases h : 2^(t+2)*(tri (t+3)+1) ≤
        2^(t+2)*count (fun i => Visits xs i ∧ Visits ys i)+2+err
    · exact overlap (active c xs lx) (active c ys ly) ax ay (count_union all) h
    · exact small c xs ys P Q diff lx ly ax ay all (Nat.lt_of_not_ge h)
  simpa only [Paid,length_word] using result

def sixK : Nat → Nat
  | 0 => 15
  | t+1 => 2*sixK t + charge t + 1

def loss (error : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 2*loss error t + error t

theorem six_support (error : Nat → Nat) (t : Nat)
    (h : ∀ j, j < t → SmallOverlap j (error j)) :
    Support 6 (2^(t+1)) (sixK t + loss error t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have z := Grosu.twice_minus_pairs n 5 c xs leg all
    change 2*n - 15 ≤ xs.length at z
    change 2*n ≤ xs.length + 15
    omega
  | succ t ih =>
    have s : Support 6 (2^(t+1)) (sixK t + loss error t) := ih (fun j hj => h j (by omega))
    rw [sixK,loss,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    rw [show 2*sixK t + charge t + 1 + (2*loss error t + error t) =
      2*(sixK t + loss error t) + (charge t + error t) + 1 by omega]
    intro n c xs leg all
    exact s.double (by decide) (price (h t (by omega))) c xs leg all

theorem sixK_exact (t : Nat) :
    4*sixK t + base 3 (t+3) + 11 = 2^(t+3)*start 3 (t+3) := by
  induction t with
  | zero => simp [sixK,base,start]
  | succ t ih =>
    change 4*sixK (t+1) + base 3 (t+3+1) + 11 = 2^(t+3+1)*start 3 (t+3+1)
    rw [sixK,charge,base,start,baseFive,startFive,Nat.mul_add (2^(t+3+1))]
    simp only [show 2+1=3 by decide]
    have line := deficit_exact (t+1)
    rw [show t+1+3=t+3+1 by omega] at line
    have twice : 2^(t+3+1)*start 3 (t+3) = 2*(2^(t+3)*start 3 (t+3)) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [twice]
    omega

/-- On the cell starting at S_(t+3), four times the essential cost
plus four times the accumulated price loss is at least F6 + 11. -/
theorem cell (error : Nat → Nat) (t e : Nat)
    (h : ∀ j, j < t → SmallOverlap j (error j))
    (c : Board (start 3 (t+3)+e) 6) (xs : List (Move (start 3 (t+3)+e) 6))
    (leg : LegalPath c xs) (all : ∀ i, Visits xs i) :
    cost 3 (t+3) e + 11 ≤ 4*(xs.length + loss error t) := by
  have paid := six_support error t h c xs leg all
  have line := sixK_exact t
  rw [Nat.mul_add] at paid
  have scale (x : Nat) : 2^(t+3)*x = 4*(2^(t+1)*x) := by
    rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]; ac_rfl
  rw [scale] at line
  rw [cost,scale]
  omega

def coarse (t : Nat) := 2^(t+2)*(tri (t+3)+1)-2

theorem coarse_cases (t : Nat) : SmallOverlap t (coarse t) := by
  intro m c xs ys P Q diff lx ly ax ay all bad
  unfold coarse at bad
  omega

theorem coarse_cell (t e : Nat)
    (c : Board (start 3 (t+3)+e) 6) (xs : List (Move (start 3 (t+3)+e) 6))
    (leg : LegalPath c xs) (all : ∀ i, Visits xs i) :
    cost 3 (t+3) e + 11 ≤ 4*(xs.length + loss coarse t) :=
  cell coarse t e (fun j _ => coarse_cases j) c xs leg all

end Hanoi.SixEssential
