import HanoiReplaySwitchStanding

/-! A separate allowance for each supporting line. When few disks
are moving, the previous line at half the slope already covers much
of the current prefix. The same estimate applies at every observation. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a l p x y h : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs : List (Move n 6)} {S : Fin n → Prop}

/-- A structurally recursive version of the four-peg constants. -/
def fourLine : Nat → Nat
  | 0 => 9
  | h+1 => 2*fourLine h + threeDeficit (h+1)

theorem fourLine_eq (h : Nat) : fourLine h = debit (h+1) := by
  induction h with
  | zero => simp [fourLine,debit,towerChargeAt,General.seed,IntervalBound.tri]
  | succ h ih =>
    rw [fourLine,ih,debit,debit,towerChargeAt,towerChargeAt,General.step,General.charge,General.K]
    omega

def jump : Nat → Nat
  | 0 => 3
  | h+1 => 2*fourLine h - 3

theorem jump_eq (h : Nat) :
    jump h + debit (h+1) + 2*allowance h = allowance (h+1) + 2*debit h := by
  cases h with
  | zero => simp [jump,debit,allowance,towerChargeAt,General.seed,IntervalBound.tri]
  | succ h =>
    rw [jump,fourLine_eq,debit,debit,allowance,allowance]
    unfold towerChargeAt
    rw [General.step 2,General.charge]
    omega

/-- The two adjacent supporting lines meet at this prefix cost,
with the current allowances included, plus one for strict deficit. -/
def lineCrossing (h x y : Nat) : Nat := jump h + y + 1 - 2*x

def updateLine (t h x y : Nat) : Nat :=
  max x (y - increment t (lineCrossing h x y))

theorem prefix_update {d w : Nat} (low : 2^h*d+debit h ≤ p+x+allowance h)
    (high : 2^(h+1)*d+debit (h+1) ≤ p+y+allowance (h+1))
    (charge : p+1 ≤ (2^(t+1)-1)*w) :
    2^(h+1)*d+debit (h+1) ≤ p+w+updateLine t h x y+allowance (h+1) := by
  let z := 2^(h+1)*d+debit (h+1)
  let b := p+y+allowance (h+1)-z
  change z ≤ _ at high ⊢
  have nn : 1 ≤ 2^(t+1)-1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos t; omega
  have pos : 0 < w := by
    by_cases e : w = 0
    · simp [e] at charge
    omega
  have big : b ≤ (2^(t+1)-1)*b := Nat.le_mul_of_pos_left _ nn
  have drop : increment t (lineCrossing h x y) ≤ w+b := by
    by_cases live : 0 < lineCrossing h x y
    · apply increment_le live
      rw [Nat.mul_add]
      have scale : z = 2*(2^h*d)+debit (h+1) := by
        unfold z
        rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      have := jump_eq h
      unfold lineCrossing
      unfold b at *
      omega
    have eq : lineCrossing h x y = 0 := by omega
    rw [eq,increment]
    simp
    omega
  unfold b at drop
  unfold updateLine
  omega

/-- A vector of allowances, indexed by slope exponent. -/
structure Lines (S : Fin n → Prop) (c : Board n 6) (Q : Fin 6)
    (front : List (Move n 6)) (p : Nat) (v : Nat → Nat) : Prop where
  starts : count (fun i => S i ∧ Visits front i) ≤ p
  quote : ∀ h, Quote S c Q front h (p + v h)

def advanceLine (t : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h+1 => updateLine t h (v h) (v (h+1))

theorem Lines.advance {v : Nat → Nat} (book : Lines S c Q front p v)
    (pos : 1 ≤ p) (leg : LegalPath c (front++us)) (off : Avoids Q (word c (front++us)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (outside : ∀ i, S i → run c front i ≠ P → Visits us i)
    (charge : p+1 ≤ (2^(t+1)-1)*work S us) :
    Lines S c Q (front++us) (p+work S us) (advanceLine t v) := by
  have l := starts_append S front us
  have len := book.starts
  refine ⟨by omega,?_⟩
  intro h
  cases h with
  | zero => exact quote_one (fun i si => (atP i si).front _) (by omega)
  | succ h =>
    apply (book.quote h).advance (by omega) leg off init atP some outside
    · exact prefix_update (book.quote h).here (book.quote (h+1)).here charge
    rw [advanceLine,updateLine]
    omega

theorem Located.finish_lines {v : Nat → Nat} (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (eq : pre = front++us) (full : Complete P Q (high r (run c front) (us++mid)))
    (book : Lines S c Q front p v) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (t : Nat) :
    2^(t+1)*count S + towerChargeAt 1 t ≤
      p + v t + work S (us++mid) + towerChargeAt 2 t := by
  obtain ⟨d,X,vs,hd,max,idle,leg,off,tail⟩ := loc.launch_head ord
  rw [eq] at leg off idle
  have wait : ¬Visits front d := fun v => idle ((visits_append ..).mpr (.inl v))
  have first := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
  have last (i) (si : S i) : i ≤ d := by
    by_cases moved : Visits front i
    · exact Fin.le_of_lt (below_waiting first atP si (incl _ hd) moved wait)
    exact max _ ⟨Nat.lt_of_lt_of_le (low i si).1 loc.bound,(low i si).2,
      (atP i si).start_of_idle moved⟩
  have active (i) (si : S i) (out : run c front i ≠ P) : Visits (us++(d,X)::vs) i := by
    have v := loc.observed_move eq full (low _ si) out
    rcases tail with yes|⟨no,_⟩
    · rwa [yes] at v
    rw [no,List.append_nil] at v
    exact (visits_append ..).mpr (.inl v)
  have cost := (book.quote t).rank (by omega) leg off
    (fun i si => loc.cut.off.start (low i si).2) atP some (incl _ hd) idle active
  have all := Nat.mul_le_mul_left (2^(t+1))
    (count_subset (J := S) (S := fun j => S j ∧ j ≤ d) (fun j sj => ⟨sj,last j sj⟩))
  rw [debit,allowance] at cost
  have le : work S vs ≤ work S mid := by
    rcases tail with m|⟨m,v⟩
    · rw [m]; simp [work,List.countP_cons]
    rw [m,v]; exact Nat.le_refl _
  rw [work_append]
  omega

def reprice (t : Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, v => v
  | k+1, v => reprice t k (advanceLine t v)

/-- Propagate all the lines without imposing a fixed number of
observations. The last interval may straddle the last departure. -/
theorem Located.lines_bound {v : Nat → Nat} {D : Nat}
    (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (book : Lines S c Q front p v) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (gap : 0 < D)
    (under : p + work S (us++mid) + towerChargeAt 2 t + D ≤
      2^(t+1)*count S + towerChargeAt 1 t) :
    D ≤ reprice t k v t := by
  induction k generalizing front us p v with
  | zero =>
    have price := loc.finish_lines ord eq (h.full_of_pos (by omega)) book
      pos low incl atP some t
    rw [reprice]
    omega
  | succ k ih =>
    have full := h.full_of_pos (by omega)
    obtain ⟨x,y,cut,tail,_,outside⟩ := loc.next_interval (W := S) (l := 0)
      eq h low (fun _ _ _ _ _ => Nat.zero_le _) miss
    let U := fun i => S i ∧ run c front i ≠ P
    have movers := work_many (S := U) (k := 1) (xs := x) (fun i u =>
      work_seen (outside i (low i u.1) u.2))
    have sub := work_mono (A := U) (C := S) (fun _ u => u.1) x
    have rate := loc.standing_cost ord eq low full t
    rw [eq,List.append_assoc,work_append] at rate
    have gain : p+1 ≤ (2^(t+1)-1)*work S x := by
      have le : count U ≤ work S x := by omega
      apply Nat.le_trans _ (Nat.mul_le_mul_left (2^(t+1)-1) le)
      unfold U
      omega
    have path := loc.cut.parts.1
    have away := loc.cut.avoids.1
    rw [eq,cut,← List.append_assoc,List.append_assoc (front++x)] at path away
    rw [word_append] at away
    have next := book.advance
      pos ((legalPath_append ..).mp path).1 away.parts.1
      (fun i si => loc.cut.off.start (low i si).2) atP some
      (fun i si => outside i (low i si)) gain
    rw [cut,List.append_assoc,work_append] at under
    rw [reprice]
    exact ih (by rw [eq,cut,List.append_assoc]) tail next (by omega)
      (fun i si => (atP i si).front x) (by
        obtain ⟨i,si,hit⟩ := some
        exact ⟨i,si,(visits_append ..).mpr (.inl hit)⟩) (by omega)

/-- Initial allowances use the ordinary tower bound and one
entry for each selected share, before any further intervals. -/
def loans (t a k : Nat) := reprice t k (fun h => 2^h*a-a) t

theorem Located.loan_bound {D : Nat}
    (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (book : Reserve S c Q front a p a) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (gap : 0 < D)
    (under : p + work S (us++mid) + towerChargeAt 2 t + D ≤
      2^(t+1)*count S + towerChargeAt 1 t) : D ≤ loans t a k :=
  loc.lines_bound (v := fun h => 2^h*a-a) ord miss eq h ⟨book.starts,book.lines⟩ pos
    low incl atP some gap under

end Hanoi.Replay.Switch
