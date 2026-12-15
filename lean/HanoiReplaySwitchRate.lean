import HanoiReplaySwitchLines

/-! When a prescribed slope still has a substantial shortfall,
many ranks must be outside the private peg. A five-peg essential
bound on just those ranks gives a uniform rate for the interval. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a l p x y h w j D R q v : Nat}
    {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs : List (Move n 6)} {S : Fin n → Prop}

def ActiveCost (x w : Nat) : Prop :=
  x ≤ w ∧ ∀ j, 2^(j+1)*x ≤ w + General.K 2 j

theorem active_work (leg : LegalPath c us) (off : Avoids Q (word c us))
    (live : ∀ i, S i → Visits us i) : ActiveCost (count S) (work S us) := by
  have moves := work_many (S := S) (xs := us) (k := 1)
    (fun i u => work_seen (live i u))
  refine ⟨by omega,?_⟩
  intro j
  obtain ⟨as,proj⟩ := focusRanks S leg
  have all (i) : Visits as i := proj.hit _ (live _ ((members S _).mpr ⟨i,rfl⟩))
  have play : Plays (count S) (word (c ∘ (ranks S).get) as) := ⟨_,_,proj.legal,all,rfl⟩
  have price := Support.play (General.line 2 j (fun i _ => five i))
    (play.omit (off.sub proj.letters))
  rwa [List.length_map,length_word,proj.len] at price

/-- At rank h the basic subsidy for a visitors counts one entry
per visitor. -/
def subsidy (a h : Nat) := 2^h*a-a

theorem subsidy_mono (a h : Nat) : subsidy a h ≤ subsidy a (h+1) := by
  unfold subsidy
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

/-- At every relevant slope, either the interval is fast enough
to retire the excess subsidy in R steps, or the line at half the
slope already pays for the prefix up to D. -/
def LineRate (t a D R : Nat) : Prop :=
  1 ≤ R ∧ ∀ h, h < t → ∀ x w, ActiveCost x w → 0 < w →
    subsidy a (h+1) ≤ D + R*w ∨
      (2^(t+1)-1)*x + 2*subsidy a h ≤ jump h + D + w + 1

/-- Each exponent may introduce one observation of delay. -/
def ceilingAt (a D R k h : Nat) :=
  let b := subsidy a h
  min b (D + (b-D)*(R-(k-h))/R)

theorem ceiling_below (a D R k h : Nat) : ceilingAt a D R k h ≤ subsidy a h :=
  Nat.min_le_left _ _

theorem ceiling_start (a D R k h : Nat) (pos : 1 ≤ R) (le : k ≤ h) :
    ceilingAt a D R k h = subsidy a h := by
  unfold ceilingAt
  simp only [Nat.sub_eq_zero_of_le le,Nat.sub_zero,Nat.mul_div_cancel _ pos]
  omega

private theorem div_le_div {b c d : Nat} (le : b ≤ c) : b/d ≤ c/d := by
  cases d with
  | zero => simp
  | succ d =>
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      (Nat.le_trans (Nat.div_mul_le_self _ _) le)

theorem ceiling_next (a D R k h : Nat) :
    ceilingAt a D R k h ≤ ceilingAt a D R (k+1) (h+1) := by
  have le := subsidy_mono a h
  simp only [ceilingAt,Nat.succ_sub_succ_eq_sub]
  have := div_le_div (d := R) (Nat.mul_le_mul_right (R-(k-h)) (Nat.sub_le_sub_right le D))
  omega

theorem average_step {b s : Nat} (pos : 1 ≤ R) (enough : b ≤ D + R*w) :
    min b (D+(b-D)*(s+1)/R) ≤ w + min b (D+(b-D)*s/R) := by
  have le : b-D ≤ w*R := by rw [Nat.mul_comm]; omega
  have z := div_le_div (d := R) (Nat.add_le_add_left le ((b-D)*s))
  rw [Nat.add_mul_div_right _ _ pos] at z
  rw [Nat.mul_succ]
  omega

theorem ceiling_update (rate : LineRate t a D R)
    (ht : h < t) (low : 2^h*j+debit h ≤ p+ceilingAt a D R k h+allowance h)
    (high : 2^(h+1)*j+debit (h+1) ≤ p+ceilingAt a D R k (h+1)+allowance (h+1))
    (charge : p+1 ≤ (2^(t+1)-1)*x) (live : ActiveCost x w) :
    2^(h+1)*j+debit (h+1) ≤ p+w+ceilingAt a D R (k+1) (h+1)+allowance (h+1) := by
  have cost : 0 < w := by
    have := live.1
    by_cases xx : x = 0
    · simp [xx] at charge
    omega
  have old := ceiling_below a D R k (h+1)
  by_cases before : k < h+1
  · rw [ceiling_start _ _ _ _ _ rate.1 before]
    omega
  rcases rate.2 h ht x w live cost with enough|short
  · suffices le : ceilingAt a D R k (h+1) ≤ w + ceilingAt a D R (k+1) (h+1) by omega
    unfold ceilingAt
    by_cases late : R ≤ k-(h+1)
    · rw [Nat.sub_eq_zero_of_le late,Nat.sub_eq_zero_of_le (show R ≤ k+1-(h+1) by omega)]
      omega
    rw [show R-(k-(h+1)) = R-(k+1-(h+1))+1 by omega]
    exact average_step rate.1 enough
  have use := jump_eq h
  have le := ceiling_below a D R k h
  have scale : 2^(h+1)*j = 2*(2^h*j) := by rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  have enough : 2^(h+1)*j+debit (h+1) ≤ p+w+D+allowance (h+1) := by
    rw [scale]
    omega
  simp only [ceilingAt]
  rw [Nat.min_def]
  split
  · omega
  · exact Nat.le_trans enough (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _)

def capped (t a D R k h : Nat) :=
  if h ≤ t then ceilingAt a D R k h else subsidy a h

theorem Quote.raise {q : Nat} (h₀ : Quote S c Q front h p) (le : p ≤ q) :
    Quote S c Q front h q := by
  refine ⟨by have := h₀.here; omega,?_⟩
  intro i X vs si idle path away
  have := h₀.next si idle path away
  omega

theorem Reserve.capped_start (book : Reserve S c Q front a p a) (t D R : Nat) (pos : 1 ≤ R) :
    Lines S c Q front p (capped t a D R 0) := by
  refine ⟨book.starts,fun h => (book.lines h).raise ?_⟩
  unfold capped
  split
  · rw [ceiling_start _ _ _ _ _ pos (Nat.zero_le _),subsidy]; omega
  exact Nat.le_refl _

theorem Lines.capped_next (book : Lines S c Q front p (capped t a D R k))
    (pos : 1 ≤ p) (leg : LegalPath c (front++us)) (off : Avoids Q (word c (front++us)))
    (init : ∀ i, S i → c i ≠ Q) (atP : ∀ i, S i → AtPeg c front i P)
    (some : ∃ i, S i ∧ Visits front i)
    (outside : ∀ i, S i → run c front i ≠ P → Visits us i)
    (rate : LineRate t a D R)
    (charge : p+1 ≤ (2^(t+1)-1)*x) (live : ActiveCost x (work S us)) :
    Lines S c Q (front++us) (p+work S us) (capped t a D R (k+1)) := by
  have l := starts_append S front us
  have len := book.starts
  refine ⟨by omega,?_⟩
  intro h
  cases h with
  | zero => exact quote_one (fun i si => (atP i si).front _) (by omega)
  | succ h =>
    apply (book.quote h).advance (by omega) leg off init atP some outside
    · have high := (book.quote (h+1)).here
      by_cases ht : h < t
      · have low := (book.quote h).here
        rw [capped,if_pos (Nat.le_of_lt ht)] at low
        rw [capped,if_pos (show h+1 ≤ t from ht)] at high ⊢
        exact ceiling_update rate ht low high charge live
      rw [capped,if_neg (show ¬h+1 ≤ t from ht)] at high ⊢
      omega
    by_cases ht : h < t
    · rw [capped,if_pos (Nat.le_of_lt ht),capped,if_pos (show h+1 ≤ t from ht)]
      have := ceiling_next a D R k h
      omega
    have eq : capped t a D R (k+1) (h+1) = subsidy a (h+1) := if_neg ht
    rw [eq]
    have le : capped t a D R k h ≤ subsidy a h := by
      unfold capped; split
      · exact ceiling_below ..
      exact Nat.le_refl _
    have := subsidy_mono a h
    omega

/-- Propagate all the lines without imposing a fixed number of
observations. The last interval may straddle the last departure. -/
theorem Located.capped_bound {i d : Nat}
    (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (rate : LineRate t a D R)
    (book : Lines S c Q front p (capped t a D R i)) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (gap : 0 < d)
    (under : p + work S (us++mid) + towerChargeAt 2 t + d ≤
      2^(t+1)*count S + towerChargeAt 1 t) :
    d ≤ ceilingAt a D R (i+k) t := by
  induction k generalizing front us p i with
  | zero =>
    have price := loc.finish_lines ord eq (h.full_of_pos (by omega)) book
      pos low incl atP some t
    rw [capped,if_pos (Nat.le_refl _)] at price
    rw [Nat.add_zero]
    omega
  | succ k ih =>
    have full := h.full_of_pos (by omega)
    obtain ⟨x,y,cut,tail,_,outside⟩ := loc.next_interval (W := S) (l := 0)
      eq h low (fun _ _ _ _ _ => Nat.zero_le _) miss
    let U := fun j => S j ∧ run c front j ≠ P
    have sub := work_mono (A := U) (C := S) (fun _ u => u.1) x
    have line := loc.standing_cost ord eq low full t
    rw [eq,List.append_assoc,work_append] at line
    have gain : p+1 ≤ (2^(t+1)-1)*count U := by unfold U; omega
    have path := loc.cut.parts.1
    have away := loc.cut.avoids.1
    rw [eq,cut,← List.append_assoc,List.append_assoc (front++x)] at path away
    rw [word_append] at away
    have first := ((legalPath_append ..).mp path).1
    have off := away.parts.1
    have used := off
    rw [word_append] at used
    have fee := active_work (S := U) ((legalPath_append ..).mp first).2 used.parts.2
      (fun j u => outside j (low j u.1) u.2)
    have live : ActiveCost (count U) (work S x) :=
      ⟨Nat.le_trans fee.1 sub,fun h => Nat.le_trans (fee.2 h) (Nat.add_le_add_right sub _)⟩
    have next := book.capped_next pos first off
      (fun j sj => loc.cut.off.start (low j sj).2) atP some
      (fun j sj => outside j (low j sj)) rate gain live
    rw [cut,List.append_assoc,work_append] at under
    rw [show i+(k+1)=i+1+k by omega]
    exact ih (by rw [eq,cut,List.append_assoc]) tail next (by omega)
      (fun j sj => (atP j sj).front x) (by
        obtain ⟨j,sj,hit⟩ := some
        exact ⟨j,sj,(visits_append ..).mpr (.inl hit)⟩) (by omega)

def Deadline (t a k v : Nat) : Prop :=
  ∀ D R, LineRate t a D R → R+t ≤ k → 2^(t+1)*a ≤ v+D

theorem Located.deadline (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (book : Reserve S c Q front a p a) (pos : 1 ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (gap : v < 2^(t+1)*a)
    (under : p + work S (us++mid) + towerChargeAt 2 t + (2^(t+1)*a-v) ≤
      2^(t+1)*count S + towerChargeAt 1 t) : Deadline t a k v := by
  intro D R rate many
  have h₀ := loc.capped_bound ord miss eq h rate (book.capped_start t D R rate.1)
    pos low incl atP some (by omega) under
  have le : R ≤ 0+k-t := by omega
  simp only [ceilingAt,Nat.sub_eq_zero_of_le le,Nat.mul_zero,Nat.zero_div,Nat.add_zero] at h₀
  omega

end Hanoi.Replay.Switch
