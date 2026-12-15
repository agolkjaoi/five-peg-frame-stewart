import HanoiReplaySwitchTen

/-! At any observation before launch, all low disks currently on P
pay a tower line using just the remaining moves. On a complete
interval the others have to move as well. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r t k a l : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front us vs y z : List (Move n 6)} {S : Fin n → Prop}

theorem Located.standing_line (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (split : pre = front++us)
    (low : ∀ i, S i → Low xs r i)
    (stand : ∀ i, S i → run c front i = P) (t : Nat) :
    2^(t+1)*count S + towerChargeAt 1 t ≤ work S us + towerChargeAt 2 t := by
  rcases loc.start with ⟨_,empty⟩|⟨d,X,vs,hd,_,cut,_,_⟩
  · rw [count_zero empty] at ord; omega
  have eq : xs = (front++(us++[(d,X)]))++vs := by
    rw [loc.cut.split,List.append_assoc,split,cut]
    simp
  have leg := loc.cut.legal
  have off := loc.cut.off
  rw [eq,legalPath_append] at leg
  rw [eq,word_append] at off
  have ready := leg.1
  have free := off.parts.1
  have leave (i) (si : S i) : Visits (us++[(d,X)]) i := by
    have clear := loc.at_start.2 ⟨d,hd⟩ i (low i si)
    have first : (mid++post).take 1 = [(d,X)] := by rw [cut]; rfl
    rw [first,split,List.append_assoc,run_append] at clear
    exact Classical.byContradiction fun no =>
      clear ((run_stationary _ _ _ (fun a h x => no ⟨a,h,x⟩)).trans (stand i si))
  rw [word_append] at free
  apply slope_before
  intro pos
  have line := tower_projection (i := 2) ((legalPath_append ..).mp ready).2 free.parts.2 stand leave pos
  have last := work_le (A := S) [(d,X)]
  rw [work_append] at line
  rw [List.length_singleton] at last
  omega

/-- If x selected disks are outside P at the start of a complete
interval then their moves are separate from the tower on P. Thus
only (mu-1)*x units can cover the earlier cost and the shortfall. -/
theorem Located.standing_cost (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (eq : pre = front++us)
    (low : ∀ i, S i → Low xs r i)
    (full : Complete P Q (high r (run c front) (us++mid))) (t : Nat) :
    2^(t+1)*count S + towerChargeAt 1 t + work S front ≤
      work S (pre++mid) + towerChargeAt 2 t +
        (2^(t+1)-1)*count (fun i => S i ∧ run c front i ≠ P) := by
  let U := fun i => S i ∧ run c front i ≠ P
  let W := fun i => S i ∧ ¬U i
  have sz : count W + count U = count S := remove_size (fun _ h => h.1)
  have wait := loc.standing_line ord eq (S := W) (fun _ h => low _ h.1)
    (fun _ h => Classical.byContradiction (fun no => h.2 ⟨h.1,no⟩)) t
  have outside := work_many (S := U) (k := 1) (xs := us++mid) (fun i h =>
    work_seen (loc.observed_move eq full (low _ h.1) h.2))
  have part : work S (us++mid) = work W (us++mid) + work U (us++mid) := by
    apply work_partition
    · intro i _
      by_cases ui : U i
      · exact ⟨fun _ => .inr ui,fun _ => ui.1⟩
      simp [W,ui]
    exact fun _ w => w.2
  have rate : (2^(t+1)-1)*count U + count U = 2^(t+1)*count U := by
    rw [← Nat.succ_mul]
    exact congrArg (fun x : Nat => x * count U)
      (show Nat.succ (2^(t+1)-1) = 2^(t+1) by have := Nat.two_pow_pos (t+1); omega)
  rw [eq,List.append_assoc,work_append,part,work_append W,← sz,Nat.mul_add]
  change _ ≤ _ + (2^(t+1)-1)*count U
  omega

/-- A shortfall from the full line gives a minimum duration in
*each* complete interval after a fixed observation. -/
theorem Located.standing_rate (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (eq : pre = front++us)
    (low : ∀ i, S i → Low xs r i)
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (budget : work S (pre++mid) + towerChargeAt 2 t + (2^(t+1)-1)*l <
      2^(t+1)*count S + towerChargeAt 1 t + work S front) :
    IntervalCost P Q r S (run c front) (us++mid) (l+1) := by
  intro x u y part full
  have whole : pre++mid = (front++x)++u++y := by
    rw [eq,List.append_assoc,part]; simp
  have later : Complete P Q (high r (run c (front++x)) u) := by rw [run_append]; exact full
  obtain ⟨d,hd,rest⟩ : ∃ d, pre = (front++x)++d ∧ d++mid = u++y := by
    rw [List.append_assoc (front++x)] at whole
    rcases List.append_eq_append_iff.mp whole with ⟨v,hv,hy⟩|⟨v,hv,hy⟩
    · exfalso
      apply miss
      rw [hy,high_append,high_append]
      rw [hv,run_append] at later
      intro A ap aq
      obtain ⟨m,mem,hit⟩ := later A ap aq
      refine ⟨m,?_,hit⟩
      simp only [requests,List.map_append]
      exact List.mem_append_right _ (List.mem_append_left _ mem)
    exact ⟨v,hv,hy.symm⟩
  let U := fun i => S i ∧ run c (front++x) i ≠ P
  have rate := loc.interval_outside whole later (S := U) (fun _ h => low _ h.1) (fun _ h => h.2)
  have fee := loc.standing_cost ord hd low (by
    rw [rest,high_append]
    intro A ap aq
    obtain ⟨m,mem,hit⟩ := later A ap aq
    exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_left _ mem,hit⟩) t
  rw [work_append S front] at fee
  have sub := work_mono (A := U) (C := S) (fun _ h => h.1) u
  apply Nat.le_of_not_gt
  intro small
  have le := Nat.mul_le_mul_left (2^(t+1)-1) (show count U ≤ l by omega)
  unfold U at le
  omega

/-- With a deficit, the next complete interval must pay a fraction
of the effective prefix and deficit combined, rounded upwards. -/
def increment (t q : Nat) := (q-1)/(2^(t+1)-1)+1

def rise (t : Nat) : Nat → Nat → Nat
  | 0, q => q
  | k+1, q => rise t k (q + increment t q)

theorem increment_le {t q d : Nat} (pos : 0 < q)
    (h : q ≤ (2^(t+1)-1)*d) : increment t q ≤ d := by
  have big := Nat.two_pow_pos t
  have den : 0 < 2^(t+1)-1 := by rw [Nat.pow_succ]; omega
  rw [Nat.mul_comm] at h
  exact (Nat.div_lt_iff_lt_mul den).mpr (by omega)

theorem rise_linear (t k q : Nat) : q+k ≤ rise t k q := by
  induction k generalizing q with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [rise]
    apply Nat.le_trans _ (ih (q+increment t q))
    have nn : 1 ≤ increment t q := Nat.succ_le_succ (Nat.zero_le _)
    omega

theorem rise_mono (t k : Nat) {x y : Nat} (le : x ≤ y) :
    rise t k x ≤ rise t k y := by
  induction k generalizing x y with
  | zero => exact le
  | succ k ih =>
    have big := Nat.two_pow_pos t
    have den : 0 < 2^(t+1)-1 := by rw [Nat.pow_succ]; omega
    have m : (x-1)/(2^(t+1)-1) ≤ (y-1)/(2^(t+1)-1) :=
      (Nat.le_div_iff_mul_le den).mpr
        (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le_sub_right le 1))
    rw [rise,rise]
    exact ih (Nat.add_le_add le (Nat.add_le_add_right m 1))

/-- This estimate uses the actual scan and allows an arbitrary
subsidy excluded from the prefix p. D is a lower bound for the
remaining deficit of the core after that exclusion. -/
theorem Located.rise_bound {p D : Nat} (loc : Located c xs P Q f b pre mid post r B)
    (ord : 0 < count (Ordinary c xs P b))
    (miss : ¬Complete P Q (high r (run c pre) mid))
    (eq : pre = front++us) (h : Scan P Q r (run c front) (us++mid) (k+1))
    (book : Reserve S c Q front a p l) (pos : 1 ≤ p) (held : l ≤ p)
    (low : ∀ i, S i → Low xs r i) (incl : ∀ i, Ordinary c xs P b i → S i)
    (atP : ∀ i, S i → AtPeg c front i P) (some : ∃ i, S i ∧ Visits front i)
    (gap : 0 < D)
    (under : p + work S (us++mid) + towerChargeAt 2 t + D ≤
      2^(t+1)*count S + towerChargeAt 1 t) :
    rise t k (l+D) ≤ 2^t*a := by
  induction k generalizing front us p l with
  | zero =>
    have price := loc.finish_reserve ord eq (h.full_of_pos (by omega)) book
      pos low incl atP some t
    rw [rise]
    omega
  | succ k ih =>
    have full := h.full_of_pos (by omega)
    have price := loc.finish_reserve ord eq full book pos low incl atP some t
    have pace : increment t (l+D) ≤ a := by
      apply increment_le (by omega)
      have le : 2^t ≤ 2^(t+1)-1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos t; omega
      exact Nat.le_trans (by omega : l+D ≤ 2^t*a) (Nat.mul_le_mul_right a le)
    obtain ⟨x,y,cut,tail,_,outside⟩ := loc.next_interval (W := S) (l := 0)
      eq h low (fun _ _ _ _ _ => Nat.zero_le _) miss
    let U := fun i => S i ∧ run c front i ≠ P
    have movers := work_many (S := U) (k := 1) (xs := x) (fun i u =>
      work_seen (outside i (low i u.1) u.2))
    have sub := work_mono (A := U) (C := S) (fun _ u => u.1) x
    have rate := loc.standing_cost ord eq low full t
    rw [eq,List.append_assoc,work_append] at rate
    have gain : increment t (l+D) ≤ work S x := by
      apply Nat.le_trans (increment_le (d := count U) (by omega) (by unfold U; omega))
      omega
    have path := loc.cut.parts.1
    have away := loc.cut.avoids.1
    rw [eq,cut,← List.append_assoc,List.append_assoc (front++x)] at path away
    rw [word_append] at away
    have next := book.advance (q := p + work S x) (y := l+increment t (l+D))
      pos ((legalPath_append ..).mp path).1 away.parts.1
      (fun i si => loc.cut.off.start (low i si).2) atP some
      (fun i si => outside i (low i si)) (by omega) (by omega) (by omega)
    rw [cut,List.append_assoc,work_append] at under
    rw [rise,show l+D+increment t (l+D) = l+increment t (l+D)+D by omega]
    exact ih (by rw [eq,cut,List.append_assoc]) tail next (by omega) (by omega)
      (fun i si => (atP i si).front x) (by
        obtain ⟨i,si,hit⟩ := some
        exact ⟨i,si,(visits_append ..).mpr (.inl hit)⟩) (by omega)

end Hanoi.Replay.Switch
