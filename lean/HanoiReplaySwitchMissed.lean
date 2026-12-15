import HanoiReplaySwitchUpper

/-! No post-launch scan can complete. A complete scan would make every
low disk move, including the ordinary bottom. Two lines of the same
slope then recover the entire tower charge and too much extra work. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation IntervalBound

variable {n t r : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left : List (Move n 6)}

theorem Located.prefix_line (loc : Located c xs P Q f b pre mid post r B) (j : Nat) :
    2^(j+1)*count (Ordinary c xs P b) + towerChargeAt 1 j ≤
      work (Ordinary c xs P b) pre + towerChargeAt 2 j := by
  by_cases pos : 1 ≤ j
  · exact loc.ordinary_line (i := 1) pos (fun u _ => five u)
  rw [show j=0 by omega]
  let k := count (Ordinary c xs P b)
  have bound : EssentialLowerBound k 5 k := fun d ys => Grosu.disk_count k 5 d ys
  have le := same_size 2 bound
  have line : distance 2 k ≤ 2*work (Ordinary c xs P b) pre + 1 ∨ k = 0 := by
    by_cases h : 0 < k
    · exact .inl (loc.ordinary_distance h)
    exact .inr (by omega)
  change 2^(0+1)*k + _ ≤ _
  simp only [towerChargeAt,General.seed,show tri 3 = 6 by rfl,show tri 4 = 10 by rfl]
  omega

theorem half_intercept (j : Nat) :
    2^(j+1)*(j+5) ≤ towerChargeAt 1 j + 1 := by
  rw [tower_charge,towerCharge]
  cases j with
  | zero => decide
  | succ j =>
    have m := FrameLevels.tri_mono (show 2 ≤ j+2 by omega)
    rw [show tri 2 = 3 by rfl] at m
    have le : j+1+5 ≤ tri (j+1+2)+1 := by rw [tri_succ]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ le) (by omega)

/-- Strictly less than both candidate payments is impossible. -/
theorem no_complete_budget {j k g a m : Nat}
    (front : 2^(j+1)*k + towerChargeAt 1 j ≤ a + towerChargeAt 2 j)
    (active : 2^(j+1)*(k+g) ≤ m + General.K 2 j)
    (empty : a+m + towerChargeAt 2 (j+1) < 2^(j+1+1)*(k+g) + towerChargeAt 1 (j+1))
    (right : a+m + 2^(j+1+1)*g + towerChargeAt 2 (j+1) + 2 <
        2^(j+1+1)*k + towerChargeAt 1 (j+1) + 2*2^(j+1+1)*(j+1+4)) : False := by
  have price := half_intercept j
  have step := charge_difference 1 j
  rw [show 1+1=2 by decide] at step
  have prev : towerChargeAt 2 j = General.K 2 j + 4 := rfl
  rw [Nat.mul_add] at active
  rw [Nat.pow_succ 2 (j+1),Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_add] at empty
  rw [Nat.pow_succ 2 (j+1),Nat.mul_comm _ 2,Nat.mul_assoc 2 _ g,Nat.mul_assoc 2 _ k,
    Nat.mul_assoc 2 _ (j+1+4),Nat.mul_assoc 2 _ (j+1+4),show j+1+4=j+5 by omega] at right
  omega

theorem Located.complete_live (loc : Located c xs P Q f b pre mid post r B)
    (full : Complete P Q (high r (run c pre) mid)) : Live xs r mid := by
  have leg := ((legalPath_append ..).mp loc.cut.parts.1).2
  intro i lo
  apply Classical.byContradiction
  intro idle
  have offQ : run c pre i ≠ Q := fun eq =>
    loc.cut.off.stays (loc.cut.off.start lo.2)
      ⟨pre,mid++post,by rw [loc.cut.split,List.append_assoc],eq⟩
  have offP : run c pre i ≠ P := by
    by_cases any : ∃ j, Ordinary c xs P b j
    · have exit := loc.at_start.2 any i lo
      cases mid with
      | nil =>
        obtain ⟨m,mem,_⟩ := full _ loc.cut.away loc.cut.other
        simp [high,requests] at mem
      | cons a mid =>
        have ne : i ≠ a.1 := fun h => idle ⟨_,List.mem_cons_self,h.symm⟩
        simpa [run_append,run,place,ne] using exit
    · have e : pre = [] := by
        rcases loc.start with ⟨h,_⟩ | ⟨j,_,_,ord,_⟩
        · exact h
        exact False.elim (any ⟨j,ord⟩)
      rw [e]
      exact fun eq => any ⟨i,Nat.lt_of_lt_of_le lo.1 loc.bound,lo.2,eq⟩
  have stop := locked i (Nat.le_of_lt lo.1) _ _ leg idle
  obtain ⟨m,mem,hit⟩ := full _ offP offQ
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact hit.elim (fun h => (stop e he).1 h.symm) (fun h => (stop e he).2 h.symm)

theorem Located.complete_line (loc : Located c xs P Q f b pre mid post r B)
    (full : Complete P Q (high r (run c pre) mid)) (j : Nat) :
    2^(j+1)*count (Low xs r) ≤ work (fun i => i.val < r) mid + General.K 2 j := by
  have leg := ((legalPath_append ..).mp loc.cut.parts.1).2
  have away := loc.cut.avoids.1
  rw [word_append] at away
  have live := loc.complete_live full
  obtain ⟨ys,h⟩ := focusRanks (Low xs r) leg
  have play : Plays (count (Low xs r)) (word (run c pre ∘ (ranks (Low xs r)).get) ys) :=
    ⟨_,ys,h.legal,fun i => h.hit i (live _ ((members _ _).mpr ⟨i,rfl⟩)),rfl⟩
  have price := Support.play (General.line 2 j (fun u _ => five u))
    (play.omit (away.parts.2.sub h.letters))
  rw [List.length_map,length_word,h.len] at price
  exact Nat.le_trans price (Nat.add_le_add_right (work_mono (fun i low => low.1) mid) _)

/-- The requests between launch and switch always miss a common peg
in a surviving case, at every positive price index. -/
theorem Located.few_after (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f) (short : ShortRight 0 t c left xs) (pos : 1 ≤ t)
    (tight : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t) :
    ¬Complete P Q (high r (run c pre) mid) := by
  intro full
  cases t with
  | zero => omega
  | succ j =>
    have front := loc.prefix_line j
    have le := work_mono (A := Ordinary c xs P b) (C := fun i => i.val < r) loc.ordinary pre
    have after := loc.complete_line full j
    have right := loc.right_budget o short
    rw [loc.group_size] at after
    rw [loc.group_size,work_append] at tight
    rw [work_append] at right
    exact no_complete_budget (Nat.le_trans front (Nat.add_le_add_right le _)) after tight right

theorem Scan.zero_of_missed {v : Nat} (h : Scan P Q r c xs v)
    (few : ¬Complete P Q (high r c xs)) : v = 0 := by
  cases h with
  | stop => rfl
  | @step _ us x vs _ _ _ full _ =>
    exfalso
    apply few
    rw [← List.singleton_append,← List.append_assoc,high_append]
    intro A ap aq
    obtain ⟨m,mem,hit⟩ := full A ap aq
    exact ⟨m,by simp only [requests,List.map_append]; exact List.mem_append_left _ mem,hit⟩

theorem Scan.missed_peg (h : Scan P Q r c xs 0) :
    ∃ A, CommonPeg P Q A ∧ ∀ m ∈ requests (high r c xs), ¬m A := by
  cases h with
  | stop few => exact missed few

end Hanoi.Replay.Switch
