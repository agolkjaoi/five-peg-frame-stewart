import HanoiReplaySwitchPrice
import HanoiTowerClip

/-! Cost before the first cut. The ordinary projection is a tower until
its bottom departs. Only moves of this projection pay for evacuation. -/
namespace Hanoi.Replay.Switch
open Essential General Propagation

variable {n p r t : Nat} {c : Board n p} {xs left pre mid post : List (Move n p)}
    {P Q B : Fin p} {f b : Fin n}

theorem tower_departure {i k : Nat} {A : Fin (i+3)} {W : Word (i+3)}
    (tw : Tower (k+1) A W) :
    distance i (k+1) + 1 ≤ 2*W.length := by
  obtain ⟨ys,leg,all,sub⟩ := tw
  have lb := tower_at_visit (id : Fin (k+1) → Fin (k+1)) (fun _ _ lt => lt)
    (fun _ => A) [] ys leg (all (Fin.last k)) A (Reach.refl _) (tower_lower i _)
  have len := sub.length_le
  rw [length_word] at len
  simp only [List.length_nil] at lb
  omega

theorem tower_omitting {i k : Nat} {P Q : Fin (i+4)} {W : Word (i+4)}
    (tw : Tower k P W) (off : Avoids Q W) (pos : 0 < k) :
    distance i k + 1 ≤ 2*W.length := by
  obtain ⟨V,small,sub⟩ := tw.shrink off
  have len := sub.length_le
  rw [List.length_map] at len
  obtain ⟨a,ek⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [ek] at small ⊢
  exact Nat.le_trans (tower_departure (i := i) small) (Nat.mul_le_mul_left 2 len)

theorem tower_projection {i : Nat} {c : Board n (i+4)} {xs : List (Move n (i+4))}
    {P Q : Fin (i+4)} {S : Fin n → Prop} (leg : LegalPath c xs)
    (off : Avoids Q (word c xs)) (on : ∀ j, S j → c j = P)
    (all : ∀ j, S j → Visits xs j) (pos : 0 < count S) :
    distance i (count S) + 1 ≤ 2*work S xs := by
  obtain ⟨ys,proj⟩ := focusRanks S leg
  have mem j : S ((ranks S).get j) := (members S _).mpr ⟨j,rfl⟩
  have eq : c ∘ (ranks S).get = fun _ => P := funext (fun j => on _ (mem j))
  have tw : Tower (count S) P (word (c ∘ (ranks S).get) ys) := by
    change Tower (ranks S).length P _
    refine ⟨ys,by rw [← eq]; exact proj.legal,fun j => proj.hit _ (all _ (mem j)),?_⟩
    rw [eq]; exact .refl _
  have lb := tower_omitting (i := i) tw (off.sub proj.letters) pos
  rw [length_word,proj.len] at lb
  exact lb


/-- Prefix up to, but excluding, the first departure of the largest
ordinary disk. Both the empty and singleton tower have zero cost. -/
theorem Located.ordinary_distance {i : Nat} {c : Board n (i+4)}
    {xs pre mid post : List (Move n (i+4))} {P Q B : Fin (i+4)}
    (loc : Located c xs P Q f b pre mid post r B)
    (pos : 0 < count (Ordinary c xs P b)) :
    distance i (count (Ordinary c xs P b)) ≤ 2*work (Ordinary c xs P b) pre + 1 := by
  classical
  rcases loc.start with ⟨_,empty⟩ | ⟨d,D,vs,hd,max,rest,no,_⟩
  · rw [count_zero empty] at pos; omega
  have leg := loc.cut.legal
  have off := loc.cut.off
  rw [loc.cut.split,List.append_assoc,rest,← List.singleton_append,← List.append_assoc] at leg off
  rw [word_append] at off
  have all (j) (hj : Ordinary c xs P b j) : Visits (pre++[(d,D)]) j := by
    by_cases e : j = d
    · subst j; exact ⟨(d,D),by simp,rfl⟩
    apply Classical.byContradiction
    intro absent
    have sj := run_stationary c j pre (fun a h eq =>
      absent ⟨a,List.mem_append_left _ h,eq⟩)
    have sd := run_stationary c d pre (fun a h eq => no ⟨a,h,eq⟩)
    have front := ((legalPath_append ..).mp leg).1
    have step : Legal (run c pre) (d,D) := ((legalPath_append ..).mp front).2.1
    have le := max j hj
    exact (step.2 j (show j < d by omega)).1 (by rw [sj,sd,hd.2.2,hj.2.2])
  have lb := tower_projection (i := i) ((legalPath_append ..).mp leg).1 off.parts.1
    (P := P) (fun j (hj : Ordinary c xs P b j) => hj.2.2) all pos
  rw [work_append] at lb
  have len : work (Ordinary c xs P b) [(d,D)] = 1 := by simp [work,hd]
  rw [len] at lb
  omega


/-- For arbitrary peg count a supporting line for essential paths gives
a supporting line for a tower prefix, with twice the slope. -/
theorem tower_prefix_line {i k w : Nat} (t : Nat)
    (prices : ∀ j, j < t → Price i j)
    (bound : 0 < k → distance i k ≤ 2*w + 1) :
    2^(t+2)*k ≤ w + 2*General.K i t + (i+3) := by
  by_cases pos : 0 < k
  · have lower : EssentialLowerBound k (i+3) (2^(t+1)*k - General.K i t) := by
      intro d ys leg hit
      have := General.line i t prices d ys leg hit
      omega
    have lb := same_size i lower
    have := bound pos
    rw [Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2,Nat.mul_assoc]
    omega
  · rw [show k = 0 by omega,Nat.mul_zero]; omega

theorem charge_difference (i t : Nat) :
    towerChargeAt (i+1) (t+1) = towerChargeAt i (t+1) + 2*General.K (i+1) t + (i+4) := by
  rw [towerChargeAt,towerChargeAt,General.step (i+1),charge]
  omega

theorem Located.ordinary_line {i : Nat} {c : Board n (i+5)}
    {xs pre mid post : List (Move n (i+5))} {P Q B : Fin (i+5)}
    (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (prices : ∀ j, j+1 < t → Price (i+1) j) :
    2^(t+1)*count (Ordinary c xs P b) + towerChargeAt i t ≤
      work (Ordinary c xs P b) pre + towerChargeAt (i+1) t := by
  cases t with
  | zero => omega
  | succ t =>
    have lb := tower_prefix_line (i := i+1) t (fun j lt => prices j (by omega))
      loc.ordinary_distance
    rw [charge_difference,show t+1+1 = t+2 by omega]
    omega


theorem work_partition {A D E : Fin n → Prop} (ys : List (Move n p))
    (cases : ∀ j, Visits ys j → (A j ↔ D j ∨ E j))
    (apart : ∀ j, D j → E j → False) :
    work A ys = work D ys + work E ys := by
  classical
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have h := ih (fun j v => cases j ((visits_cons ..).mpr (.inr v)))
    have eq := cases a.1 ⟨a,List.mem_cons_self,rfl⟩
    have ne := apart a.1
    by_cases d : D a.1 <;> by_cases e : E a.1 <;>
      simp [work,List.countP_cons,eq,d,e] at h ne ⊢ <;> omega

theorem Located.group_work {ys : List (Move n p)}
    (loc : Located c xs P Q f b pre mid post r B)
    (sub : ∀ j, Visits ys j → Visits xs j) :
    work (fun i => i.val < r) ys =
      work (Ordinary c xs P b) ys + work (Shares c xs P r) ys := by
  apply work_partition
  · intro i v
    constructor
    · intro lt
      by_cases onP : c i = P
      · exact .inl ⟨Nat.lt_of_lt_of_le lt loc.bound,sub i v,onP⟩
      exact .inr ⟨⟨lt,sub i v⟩,onP⟩
    · rintro (o|s)
      · exact loc.ordinary i o
      exact s.1.1
  · exact fun _ o s => s.2 o.2.2


/-- Failure of the empty schedule forces a strict budget for two
disjoint intervals. Share moves in the first interval and *all* low
moves in the second have to fit in the share allowance alone. -/
theorem Located.share_allowance {c : Board n 6}
    {xs pre mid post : List (Move n 6)} {P Q B : Fin 6}
    (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t)
    (fail : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t) :
    work (Shares c xs P r) pre + work (fun i => i.val < r) mid <
      2^(t+1)*count (Shares c xs P r) := by
  have lb := loc.ordinary_line (i := 1) pos (fun j _ => five j)
  rw [show 1+1 = 2 by decide] at lb
  have first (j) (v : Visits pre j) : Visits xs j := by
    rw [loc.cut.split,List.append_assoc]
    exact (visits_append ..).mpr (.inl v)
  rw [work_append,loc.group_work first,loc.group_size,Nat.mul_add] at fail
  omega

theorem Located.has_share {c : Board n 6}
    {xs pre mid post : List (Move n 6)} {P Q B : Fin 6}
    (loc : Located c xs P Q f b pre mid post r B) (pos : 1 ≤ t)
    (fail : work (fun i => i.val < r) (pre++mid) + towerChargeAt 2 t <
      2^(t+1)*count (Low xs r) + towerChargeAt 1 t) :
    ∃ i, Shares c xs P r i := by
  apply Classical.byContradiction
  intro no
  have pay := loc.share_allowance pos fail
  rw [count_zero (fun i h => no ⟨i,h⟩),Nat.mul_zero] at pay
  omega


/-- If a selected group gathers on P, and every selected original
resident of P moves somewhere in the whole interval, then there is a
direction from the observation in which every selected disk moves. -/
theorem gathered_direction {ys : List (Move n p)} {S : Fin n → Prop}
    (leg : LegalPath c (xs++ys)) (gather : ∀ i, S i → run c xs i = P)
    (started : ∀ i, S i → c i = P → Visits (xs++ys) i) :
    (∀ i, S i → Visits xs i) ∨ (∀ i, S i → Visits ys i) := by
  obtain ⟨l,u⟩ := (legalPath_append ..).mp leg
  by_cases all : ∀ i, S i → Visits xs i
  · exact .inl all
  right
  obtain ⟨i,h⟩ := Classical.not_forall.mp all
  obtain ⟨si,ni⟩ := Classical.not_imp.mp h
  have next (j) (sj : S j) (idle : ¬Visits xs j) : Visits ys j := by
    have src := (run_stationary c j xs (fun a m e => idle ⟨a,m,e⟩)).symm.trans (gather j sj)
    exact ((visits_append ..).mp (started j sj src)).resolve_left idle
  intro j sj
  by_cases earlier : Visits xs j
  · have ne : j ≠ i := fun e => ni (e ▸ earlier)
    have hi : ¬i < j := fun lt => ni (active_after c xs l lt earlier
      ((gather i si).trans (gather j sj).symm))
    exact Classical.byContradiction fun idle =>
      (barrier j i (by omega) _ ys u idle).1
        ((gather i si).trans (gather j sj).symm) (next i si ni)
  · exact next j sj earlier


theorem gathered_distance {i : Nat} {c : Board n (i+4)}
    {xs ys : List (Move n (i+4))} {P Q : Fin (i+4)} {S : Fin n → Prop}
    (leg : LegalPath c (xs++ys)) (off : Avoids Q (word c (xs++ys)))
    (gather : ∀ j, S j → run c xs j = P)
    (started : ∀ j, S j → c j = P → Visits (xs++ys) j) (pos : 0 < count S) :
    distance i (count S) + 1 ≤ 2*work S (xs++ys) := by
  obtain ⟨l,u⟩ := (legalPath_append ..).mp leg
  rw [word_append] at off
  rw [work_append]
  rcases gathered_direction leg gather started with all | all
  · obtain ⟨zs,proj⟩ := focusRanks S l
    obtain ⟨ws,back,_,rev,vis⟩ := backwards _ _ proj.legal
    have mem j : S ((ranks S).get j) := (members S _).mpr ⟨j,rfl⟩
    have eq : run (c ∘ (ranks S).get) zs = fun _ => P :=
      proj.last.trans (funext (fun j => gather _ (mem j)))
    have tw : Tower (ranks S).length P (word (c ∘ (ranks S).get) zs).reverse := by
      rw [eq] at back rev
      exact ⟨ws,back,fun j => (vis j).mpr (proj.hit _ (all _ (mem j))),by rw [rev]; exact .refl _⟩
    have lb := tower_omitting (i := i) tw (off.parts.1.sub proj.letters).reverse pos
    rw [List.length_reverse,length_word,proj.len] at lb
    exact Nat.le_trans lb (Nat.mul_le_mul_left 2 (Nat.le_add_right ..))
  · have lb := tower_projection (i := i) u off.parts.2 gather all pos
    omega


/-- Counting the switch move as well as its strict prefix guarantees
that the last ordinary departure has occurred, even when v = t. -/
theorem Located.departed (loc : Located c xs P Q f b pre mid post r B)
    (j : Fin n) (hj : Ordinary c xs P b j) :
    Visits (pre++mid++post.take 1) j := by
  rcases loc.start with ⟨_,empty⟩ | ⟨d,D,vs,hd,max,rest,_,_⟩
  · exact False.elim (empty j hj)
  have step : Visits (pre++mid++post.take 1) d := by
    rw [List.append_assoc]
    apply (visits_append ..).mpr
    right
    cases mid with
    | nil =>
      simp only [List.nil_append] at rest ⊢
      rw [rest]
      exact ⟨(d,D),by simp,rfl⟩
    | cons a ms =>
      simp only [List.cons_append,List.cons.injEq] at rest
      exact ⟨a,List.mem_cons_self,by rw [rest.1]⟩
  by_cases e : j = d
  · exact e.symm ▸ step
  have leg := loc.cut.legal
  rw [loc.cut.split,← List.take_append_drop 1 post,← List.append_assoc] at leg
  have le := max j hj
  exact Classical.byContradiction fun no =>
    (barrier j d (by omega) _ _ ((legalPath_append ..).mp leg).1 no).1
      (hd.2.2.trans hj.2.2.symm) step

theorem Located.gathered_distance {i : Nat} {c : Board n (i+4)}
    {xs pre mid post us vs : List (Move n (i+4))} {P Q B : Fin (i+4)}
    (loc : Located c xs P Q f b pre mid post r B)
    (split : pre++mid++post.take 1 = us++vs)
    (gather : ∀ j, Low xs r j → run c us j = P) (pos : 0 < count (Low xs r)) :
    distance i (count (Low xs r)) ≤ 2*work (fun j => j.val < r) (pre++mid) + 1 := by
  have leg := loc.cut.legal
  have off := loc.cut.off
  rw [loc.cut.split,← List.take_append_drop 1 post,← List.append_assoc,split] at leg off
  rw [word_append] at off
  have started (j) (hj : Low xs r j) (atP : c j = P) : Visits (us++vs) j := by
    rw [← split]
    exact loc.departed _ ⟨Nat.lt_of_lt_of_le hj.1 loc.bound,hj.2,atP⟩
  have lb := Switch.gathered_distance (i := i) ((legalPath_append ..).mp leg).1 off.parts.1
    gather started pos
  rw [← split,work_append] at lb
  have first := work_mono (A := Low xs r) (C := fun j => j.val < r)
    (fun _ h => h.1) (pre++mid)
  have last := Nat.le_trans (work_le (A := Low xs r) (post.take 1))
    (List.length_take_le 1 post)
  omega


/-- This rules out complete gathering at every board from the initial
configuration through the board following the switch move. -/
theorem Located.outsider {i : Nat} {c : Board n (i+5)}
    {xs pre mid post us vs : List (Move n (i+5))} {P Q B : Fin (i+5)}
    (loc : Located c xs P Q f b pre mid post r B)
    (pos : 1 ≤ t) (prices : ∀ j, j+1 < t → Price (i+1) j)
    (fail : work (fun j => j.val < r) (pre++mid) + towerChargeAt (i+1) t <
      2^(t+1)*count (Low xs r) + towerChargeAt i t)
    (split : pre++mid++post.take 1 = us++vs) :
    ∃ j, Low xs r j ∧ run c us j ≠ P := by
  apply Classical.byContradiction
  intro no
  have gather (j) (hj : Low xs r j) : run c us j = P :=
    Classical.byContradiction fun e => no ⟨j,hj,e⟩
  cases t with
  | zero => omega
  | succ t =>
    have lb := tower_prefix_line (i := i+1) t (fun j lt => prices j (by omega))
      (loc.gathered_distance split gather)
    rw [charge_difference,show t+1+1 = t+2 by omega] at fail
    omega

end Hanoi.Replay.Switch
