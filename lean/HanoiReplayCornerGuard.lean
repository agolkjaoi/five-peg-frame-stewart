import HanoiReplayCornerActivate

/-! The whole packet is low but the guard is high. Its edge can be
omitted, or played by a different high disk with either orientation. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n p z r m j t D : Nat} {S : List (Fin 4)} {A P Q : Fin 4}
  {d : Board z 4} {F : Fin z → Fin (r+m)} {w : Board (r+m) 4}
  {xs ys : List (Move (r+m) 4)} {a : Move (r+m) 4}
  {v : Board j 4} {zs : List (Move (r+j) 4)}

theorem guard_omitted (t : Nat) (o : Opening S A d F w a xs)
    (ge : r ≤ a.1.val) (low : ∀ i, (F i).val < r) (all : ∀ i, Visits xs (F i))
    (leg : LegalPath (stack (lower (run w (a::xs))) v) zs)
    (below : ∀ i : Fin r, Visits xs (i.castAdd m) ∨ Visits zs (i.castAdd j))
    (upper : ∀ i : Fin j, Visits zs (Fin.natAdd r i)) :
    2^(t+1)*(r+j) + excess S d A ≤ xs.length + zs.length + K 1 t := by
  obtain ⟨H,pr,board,_,_,live⟩ := o.join_low ge low v
  obtain ⟨us,l,inside,hit,len⟩ := o.budget (fun i => (visits_cons ..).mpr (.inr (all i)))
  let c := stack (lower (run w (a::xs))) v
  obtain ⟨as,la,eq,seen,_⟩ := mount_path H pr.order (d := c)
    (fun i => congrFun board i) pr.clean l inside
  obtain ⟨bs,back⟩ := reverse_exact la
  have both : LegalPath (run c as) (bs++zs) :=
    (legalPath_append ..).mpr ⟨back.back,by rw [back.first];exact leg⟩
  have active (i) : Visits (bs++zs) i := by
    rw [visits_append,back.seen]
    induction i using Fin.addCases with
    | left i =>
      rcases below i with h|h
      · obtain ⟨k,e⟩ := live _ h
        rw [← e]; exact .inl (seen _ (hit _))
      exact .inr h
    | right i => exact .inr (upper i)
  have lowerLine : Support 4 (2^(t+1)) (K 1 t) := line 1 t (fun k _ => four k)
  have price := lowerLine _ _ both active
  rw [List.length_append,back.length] at price
  have size := congrArg List.length eq
  rw [length_word,length_word] at size
  omega

theorem guard_kept {b : Move j 4} (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (ge : r ≤ a.1.val) (low : ∀ i, (F i).val < r) (all : ∀ i, Visits xs (F i))
    (step : Legal v b) (edgeEq : edge (v b.1) b.2 = edge (w a.1) a.2)
    (leg : LegalPath (stack (lower (run w (a::xs))) (place v b.1 b.2)) zs)
    (below : ∀ i : Fin r, Visits xs (i.castAdd m) ∨ Visits zs (i.castAdd j))
    (upper : ∀ i : Fin j, b.1 = i ∨ Visits zs (Fin.natAdd r i)) :
    2^(t+1)*(r+j) + excess S d A ≤ (a::xs).length + zs.length + K 1 t := by
  let c := stack (lower (run w (a::xs))) (place v b.1 b.2)
  let f := Fin.natAdd r b.1
  obtain ⟨H,pr,board,small,clear,live⟩ := o.join_low ge low (place v b.1 b.2)
  have tgt : c f ∈ S ∧ A ≠ c f := by
    have e : c f = b.2 := by simp [c,f,place]
    rw [e]
    rcases edge_cases edgeEq with x|x
    · rw [x.2];exact ⟨o.toPeg,o.away.2⟩
    rw [x.2];exact ⟨o.fromPeg,o.away.1⟩
  have rest (i) (lt : i < f) (mem : c i ∈ S) (diff : c i ≠ A) : ∃ k, H k = i := by
    induction i using Fin.addCases with
    | left i => exact clear _ mem diff
    | right i =>
      have ib : i < b.1 := by simpa [f,Fin.lt_def] using lt
      have free := step.2 i ib
      have e : c (Fin.natAdd r i) = v i := by simp [c,place,Fin.ne_of_lt ib]
      have src := edge_clear edgeEq free
      rw [e] at mem diff
      have ne : w a.1 ≠ a.2 := o.legal.1.1
      have x := o.tri.unique o.fromPeg o.toPeg ne mem src.1.symm src.2.symm
      have y := o.tri.unique o.fromPeg o.toPeg ne o.origin o.away.1.symm o.away.2.symm
      exact False.elim (diff (x.symm.trans y))
  obtain ⟨u,ms,h,join⟩ := pr.opening o.tri o.origin tgt.1 tgt.2
    (fun i => Nat.lt_of_lt_of_le (small i) (Nat.le_add_right ..)) rest
  rw [board] at h
  have both : LegalPath u (((f,c f)::ms)++zs) :=
    (legalPath_append ..).mpr ⟨h.legal,by rw [join]; exact leg⟩
  have active (i) : Visits (((f,c f)::ms)++zs) i := by
    rw [visits_append]
    induction i using Fin.addCases with
    | left i =>
      rcases below i with h'|h'
      · obtain ⟨k,e⟩ := live _ h'
        rw [← e]; exact .inl (o.reactivate all h k)
      exact .inr h'
    | right i =>
      rcases upper i with e|e
      · subst i; exact .inl ⟨_,List.mem_cons_self,rfl⟩
      exact .inr e
  have price := line h both active
  rwa [List.length_append,List.length_cons,h.length,← o.length] at price


/-- Reinsert just the part after the opening. At the join every
unvisited rank was active in the original packet or in the chosen
first replay letter. -/
theorem guard_tail {bs : List (Move j 4)}
    (leg : LegalPath w ((a::xs)++ys)) (cover : Covers r ((a::xs)++ys))
    (ge : r ≤ a.1.val) (l : LegalPath v bs)
    (sub : (word v bs).Sublist (high r (run w (a::xs)) ys)) :
    ∃ zs, LegalPath (stack (lower (run w (a::xs))) v) zs ∧
      zs.length + (high r (run w (a::xs)) ys).length = ys.length + bs.length ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) ∨ Visits zs (i.castAdd j)) ∧
      ∀ i, Visits bs i → Visits zs (Fin.natAdd r i) := by
  let u := run w (a::xs)
  obtain ⟨zs,lz,_,size,lo,hi⟩ := substitute (lower u) (upper u) ys v bs
    (by rw [stack_lower_upper];exact ((legalPath_append ..).mp leg).2)
    l (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at size
  refine ⟨zs,lz,size,?_,hi⟩
  intro i
  have hit := cover (i.castAdd m) i.isLt
  rw [visits_append,visits_cons] at hit
  exact hit.imp (fun x => x.resolve_left (Fin.ne_of_gt (Nat.lt_of_lt_of_le i.isLt ge))) (lo i)

theorem reinsert_guard {V : Word 4} (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (ge : r ≤ a.1.val) (low : ∀ i, (F i).val < r) (all : ∀ i, Visits xs (F i))
    (leg : LegalPath w ((a::xs)++ys)) (cover : Covers r ((a::xs)++ys))
    (play : Plays j V) (sub : V.Sublist (high r w ((a::xs)++ys))) :
    2^(t+1)*(r+j) + excess S d A + (high r w ((a::xs)++ys)).length ≤
      ((a::xs)++ys).length + V.length + K 1 t := by
  have no : high r (place w a.1 a.2) xs = [] := by
    apply high_idle
    rintro i h ⟨u,hu,rfl⟩
    obtain ⟨k,e⟩ := o.packet u hu
    exact Nat.not_le_of_lt (low k) (by rwa [e])
  have one : high r w (a::xs) = [edge (w a.1) a.2] := by
    rw [high,if_neg (Nat.not_lt_of_le ge),no]
  obtain ⟨v,bs,l,live,rfl⟩ := play
  rw [high_append,one,List.singleton_append] at sub ⊢
  rcases List.sublist_cons_iff.mp sub with tail|⟨rest,eq,tail⟩
  · obtain ⟨zs,lz,size,below,up⟩ := guard_tail leg cover ge l tail
    have price := guard_omitted t o ge low all lz below (fun i => up i (live i))
    simp only [List.length_cons,List.length_append,length_word]
    omega
  cases bs with
  | nil => simp [word] at eq
  | cons b bs =>
    rw [word,List.cons.injEq] at eq
    rw [← eq.2] at tail
    obtain ⟨zs,lz,size,below,up⟩ := guard_tail leg cover ge l.2 tail
    have price := guard_kept line o ge low all l.1 eq.1 lz below
      (fun i => ((visits_cons ..).mp (live i)).imp id (up i))
    simp only [List.length_cons,List.length_append,length_word] at price ⊢
    omega


section Reduction
variable {F : Fin z → Fin n} {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)}

theorem CorrectedLine.low_packet (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (rev : Reversed w ((a::xs)++ys) u ls) (hr : r ≤ n) (cover : Covers r ls)
    (off : Avoids P (high r u ls)) (charge : ArmCharge t r u ls Q D)
    (all : ∀ i, Visits xs (F i)) (low : ∀ i, (F i).val < r) :
    LeftBill t r (excess S d A) D ls := by
  by_cases lo : a.1.val < r
  · exact CorrectedLine.low_guard line o rev hr cover off charge lo
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  apply arm_from_replay rev hr cover (charge.forward off rev)
  intro k V play sub
  exact reinsert_guard line o (Nat.le_of_not_gt lo) low all rev.forward
    (fun i lt => (rev.seen _).mp (cover i lt)) play sub

/-- The remaining arm has a nonempty moving high packet. The high
count is at least t+5 for a free charge and t+3 for a tower charge. -/
def HighPacketArm (t : Nat) :=
  ∀ {n z r D} {S : List (Fin 4)} {A P Q : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
    {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)},
    Opening S A d F w a xs → Reversed w ((a::xs)++ys) u ls → r ≤ n → Covers r ls →
    P ≠ Q → Avoids P (high r u ls) → ArmCharge t r u ls Q D → 0 < excess S d A →
    D < 2^(t+1)*count (AboveCut r ls) → (∀ i, Visits xs (F i)) →
    (∃ i, r ≤ (F i).val) → LeftBill t r (excess S d A) D ls

theorem large_of_high_packet (line : CorrectedLine t) (highCase : HighPacketArm t) :
    LargeArm t := by
  intro n z r D S A P Q d F w u a xs ys ls o rev hr cover ne off charge pos size
  obtain ⟨k,e,G,h,all,eq⟩ := o.normalize
  rw [← eq] at pos ⊢
  by_cases low : ∀ i, (G i).val < r
  · exact CorrectedLine.low_packet line h rev hr cover off charge all low
  obtain ⟨i,hi⟩ := Classical.not_forall.mp low
  exact highCase h rev hr cover ne off charge pos size all ⟨i,Nat.le_of_not_gt hi⟩

theorem step_of_high_packet (highCase : CorrectedLine t → HighPacketArm t) : CornerStep t :=
  corner_step_of_large (fun l => large_of_high_packet l (highCase l))

end Reduction

open Propagation

theorem six_fs_of_high_packet (cap : SlotCapacity.FiveCap)
    (arms : ∀ j, CorrectedLine j → HighPacketArm j)
    (schedules : ∀ j, 1 ≤ j → Schedules 0 j) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_corner_steps cap (fun j => step_of_high_packet (arms j)) schedules n

theorem six_essential_of_high_packet (cap : SlotCapacity.FiveCap)
    (arms : ∀ j, CorrectedLine j → HighPacketArm j)
    (schedules : ∀ j, 1 ≤ j → Schedules 0 j)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_corner_steps cap (fun j => step_of_high_packet (arms j)) schedules t e room

end Hanoi.Replay.Switch
