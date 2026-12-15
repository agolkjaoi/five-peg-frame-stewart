import HanoiReplayCornerOpening
import HanoiReplayCornerCore

/-! Connecting the strict four-peg opening to the actual six-peg
pair. Preparation letters are fully charged and never replayed. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n z p q t : Nat} {f : Fin n} {F : Fin z → Fin n}

theorem four_gain {c : Board n 4} {rs : List (Move n 4)} {S : List (Fin 4)} {A : Fin 4}
    (price : CorrectedPrice t) (s : Triangle S) (a : A ∈ S)
    (pr : Placed S c F) (tgt : c f ∈ S) (diff : A ≠ c f) (low : ∀ i, F i < f)
    (rest : ∀ j, j < f → c j ∈ S → c j ≠ A → ∃ i, F i = j)
    (leg : LegalPath c rs) (all : ∀ j, j ≠ f → Visits rs j) :
    ∃ X ∈ S, A ≠ X ∧ ∃ ms, Land S (c ∘ F) X ms ∧
      Score (2^(t+1)) (word c rs) (2*2^(t+1)*n + ms.length) (General.A 1 t + 2^z) := by
  obtain ⟨w,xs,o,done⟩ := pr.opening s a tgt diff low rest
  have path : LegalPath w (((f,c f)::xs)++rs) :=
    (legalPath_append ..).mpr ⟨o.legal,by rwa [done]⟩
  have hit (j) : Visits (((f,c f)::xs)++rs) j := by
    rw [visits_append,visits_cons]
    by_cases e : j = f
    · exact .inl (.inl e.symm)
    exact .inr (all _ e)
  have sc := price o path hit
  rw [done,List.length_cons,o.length] at sc
  obtain ⟨X,x,ax,eq⟩ := (s.near a (c ∘ F)).1
  obtain ⟨ms,l,len⟩ := s.land pr.resident x
  have cost := s.excess_cost a pr.resident
  refine ⟨X,x,ax,ms,l,sc.weaken ?_⟩
  omega

theorem map_landing {S : List (Fin p)} {T : List (Fin q)} {c : Board n p}
    {A : Fin p} {ms : List (Move n p)} (l : Land S c A ms)
    (G : Fin p → Fin q) (inj : ∀ i j, G i = G j → i = j) (into : ∀ i ∈ S, G i ∈ T) :
    ∃ vs, Land T (G ∘ c) (G A) vs ∧ vs.length = ms.length := by
  obtain ⟨vs,leg,endV,w,_⟩ := relabel G (fun _ => True)
    (fun i j _ _ => inj i j) _ _ l.legal (fun _ => trivial) (fun _ _ => trivial)
  refine ⟨vs,⟨leg,by rw [endV,l.last]; rfl,?_⟩,?_⟩
  · rw [w]
    intro Q out e he
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp he
    have left : x.1 ∈ S := Classical.byContradiction (fun no => (l.inside _ no _ m).1 rfl)
    have right : x.2 ∈ S := Classical.byContradiction (fun no => (l.inside _ no _ m).2 rfl)
    have u : G x.1 ≠ Q := fun e => out (e ▸ into _ left)
    have v : G x.2 ≠ Q := fun e => out (e ▸ into _ right)
    unfold renameEdge edge
    split <;> simp only <;> first | exact ⟨u,v⟩ | exact ⟨v,u⟩
  simpa only [List.length_map,length_word] using congrArg List.length w

/-- Encode just the pegs that the right arm can visit. -/
structure FourNames (B Q : Fin 6) where
  send : Fin 6 → Fin 4
  back : Fin 4 → Fin 6
  inj : ∀ i j, back i = back j → i = j
  inv : ∀ i, i ≠ B → i ≠ Q → back (send i) = i

variable {P B Q A : Fin 6} {S : List (Fin 6)} {c : Board n 6} {rs : List (Move n 6)}

def names (bq : B ≠ Q) : FourNames B Q where
  send := omitPeg (omitPeg B Q) ∘ omitPeg B
  back := liftPeg B ∘ liftPeg (omitPeg B Q)
  inj := fun _ _ h => lift_inj _ (lift_inj B h)
  inv := by
    intro i ib iq
    have ne : omitPeg B i ≠ omitPeg B Q := fun e => iq (omit_inj ib bq.symm e)
    simp only [Function.comp_apply,lift_omit _ _ ne,lift_omit _ _ ib]

theorem FourNames.separate (h : FourNames B Q) {i j} (ib : i ≠ B) (iq : i ≠ Q)
    (jb : j ≠ B) (jq : j ≠ Q) (e : h.send i = h.send j) : i = j :=
  (h.inv i ib iq).symm.trans ((congrArg h.back e).trans (h.inv j jb jq))

theorem FourNames.restore (h : FourNames B Q) (rb : Avoids B (word c rs))
    (rq : Avoids Q (word c rs)) :
    ((word c rs).map (renameEdge h.send)).map (renameEdge h.back) = word c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons m rs ih =>
    rw [word] at rb rq ⊢
    simp only [List.map_cons,rename_edge,h.inv _ rb.step.1.1 rq.step.1.1,
      h.inv _ rb.step.1.2 rq.step.1.2,ih rb.step.2 rq.step.2]

theorem FourNames.common (h : FourNames B Q) (m : Common P Q B S) :
    Triangle (S.map h.send) ∧ ∀ i ∈ S.map h.send, h.back i ∈ S := by
  refine ⟨⟨?_,by rw [List.length_map,m.size]⟩,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ m.nd
    intro i j x y ne eq
    obtain ⟨_,iq,ib⟩ := (m.mem _).mp x
    obtain ⟨_,jq,jb⟩ := (m.mem _).mp y
    exact ne (h.separate ib iq jb jq eq)
  intro i hit
  obtain ⟨j,x,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,jq,jb⟩ := (m.mem _).mp x
  rwa [h.inv _ jb jq]

theorem Packet.corrected (h : Packet c rs P Q B S A F f)
    (red : Reduced t rs F f) (price : CorrectedPrice t) : PacketGain t c rs S A F := by
  let g := names h.bq
  have fixed (i) (m : i ∈ S) : g.back (g.send i) = i :=
    g.inv _ ((h.mem _).mp m).2.2 ((h.mem _).mp m).2.1
  have valid (i) : c i ≠ B ∧ c i ≠ Q := by
    by_cases e : i = f
    · subst i
      exact ⟨((h.mem _).mp h.target).2.2,((h.mem _).mp h.target).2.1⟩
    exact ⟨h.rb.start (red.live i e),h.rq.start (red.live i e)⟩
  have undo (i) : g.back (g.send (c i)) = c i := g.inv _ (valid _).1 (valid _).2
  obtain ⟨ys,leg,_,w,hit⟩ := relabel g.send (fun i => i ≠ B ∧ i ≠ Q)
    (fun _ _ u v => g.separate u.1 u.2 v.1 v.2) _ _ h.legal valid
    (fun m v => ⟨h.rb.dests m v,h.rq.dests m v⟩)
  let T := S.map g.send
  obtain ⟨s,into⟩ := g.common h.toCommon
  have mem (i) (x : i ∈ S) : g.send i ∈ T := List.mem_map.mpr ⟨i,x,rfl⟩
  have recover (j) (m : (g.send ∘ c) j ∈ T) : c j ∈ S := by
    have x := into _ m
    simpa only [Function.comp_apply,undo] using x
  have pr : Placed T (g.send ∘ c) F :=
    ⟨fun i => mem _ (h.resident i),h.ord,fun i j e m => h.clear i j e (recover j m)⟩
  have diff : g.send A ≠ (g.send ∘ c) f := by
    intro e
    have u := congrArg g.back e
    rw [fixed _ h.peg,Function.comp_apply,undo] at u
    exact h.diff u
  have rest (j) (lt : j < f) (m : (g.send ∘ c) j ∈ T) (ne : (g.send ∘ c) j ≠ g.send A) :
      ∃ i, F i = j := h.rest j lt (recover _ m) (fun e => ne (congrArg g.send e))
  obtain ⟨X,x,ax,ms,l,sc⟩ := four_gain price s (mem _ h.peg) pr (mem _ h.target)
    diff h.low rest leg (fun i ne => hit i (red.live _ ne))
  obtain ⟨vs,v,len⟩ := map_landing l g.back g.inj into
  have board : g.back ∘ ((g.send ∘ c) ∘ F) = c ∘ F := by funext i; exact undo _
  rw [board] at v
  have score := sc.map g.back g.inj
  rw [w,g.restore h.rb h.rq] at score
  refine ⟨g.back X,into _ x,fun e => ax (g.inj _ _ ((fixed _ h.peg).trans e)),vs,v,?_⟩
  rw [len]
  have size := red.size h.idle
  have mul := congrArg (fun k => 2*2^(t+1)*k) size
  simp only [Nat.mul_add,Nat.mul_one] at mul
  exact score.weaken (by omega)

theorem reduced_of_corrected (price : CorrectedPrice t) : ReducedCases t :=
  fun h _ _ _ _ r => h.corrected r price

theorem short_of_steps (steps : ∀ j, j ≤ t → CornerStep j) : ShortStage 0 t :=
  short_of_reduced (reduced_of_corrected (corrected_induction steps).2)

open Propagation

theorem six_fs_of_corner_steps (cap : SlotCapacity.FiveCap)
    (steps : ∀ j, CornerStep j) (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_switch cap (fun _ _ => short_of_steps (fun j _ => steps j)) schedules n

theorem six_essential_of_corner_steps (cap : SlotCapacity.FiveCap)
    (steps : ∀ j, CornerStep j) (schedules : ∀ t, 1 ≤ t → Schedules 0 t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_positive cap
    (fun _ pos => six_price (short_of_steps (fun j _ => steps j)) (schedules _ pos)) t e room

end Hanoi.Replay.Switch
