import HanoiReplayMount

/-! Isolate the correction for the four-peg arm. The left price is
proved by mounting a three-peg tower with a prescribed real top. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual

variable {n z t : Nat} {S : List (Fin 6)} {P Q B A X : Fin 6}
  {c : Board n 6} {as bs rs : List (Move n 6)} {f g : Fin n} {F : Fin z → Fin n}

/-- Only the four-peg arm and its small packet. The inactive disk f
can be activated in a preparation once the packet is gathered on A. -/
structure Packet (c : Board n 6) (rs : List (Move n 6)) (P Q B : Fin 6)
    (S : List (Fin 6)) (A : Fin 6) (F : Fin z → Fin n) (f : Fin n) : Prop
    extends Common P Q B S where
  legal : LegalPath c rs
  rq : Avoids Q (word c rs)
  rb : Avoids B (word c rs)
  peg : A ∈ S
  target : c f ∈ S
  diff : A ≠ c f
  idle : ¬Visits rs f
  ord : ∀ i j, i < j → F i < F j
  low : ∀ i, F i < f
  live : ∀ i, Visits rs (F i)
  resident : ∀ i, c (F i) ∈ S
  clear : ∀ i j, j < F i → c j ∈ S → ∃ a, F a = j
  rest : ∀ j, j < f → c j ∈ S → c j ≠ A → ∃ a, F a = j

/-- The missing gain may be supplied by a strict right-arm price.
The cost of landing on X is the only information needed by the left. -/
def PacketGain (t : Nat) (c : Board n 6) (rs : List (Move n 6))
    (S : List (Fin 6)) (A : Fin 6) (F : Fin z → Fin n) :=
  ∃ X ∈ S, A ≠ X ∧ ∃ ms, Land S (c ∘ F) X ms ∧
    Score (2^(t+1)) (word c rs)
      (2*2^(t+1)*count (Visits rs) + 2*2^(t+1) + ms.length)
      (General.A 1 t + 2^z)

/-- The two gatherings together cost at most a single complete transfer. -/
def Direct (S : List (Fin 6)) (A : Fin 6) (d : Board z 6) :=
  ∃ X ∈ S, A ≠ X ∧ ∃ ms us, Land S d X ms ∧ Land S d A us ∧
    ms.length + us.length + 1 ≤ 2^z

theorem Packet.prepend (h : Packet c rs P Q B S A F f)
    {us : List (Move z 6)} (land : Land S (c ∘ F) A us) :
    ∃ U, Inside S U ∧ U.length = us.length + 1 ∧
      Plays (count (Visits rs)+1) (U++word c rs) := by
  obtain ⟨Y,y,ay,fy⟩ := spare h.nd h.size h.peg h.target h.diff
  obtain ⟨vs,lv,w,_,last,still,moved⟩ := mount_path F h.ord (d := c) (u := c ∘ F)
    (fun _ => rfl) h.clear land.legal land.inside
  have fixed := still f (fun i => Fin.ne_of_lt (h.low i))
  have step : Legal (run c vs) (f,Y) := by
    change run c vs f ≠ Y ∧ ∀ j, j < f → run c vs j ≠ run c vs f ∧ run c vs j ≠ Y
    rw [fixed]
    refine ⟨fy,?_⟩
    intro j lt
    by_cases hit : ∃ i, F i = j
    · obtain ⟨i,rfl⟩ := hit
      rw [last,land.last]
      exact ⟨h.diff,ay⟩
    rw [still j (fun i e => hit ⟨i,e⟩)]
    have no : ∀ D ∈ S, A ≠ D → c j ≠ D := by
      intro D ds ad eq
      exact hit (h.rest j lt (eq.symm ▸ ds) (eq.symm ▸ ad.symm))
    exact ⟨no _ h.target h.diff,no _ y ay⟩
  let xs := vs++[(f,Y)]
  have lx : LegalPath c xs := (legalPath_append ..).mpr ⟨lv,step,trivial⟩
  have letters : word c xs = word (c ∘ F) us ++ [edge (c f) Y] := by
    rw [word_append,w,word,word,fixed]
  have inc : Inside S (word c xs) := by
    rw [letters]
    intro D no
    exact (land.inside D no).append (Avoids.single (fun e => no (e ▸ h.target)) (fun e => no (e ▸ y)))
  have only : ∀ j, Visits xs j → Visits rs j ∨ j = f := by
    intro j v
    rcases (visits_append ..).mp v with old | edge
    · obtain ⟨i,rfl⟩ := moved j old
      exact .inl (h.live i)
    exact .inr (by simpa [Visits,eq_comm] using edge)
  obtain ⟨ys,ly,endY,wy,hit⟩ := backwards _ _ lx
  have path : LegalPath (run c xs) (ys++rs) :=
    (legalPath_append ..).mpr ⟨ly,by rw [endY]; exact h.legal⟩
  have size : count (Visits (ys++rs)) = count (Visits rs)+1 := by
    rw [← count_one f,← count_add (fun i (v : Visits rs i) (e : i = f) => h.idle (e ▸ v))]
    apply count_congr
    intro i
    rw [visits_append,hit]
    have vf : Visits xs f := (visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩)
    exact ⟨fun a => a.elim (only i) Or.inl,
      fun a => a.elim Or.inr (fun e => .inl (e.symm ▸ vf))⟩
  have play := active _ _ path
  rw [size,word_append,endY,wy] at play
  refine ⟨_,fun D no => (inc D no).reverse,?_,play⟩
  rw [letters,List.length_reverse,List.length_append,length_word]
  rfl

theorem Packet.direct (h : Packet c rs P Q B S A F f)
    (cheap : Direct S A (c ∘ F)) (t : Nat) :
    PacketGain t c rs S A F := by
  obtain ⟨X,x,ax,ms,us,l,r,cost⟩ := cheap
  obtain ⟨U,inside,len,play⟩ := h.prepend r
  have score := short_prepared h.toCommon play inside (.refl _) h.rq h.rb t
  refine ⟨X,x,ax,ms,l,score.weaken ?_⟩
  rw [Nat.mul_succ]
  omega

/-- Only the right arm remains in this hypothesis. A direct three-peg
transfer is already covered by Packet.direct. -/
def PacketPrice (t : Nat) :=
  ∀ {n z} {c : Board n 6} {rs : List (Move n 6)} {P Q B S A} {F : Fin z → Fin n} {f},
    Packet c rs P Q B S A F f → 2 ≤ z → z ≤ t+2 → ¬Direct S A (c ∘ F) →
      PacketGain t c rs S A F

theorem Corner.packet (h : Corner t c as bs rs P Q B S g f)
    (index : ∀ j, Visits (as++bs) j ∧ Visits rs j ↔ ∃ i, F i = j)
    (ord : ∀ i j, i < j → F i < F j) :
    Packet c rs P Q B S (c g) F f := by
  have sh (i) := (index _).mpr ⟨i,rfl⟩
  have low (i) := h.small _ (sh i).1 (sh i).2
  have rest := h.nd.mem_erase_iff.mp h.next.1
  refine ⟨h.toCommon,h.right,h.rq,h.rb,h.first.mem,rest.2,rest.1.symm,h.next.2.1,ord,
    fun i => Nat.lt_trans (low i) h.order,fun i => (sh i).2,?_,?_,?_⟩
  · exact fun i => (h.mem _).mpr ⟨h.op.start (sh i).1,h.rq.start (sh i).2,h.rb.start (sh i).2⟩
  · exact fun i j lt mem => (index j).mp (h.first.below j (Nat.lt_trans lt (low i)) mem)
  exact fun j lt mem diff => (index j).mp
    (h.next.2.2 j lt (h.nd.mem_erase_iff.mpr ⟨diff,mem⟩))

theorem Corner.pay (h : Corner t c as bs rs P Q B S g f)
    (size : count (fun i => Visits (as++bs) i ∧ Visits rs i) = z)
    (index : ∀ j, Visits (as++bs) j ∧ Visits rs j ↔ ∃ i, F i = j)
    (ord : ∀ i j, i < j → F i < F j)
    (gain : PacketGain t c rs S (c g) F) :
    GoalAt t c as bs rs := by
  obtain ⟨X,x,ax,ms,l,right⟩ := gain
  obtain ⟨k,sz⟩ := Nat.exists_eq_add_of_le (show z ≤ t+2 by rw [← size]; exact h.max_size)
  obtain ⟨us,legal,inside,live,cost⟩ := l.activate h.nd h.size h.first.mem x ax k
  have low (i) : F i < g := by
    have sh := (index _).mpr ⟨i,rfl⟩
    exact h.small _ sh.1 sh.2
  obtain ⟨a,num,play⟩ := mount h.left h.first.idle F ord low
    (fun j lt mem => (index j).mp (h.first.below j lt mem)) us legal live inside
  rw [word_append] at play
  have op := h.op
  rw [word_append] at op
  have left := prepared_split (.refl _) play h.ne
    ((inside _ h.out.1).reverse.append op) (inside _ h.out.2.1).reverse h.oq t
  unfold GoalAt
  apply pair_of_scores left right
  rw [List.length_reverse,length_word,length_word,Nat.sub_self]
  change _ ≤ _ + (General.A 2 t + towerChargeAt 1 t + as.length)
  have gap : General.A 1 t = towerChargeAt 1 t + General.K 0 (t+1) := free_charge 0 t
  have base : General.K 0 (t+1)+1 = 2*2^(t+1)*(t+3) := by
    have e := three_exact (t+1)
    rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2] at e
    rw [General.K,← show t+1+2 = t+3 by omega]; exact e
  rw [← sz,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2] at cost
  have total := count_union h.cover
  rw [size] at total
  have bound : n+(t+3) ≤ a + count (Visits rs) := by omega
  have mul := Nat.mul_le_mul_left (2*2^(t+1)) bound
  rw [Nat.mul_add _ n,Nat.mul_add _ a] at mul
  omega

theorem corner_of_packet (price : PacketPrice t) : CornerPrice t := by
  intro n c as bs rs P Q B S g f h
  let D := fun i => Visits (as++bs) i ∧ Visits rs i
  have ord := order_get _ (ranks_sorted D)
  have p := h.packet (members D) ord
  apply h.pay (z := (ranks D).length) rfl (members D) ord
  by_cases easy : Direct S (c g) (c ∘ (ranks D).get)
  · exact p.direct easy t
  exact price p h.min_size h.max_size easy

theorem land_three (nd : S.Nodup) (sz : S.length = 3) (a : A ∈ S)
    (d : Board z 6) (inside : ∀ i, d i ∈ S) :
    ∃ us, Land S d A us ∧ us.length + 1 ≤ 2^z := by
  induction z generalizing A with
  | zero => exact ⟨[],⟨trivial,by funext i; exact Fin.elim0 i,
      fun _ _ => by simp [word,Avoids]⟩,Nat.le_refl _⟩
  | succ z ih =>
    let top : Board z 6 := fun i => d i.castSucc
    let D := d (Fin.last z)
    have inTop (i) : top i ∈ S := inside _
    have dm : D ∈ S := inside _
    have eq : d = withBase top D := by
      funext i
      induction i using Fin.lastCases <;> simp [top,D,withBase]
    rw [eq]
    by_cases same : D = A
    · rw [same]
      obtain ⟨us,l,len⟩ := ih a top inTop
      obtain ⟨leg,last,w,_⟩ := liftPath A l.legal
      refine ⟨_,⟨leg,by rw [last,l.last,base_same],by rw [w]; exact l.inside⟩,?_⟩
      rw [liftMoves,List.length_map,Nat.pow_succ]
      omega
    obtain ⟨X,x,dx,ax⟩ := spare nd sz dm a same
    obtain ⟨us,u,len⟩ := ih x top inTop
    obtain ⟨vs,v,price⟩ := full_three nd sz x a ax.symm z
    refine ⟨_,u.extend dm a dx same ax.symm v,?_⟩
    simp only [bottom,List.length_append,liftMoves,List.length_map,List.length_cons,
      List.length_nil,Nat.pow_succ]
    omega

/-- A failure of the packet price is confined to a bounded band of
active counts and a short actual word at each slope. -/
structure PacketBand (t v w : Nat) : Prop where
  many : Propagation.start 1 (t+4) < v+2
  short : w + General.A 1 t < 2*2^(t+1)*(v+1)
  upper : 2*2^(t+1)*v + General.A 1 t < General.K 1 (t+2) + 2*2^(t+1)

theorem Packet.band (h : Packet c rs P Q B S A F f)
    (miss : ¬PacketGain t c rs S A F) :
    PacketBand t (count (Visits rs)) rs.length := by
  obtain ⟨ms,l,len⟩ := land_three h.nd h.size h.target (c ∘ F) h.resident
  have no : ¬Score (2^(t+1)) (word c rs)
      (2*2^(t+1)*(count (Visits rs)+1)) (General.A 1 t + 1) := by
    intro sc
    apply miss
    exact ⟨_,h.target,h.diff,ms,l,sc.weaken (by rw [Nat.mul_succ]; omega)⟩
  have live := active _ _ h.legal
  have small : Propagation.start 1 (t+4) < count (Visits rs)+2 := by
    apply Nat.lt_of_not_ge
    intro le
    apply no
    apply live.keep
    have mul := Nat.mul_le_mul_left (2^(t+1)) le
    rw [Nat.mul_add] at mul
    rw [free_constant,Nat.mul_succ,Nat.mul_assoc]
    omega
  have short : rs.length + General.A 1 t + 1 < 2*2^(t+1)*(count (Visits rs)+1) := by
    apply Nat.lt_of_not_ge
    intro le
    exact no (Score.empty (by rw [length_word]; omega))
  refine ⟨small,by omega,?_⟩
  have off := h.rb.mapOmit h.rq h.bq
  have line4 : Support 4 (2^(t+2+1)) (General.K 1 (t+2)) :=
    line 1 (t+2) (fun i _ => four i)
  have bound := line4.play ((live.omit h.rb).omit off)
  rw [List.length_map,List.length_map,length_word,Nat.pow_succ 2 (t+2),
    Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,Nat.mul_comm _ 2,
    Nat.mul_assoc] at bound
  rw [Nat.mul_succ] at short
  omega

/-- This formulation puts no condition on the other arm, and quantifies
only over the band not settled by keeping all or none of the letters. -/
def PacketCases (t : Nat) :=
  ∀ {n z} {c : Board n 6} {rs : List (Move n 6)} {P Q B S A} {F : Fin z → Fin n} {f},
    Packet c rs P Q B S A F f → 2 ≤ z → z ≤ t+2 → ¬Direct S A (c ∘ F) →
      PacketBand t (count (Visits rs)) rs.length → PacketGain t c rs S A F

theorem packet_price (cases : PacketCases t) : PacketPrice t := by
  intro n z c rs P Q B S A F f h two few hard
  exact Classical.byContradiction (fun miss => miss (cases h two few hard (h.band miss)))

theorem packet_level_five {v w : Nat} (band : PacketBand 1 v w) :
    14 ≤ v ∧ v ≤ 25 ∧ w + 60 < 8*(v+1) := by
  obtain ⟨a,b,d⟩ := band
  simp [startFour,free_constant,General.K,threeDeficit,IntervalBound.tri] at a b d
  omega

theorem short_of_packet (cases : PacketCases t) : ShortStage 0 t :=
  short_of_corner (corner_of_packet (packet_price cases))

open Propagation

theorem six_fs_of_packets (cap : SlotCapacity.FiveCap)
    (packets : ∀ t, 1 ≤ t → PacketCases t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t) (n : Nat) :
    Plan 3 n (distance 3 n) ∧ (∀ f, Plan 3 n f → distance 3 n ≤ f) ∧
      TowerLowerBound n 6 (distance 3 n) :=
  six_fs_of_switch cap (fun t pos => short_of_packet (packets t pos)) schedules n

theorem six_essential_of_packets (cap : SlotCapacity.FiveCap)
    (packets : ∀ t, 1 ≤ t → PacketCases t)
    (schedules : ∀ t, 1 ≤ t → Schedules 0 t)
    (t e : Nat) (room : e ≤ width 3 (t+3)) :
    ∃ f, ChangingPath (start 3 (t+3)+e) 6 f ∧
      4*f = cost 3 (t+3) e + 11 ∧
      EssentialLowerBound (start 3 (t+3)+e) 6 f :=
  six_essential_of_positive cap (fun j pos =>
    six_price (short_of_packet (packets j pos)) (schedules j pos)) t e room

end Hanoi.Replay.Switch
