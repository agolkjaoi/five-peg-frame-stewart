import HanoiReplayCornerArms

/-! Corrected lines on paths with stationary ranks. First trim the
description of the packet, then compress the entire path. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {n k p z t r : Nat} {S : List (Fin p)} {A : Fin p} {a : Move n p}
  {w : Board n p} {xs ys : List (Move n p)}

theorem Opening.trim_last {d : Board (z+1) p} {F : Fin (z+1) → Fin n}
    (h : Opening S A d F w a xs) (idle : ¬ Visits ((a::xs)++ys) (F (Fin.last z))) :
    Opening S A (above d) (F ∘ Fin.castSucc) w a xs ∧
    excess S (above d) A = excess S d A := by
  have stay := run_stationary w (F (Fin.last z)) (a::xs)
    (fun m hm e => idle ⟨m,List.mem_append.mpr (.inl hm),e⟩)
  have bottom : d (Fin.last z) = A := by
    rw [← h.finish]; exact stay.trans (h.tower _)
  have board := base_above d
  rw [bottom] at board
  obtain ⟨_,savedEq,excessEq⟩ := h.tri.trim h.origin (above d)
  rw [board] at savedEq excessEq
  refine ⟨⟨h.tri,h.origin,⟨fun i => h.ranks.resident _,fun i j lt =>
    h.ranks.order _ _ (Fin.castSucc_lt_castSucc_iff.mpr lt),?_⟩,
    fun _ => h.tower _,fun _ => h.larger _,h.fromPeg,h.toPeg,h.away,h.legal,h.inside,?_,?_,
    h.resident.above,?_,?_⟩,excessEq.symm⟩
  · intro i j lt mem
    obtain ⟨b,e⟩ := h.ranks.clean i.castSucc j lt mem
    induction b using Fin.lastCases with
    | last =>
      have g := h.ranks.order _ _ (Fin.castSucc_lt_last i)
      change j < F i.castSucc at lt
      omega
    | cast b => exact ⟨b,e⟩
  · intro m hm
    obtain ⟨i,e⟩ := h.packet m hm
    induction i using Fin.lastCases with
    | last => exact False.elim (idle ⟨m,List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hm)),e.symm⟩)
    | cast i => exact ⟨i,e⟩
  · rw [← h.finish]; rfl
  · have e := dist_base S (above d) A A
    rw [board,if_pos rfl] at e
    exact h.length.trans e
  obtain ⟨L,u,v⟩ := h.cover
  exact ⟨L,u,by rwa [← savedEq]⟩

theorem Opening.active_packet {d : Board z p} {F : Fin z → Fin n}
    (h : Opening S A d F w a xs) (l : LegalPath w ((a::xs)++ys)) :
    ∃ j, ∃ (e : Board j p) (G : Fin j → Fin n), Opening S A e G w a xs ∧
      (∀ i, Visits ((a::xs)++ys) (G i)) ∧ excess S e A = excess S d A := by
  induction z with
  | zero => exact ⟨_,_,_,h,fun i => Fin.elim0 i,rfl⟩
  | succ z ih =>
    by_cases live : Visits ((a::xs)++ys) (F (Fin.last z))
    · refine ⟨_,_,_,h,?_,rfl⟩
      intro i
      induction i using Fin.lastCases with
      | last => exact live
      | cast i =>
        apply Classical.byContradiction
        intro idle
        have lt := h.ranks.order _ _ (Fin.castSucc_lt_last i)
        exact (barrier _ _ lt w _ l idle).1 ((h.tower _).trans (h.tower _).symm) live
    obtain ⟨k,eq⟩ := h.trim_last live
    obtain ⟨j,e,G,u,all,same⟩ := ih k
    exact ⟨j,e,G,u,all,same.trans eq⟩


/-- G enumerates retained ranks. Its inverse R only needs to be
correct on them, so the same map can also be used for the cover list. -/
structure Compression (T : Fin n → Prop) (G : Fin k → Fin n) (R : Fin n → Fin k) : Prop where
  ord : ∀ i j, i < j → G i < G j
  selected : ∀ i, T (G i)
  back : ∀ j, T j → G (R j) = j

variable {T : Fin n → Prop} {G : Fin k → Fin n} {R : Fin n → Fin k}

theorem compress (T : Fin n → Prop) {j : Fin n} (hit : T j) :
    ∃ R, Compression T (ranks T).get R := by
  classical
  obtain ⟨b,_⟩ := (members T j).mp hit
  have ex (i) (h : T i) := (members T i).mp h
  refine ⟨fun i => if h : T i then Classical.choose (ex i h) else b,
    order_get _ (ranks_sorted T),fun i => mem_ranks.mp (List.get_mem _ i),?_⟩
  intro i h
  rw [dif_pos h]
  exact Classical.choose_spec (ex i h)

theorem Compression.inj (h : Compression T G R) {i j} (e : G i = G j) : i = j := by
  by_cases a : i < j
  · have := h.ord i j a; omega
  by_cases b : j < i
  · have := h.ord j i b; omega
  omega

theorem Compression.order (h : Compression T G R) {i j} (a : T i) (b : T j)
    (lt : i < j) : R i < R j := by
  have e := h.back _ a
  have f := h.back _ b
  by_cases eq : R i = R j
  · rw [eq] at e; omega
  by_cases gt : R j < R i
  · have := h.ord _ _ gt; omega
  omega

def renumber (R : Fin n → Fin k) (m : Move n p) : Move k p := (R m.1,m.2)

theorem Compression.path (h : Compression T G R) (l : LegalPath w xs)
    (live : ∀ m ∈ xs, T m.1) :
    LegalPath (w ∘ G) (xs.map (renumber R)) ∧
    run (w ∘ G) (xs.map (renumber R)) = run w xs ∘ G ∧
    word (w ∘ G) (xs.map (renumber R)) = word w xs := by
  induction xs generalizing w with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons m xs ih =>
    have back := h.back _ (live m List.mem_cons_self)
    have move : Legal (w ∘ G) (renumber R m) := by
      change w (G (R m.1)) ≠ m.2 ∧ ∀ i, i < R m.1 →
        w (G i) ≠ w (G (R m.1)) ∧ w (G i) ≠ m.2
      rw [back]
      exact ⟨l.1.1,fun i lt => l.1.2 _ (by simpa [back] using h.ord _ _ lt)⟩
    have eq : place (w ∘ G) (R m.1) m.2 = place w m.1 m.2 ∘ G := by
      funext i
      by_cases same : i = R m.1
      · simp [place,same,back]
      have ne : G i ≠ m.1 := fun e => same (h.inj (e.trans back.symm))
      simp [place,ne,same]
    obtain ⟨leg,last,letters⟩ := ih l.2 (fun a ha => live a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons]
    refine ⟨⟨move,?_⟩,?_,?_⟩
    · simpa only [renumber,eq] using leg
    · simp only [run,renumber,eq,last]
    · simp only [word,renumber,eq,letters,Function.comp_apply,back]


theorem Compression.opening {d : Board z p} {F : Fin z → Fin n}
    (h : Compression T G R) (o : Opening S A d F w a xs)
    (head : T a.1) (keep : ∀ i, T (F i)) :
    Opening S A d (R ∘ F) (w ∘ G) (renumber R a) (xs.map (renumber R)) := by
  have eq (i) := h.back _ (keep i)
  have live (m) (hm : m ∈ a::xs) : T m.1 := by
    rcases List.mem_cons.mp hm with rfl|v
    · exact head
    obtain ⟨i,e⟩ := o.packet _ v
    rw [← e]; exact keep _
  obtain ⟨leg,last,letters⟩ := h.path o.legal live
  rw [List.map_cons] at leg last letters
  have guard : (w ∘ G) (renumber R a).1 = w a.1 := by simp [renumber,h.back _ head]
  refine ⟨o.tri,o.origin,⟨?_,fun i j lt => h.order (keep i) (keep j) (o.ranks.order _ _ lt),?_⟩,
    ?_,fun i => h.order (keep i) head (o.larger _),by rw [guard]; exact o.fromPeg,
    o.toPeg,by rw [guard]; exact o.away,leg,by rw [letters]; exact o.inside,?_,?_,
    o.resident,by rw [List.length_map,o.length],?_⟩
  · intro i
    simpa [eq] using o.ranks.resident i
  · intro i j lt mem
    have less := h.ord _ _ lt
    simp only [Function.comp_apply,eq] at less
    obtain ⟨b,e⟩ := o.ranks.clean i (G j) less mem
    exact ⟨b,h.inj ((eq b).trans e)⟩
  · intro i; simp [eq,o.tower]
  · intro m hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,e⟩ := o.packet _ hb
    exact ⟨i,congrArg R e⟩
  · rw [last,← o.finish]
    funext i; simp [eq]
  obtain ⟨L,cost,pay⟩ := o.cover
  refine ⟨L.map (renumber R),?_,by rwa [List.length_map]⟩
  rw [← List.map_cons]
  intro m hm ne
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨b,cost b hb (by simpa [renumber,h.back _ (live _ hb)] using ne),rfl⟩

section Price
variable {S : List (Fin 4)} {A : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
  {w : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)}

theorem CorrectedLine.sparse (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (leg : LegalPath w ((a::xs)++ys)) :
    2^(t+1)*count (Visits ((a::xs)++ys)) + excess S d A ≤
      ((a::xs)++ys).length + K 1 t := by
  let T := Visits ((a::xs)++ys)
  have head : T a.1 := ⟨_,List.mem_append.mpr (.inl List.mem_cons_self),rfl⟩
  obtain ⟨R,h⟩ := compress T head
  obtain ⟨_,_,_,k,keep,eq⟩ := o.active_packet leg
  have u := h.opening k head keep
  have l := (h.path leg (fun m hm => ⟨m,hm,rfl⟩)).1
  have live (i) : Visits (((a::xs)++ys).map (renumber R)) i := by
    obtain ⟨m,hm,e⟩ := h.selected i
    exact ⟨renumber R m,List.mem_map.mpr ⟨m,hm,rfl⟩,h.inj ((h.back _ ⟨m,hm,rfl⟩).trans e)⟩
  simp only [List.map_append,List.map_cons] at live l
  have low := line u l live
  rw [eq] at low
  simpa only [List.length_append,List.length_cons,List.length_map] using low

end Price


theorem CorrectedLine.small_arm {S : List (Fin 4)} {A : Fin 4} {d : Board z 4}
    {F : Fin z → Fin n} {w u : Board n 4} {a : Move n 4}
    {xs ys ls : List (Move n 4)} {D : Nat}
    (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (rev : Reversed w ((a::xs)++ys) u ls) (small : 2^(t+1)*count (AboveCut r ls) ≤ D) :
    LeftBill t r (excess S d A) D ls := by
  have low := CorrectedLine.sparse line o rev.forward
  rw [LeftBill,rev.length,count_congr rev.seen]
  omega

/-- The remaining counts exceed the threshold for keeping the entire upper arm. -/
theorem ArmCharge.above_limit {D : Nat} {u : Board n 4} {ls : List (Move n 4)} {J : Fin 4}
    (h : ArmCharge t r u ls J D) (large : D < 2^(t+1)*count (AboveCut r ls)) :
    (D = 2^(t+1)*(t+4) ∧ t+5 ≤ count (AboveCut r ls)) ∨
    (D = 2^(t+1)*(t+2)+1 ∧ TowerEnd r u ls J ∧ t+3 ≤ count (AboveCut r ls)) := by
  rcases h with rfl|⟨rfl,tower⟩
  · exact .inl ⟨rfl,Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt large (Nat.mul_le_mul_left _ le))⟩
  exact .inr ⟨rfl,tower,Nat.lt_of_not_ge (fun le =>
    Nat.not_le_of_lt large (Nat.le.step (Nat.mul_le_mul_left _ le)))⟩

def LargeArm (t : Nat) :=
  ∀ {n z r D} {S : List (Fin 4)} {A P Q : Fin 4} {d : Board z 4} {F : Fin z → Fin n}
    {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)},
    Opening S A d F w a xs → Reversed w ((a::xs)++ys) u ls → r ≤ n → Covers r ls →
    P ≠ Q → Avoids P (high r u ls) → ArmCharge t r u ls Q D → 0 < excess S d A →
    D < 2^(t+1)*count (AboveCut r ls) → LeftBill t r (excess S d A) D ls

theorem left_arm_of_large (line : CorrectedLine t) (large : LargeArm t) : LeftArm t := by
  intro n z r D S A P Q d F w u a xs ys ls o rev b lo ne off charge
  by_cases e : excess S d A = 0
  · rw [e]
    exact charge.zero b rev.back lo off
  by_cases small : 2^(t+1)*count (AboveCut r ls) ≤ D
  · exact CorrectedLine.small_arm line o rev small
  exact large o rev b lo ne off charge (by omega) (by omega)

theorem corner_step_of_large (large : CorrectedLine t → LargeArm t) : CornerStep t :=
  corner_step_of_arm (fun l => left_arm_of_large l (large l))

end Hanoi.Replay.Switch
