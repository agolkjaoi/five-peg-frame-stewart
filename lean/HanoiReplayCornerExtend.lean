import HanoiReplayCornerFront

/-! The cost up to the next departure when some of the smaller ranks
are still on the initial peg. Appending stationary larger disks
leaves the excess unchanged. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n k r q e : Nat} {S : List (Fin p)} {A : Fin p} {T : Fin n → Prop}
    {w : Board n p} {xs ys : List (Move n p)} {a : Move n p}

theorem Triangle.extend_cost (s : Triangle S) (a : A ∈ S) (c : Board k p) (e : Nat) :
    nearCost S (stack c (fun _ : Fin e => A)) A + 2^k = nearCost S c A + 2^(k+e) := by
  induction e with
  | zero =>
    have eq : stack c (fun _ : Fin 0 => A) = c := by funext i;exact stack_left c _ i
    rw [eq];rfl
  | succ e ih =>
    rw [stack_base,(s.trim a _).1,← Nat.add_assoc k e 1,Nat.pow_succ]
    omega

def concatenate (F : Fin k → Fin n) (G : Fin e → Fin n) : Fin (k+e) → Fin n :=
  Fin.addCases (motive := fun _ => Fin n) F G

theorem concat_order {F : Fin k → Fin n} {G : Fin e → Fin n}
    (f : ∀ i j, i < j → F i < F j) (g : ∀ i j, i < j → G i < G j) (less : ∀ i j, F i < G j) :
    ∀ i j, i < j → concatenate F G i < concatenate F G j := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [concatenate,Fin.lt_def] at *
  · exact f _ _
  · intros;exact less _ _
  · omega
  · exact g _ _

theorem concat_all {F : Fin k → Fin n} {G : Fin e → Fin n}
    (f : ∀ i, T (F i)) (g : ∀ i, T (G i)) : ∀ i, T (concatenate F G i) := by
  intro i
  induction i using Fin.addCases with
  | left i => simpa [concatenate] using f i
  | right i => simpa [concatenate] using g i

theorem extended_gate {F : Fin k → Fin n} {G : Fin e → Fin n} {g : Fin n} {D : Fin p}
    {c : Board k p} (s : Triangle S) (a : A ∈ S) (res : Resident S c)
    (l : LegalPath w (xs++(g,D)::ys)) (on : Inside S (high r w (xs++(g,D)::ys)))
    (ord : ∀ i j, i < j → F i < F j) (ge : ∀ i, r ≤ (F i).val)
    (small : ∀ i, F i < g) (init : w ∘ F = c)
    (more : ∀ i j, i < j → G i < G j) (above : ∀ i, r ≤ (G i).val)
    (low : ∀ i, G i < g) (fixed : ∀ i, w (G i) = A) (less : ∀ i j, F i < G j)
    (highg : r ≤ g.val) (touch : run w xs g = A ∨ D = A) :
    nearCost S c A + 2^(k+e) ≤ (high r w xs).length + 2^k := by
  have board : w ∘ concatenate F G = stack c (fun _ => A) := by
    funext i
    induction i using Fin.addCases with
    | left i => simpa [concatenate] using congrFun init i
    | right i => simp [concatenate,fixed]
  have live : Resident S (stack c (fun _ : Fin e => A)) := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [stack_left];exact res i
    | right i => rw [stack_right];exact a
  have price := corner_before_move s a live board (concat_order ord more less)
    (concat_all (T := fun i => r ≤ i.val) ge above)
    (concat_all (T := fun i => i < g) small low) l on highg touch
  rw [← s.extend_cost a c e]
  exact Nat.add_le_add_right price _

theorem Opening.visited_count {d : Board (q+k) p} {F : Fin (q+k) → Fin n}
    (o : Opening S A d F w a xs) (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val)
    (ge : ∀ i, T i → r ≤ i.val) (seen : ∀ i, T i → Visits xs i) :
    count T ≤ k := by
  let L := (List.finRange k).map (fun i => F (Fin.natAdd q i))
  have le := Grosu.distinct_count (Replay.ranks T) L ((ranks_sorted T).imp Fin.ne_of_lt) (by
    intro i mem
    obtain ⟨b,hb,eq⟩ := seen i (mem_ranks.mp mem)
    obtain ⟨g,e⟩ := o.packet _ hb
    have f := e.trans eq
    have lo := (cut g).mpr (by rw [f];exact ge i (mem_ranks.mp mem))
    let j : Fin k := ⟨g.val-q,by omega⟩
    have same : Fin.natAdd q j = g := Fin.ext (Nat.add_sub_of_le lo)
    exact List.mem_map.mpr ⟨j,rank_mem _,by rw [same,f]⟩)
  simpa [L,count] using le


theorem Opening.start_A {d : Board (q+k) p} {F : Fin (q+k) → Fin n}
    (o : Opening S A d F w a xs) {g : Fin n} (small : g < a.1)
    (mem : w g ∈ S) : w g = A := by
  have free := o.legal.1.2 g small
  have ne : w a.1 ≠ a.2 := o.legal.1.1
  exact (o.tri.unique o.fromPeg o.toPeg ne mem free.1.symm free.2.symm).symm.trans
    (o.tri.unique o.fromPeg o.toPeg ne o.origin o.away.1.symm o.away.2.symm)

theorem Opening.depart_cost {d : Board (q+k) p} {F : Fin (q+k) → Fin n}
    {g : Fin n} {D : Fin p} {zs : List (Move n p)}
    (o : Opening S A d F w a xs) (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val)
    (all : ∀ i, Visits xs (F i))
    (leg : LegalPath (run w (a::xs)) (ys++(g,D)::zs))
    (on : Inside S (high r (run w (a::xs)) (ys++(g,D)::zs)))
    (ge : r ≤ g.val) (lt : g < a.1) (mem : w g ∈ S)
    (idle : ¬Visits ((a::xs)++ys) g)
    (big : ∀ i, T i → r ≤ i.val) (small : ∀ i, T i → i < g) (inS : ∀ i, T i → w i ∈ S) :
    nearCost S (upper (r := q) d) A + 2^(count T) ≤
      (high r (run w (a::xs)) ys).length + 2^k := by
  let H := fun i => T i ∧ Visits xs i
  let E := fun i => T i ∧ ¬Visits xs i
  have split : count T = count H + count E := count_union_disjoint
    (fun i => ⟨fun hi => (Classical.em (Visits xs i)).imp (And.intro hi) (And.intro hi),
      fun h => h.elim And.left And.left⟩)
    (fun _ x y => y.2 x.2)
  have size : count H ≤ k := o.visited_count cut (fun i h => big i h.1) (fun _ h => h.2)
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show count T ≤ k+count E by omega)
  apply Nat.le_trans (Nat.add_le_add_left exp _)
  let G : Fin k → Fin n := fun i => F (Fin.natAdd q i)
  have first : run w (a::xs) ∘ G = upper (r := q) d := by rw [← o.finish];rfl
  have hit (i) : E ((Replay.ranks E).get i) := mem_ranks.mp (List.get_mem _ i)
  have absent (i) : ¬ Visits (a::xs) ((Replay.ranks E).get i) := by
    rw [visits_cons]
    exact fun h => h.elim (Fin.ne_of_gt (Nat.lt_trans (small _ (hit i).1) lt)) (hit i).2
  have touch : run (run w (a::xs)) ys g = A := by
    rw [← run_append,run_stationary _ g _ (fun m hm e => idle ⟨m,hm,e⟩)]
    exact o.start_A lt mem
  apply extended_gate o.tri o.origin (fun i => o.resident _) leg on
    (fun i j h => o.ranks.order (Fin.natAdd q i) (Fin.natAdd q j) (by simpa [Fin.lt_def] using h))
    (fun i => (cut _).mp (Nat.le_add_right ..))
    (fun i => o.before_new all mem (fun h => idle ((visits_append ..).mpr (.inl h))) (Fin.natAdd q i))
    first (order_get _ (ranks_sorted E)) (fun i => big _ (hit i).1)
    (fun i => small _ (hit i).1) _ _ ge (.inl touch)
  · intro i
    rw [run_stationary _ _ _ (fun m hm e => absent i ⟨m,hm,e⟩)]
    exact o.start_A (Nat.lt_trans (small _ (hit i).1) lt) (inS _ (hit i).1)
  intro i j
  exact o.before_new all (inS _ (hit j).1) (absent j) _

end Hanoi.Replay.Switch
