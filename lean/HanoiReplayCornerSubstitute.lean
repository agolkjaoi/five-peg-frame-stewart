import HanoiReplayCornerInterleave

/-! Rebuilding the left arm from a new three-peg prefix and a
subsequence of the actual high suffix. The new prefix need not be a
subsequence. Only its length, peg set and price enter the argument. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n q r m j k t D : Nat} {U V : Word p}

theorem plays_split (h : Plays j (U++V)) :
    ∃ (b : Board j p) (us vs : List (Move j p)),
      LegalPath b us ∧ LegalPath (run b us) vs ∧
      (∀ i, Visits us i ∨ Visits vs i) ∧ word b us = U ∧ word (run b us) vs = V := by
  obtain ⟨b,ms,l,all,letters⟩ := h
  have size := congrArg List.length letters
  rw [length_word,List.length_append] at size
  let us := ms.take U.length
  let vs := ms.drop U.length
  have join : us++vs = ms := List.take_append_drop ..
  rw [← join] at l letters
  rw [word_append] at letters
  have len : (word b us).length = U.length := by
    rw [length_word,List.length_take,Nat.min_eq_left (by omega)]
  have first := congrArg (List.take U.length) letters
  rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at first
  rw [first] at letters
  exact ⟨b,us,vs,((legalPath_append ..).mp l).1,((legalPath_append ..).mp l).2,
    fun i => (visits_append ..).mp (by rw [join]; exact all i),first,List.append_cancel_left letters⟩

/-- A candidate on j active high disks. U may be freely chosen.
The later letters V must be available in order after the join. -/
def Rebuild (S : List (Fin p)) (budget : Nat) (Z : Word p) (μ L payment : Nat) :=
  ∃ j, ∃ U V : Word p, Plays j (U++V) ∧ Inside S U ∧ Fits S budget U ∧ V.Sublist Z ∧
    L + U.length + V.length ≤ payment + μ*j

section Four
variable {S : List (Fin 4)} {A : Fin 4} {d : Board (q+k) 4} {F : Fin (q+k) → Fin (r+m)}
  {w u : Board (r+m) 4} {a : Move (r+m) 4} {xs ys ls : List (Move (r+m) 4)}

theorem rebuild_arm (o : Opening S A d F w a xs) (pos : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (cover : Covers r ls)
    (replay : Rebuild S (saved S (upper (r := q) d) A)
      (high r (run w (a::xs)) ys) (2^(t+1))
      (2*2^(t+1)*count (AboveCut r ls) + excess S (upper (r := q) d) A)
      ((high r w ((a::xs)++ys)).length + D)) :
    LeftBill t r (excess S d A) D ls := by
  obtain ⟨j,U,V,play,inside,fits,sub,pay⟩ := replay
  obtain ⟨v,us,vs,l,lv,live,rfl,rfl⟩ := plays_split play
  let i : Fin (q+k) := ⟨q,by omega⟩
  have ge := Nat.le_trans ((cut i).mp (Nat.le_refl _)) (Nat.le_of_lt (o.larger i))
  have low : Covers r ((a::xs)++ys) := fun i lt => (rev.seen i).mp (cover i lt)
  obtain ⟨zs,lz,size,below,up⟩ := guard_tail rev.forward low ge lv sub
  obtain ⟨J,layout,hit⟩ := o.layout pos cut
  obtain ⟨b,bs,lb,join,small,above,cost⟩ :=
    layout.replace o.tri l inside (o.positive_saved pos all) fits
  have leg : LegalPath b (bs++zs) := (legalPath_append ..).mpr ⟨lb,by rw [join]; exact lz⟩
  have active (i) : Visits (bs++zs) i := by
    rw [visits_append]
    induction i using Fin.addCases with
    | left i =>
      rcases below i with v|v
      · obtain ⟨k,e⟩ := hit i v
        rw [← e];exact .inl (small k)
      exact .inr v
    | right i => exact (live i).imp (above i) (up i)
  have support : Support 4 (2^(t+1)) (K 1 t) := line 1 t (fun h _ => four h)
  have price := support _ _ leg active
  have budget := o.replacement_budget (cost := bs.length-us.length) pos cut (by
    have mul := Nat.mul_le_mul_right (saved S (upper (r := q) d) A) (Nat.two_pow_pos q)
    rw [Nat.one_mul] at mul
    omega)
  have split := split_cost r w (a::xs)
  rw [LeftBill,rev.length,above_total (Nat.le_add_right r m) cover,List.length_append,Nat.mul_add]
  rw [length_word,length_word,high_append,List.length_append,Nat.mul_assoc] at pay
  rw [Nat.mul_add,List.length_append] at price
  omega

end Four

end Hanoi.Replay.Switch
