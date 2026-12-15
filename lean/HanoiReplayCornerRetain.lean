import HanoiReplayCornerCorridor

/-! Retain the actual opening through the last first visit. From
then on all the high moves can be removed, preserving all low moves. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n r k z t D : Nat} {S : List (Fin p)} {Q : Fin p}
    {w u : Board n p} {xs ys ls : List (Move n p)}

theorem last_new (T : Fin n → Prop)
    (full : ∀ i, T i → Visits (xs++ys) i) (new : ∃ i, T i ∧ ¬Visits xs i) :
    ∃ pre b post, ys = pre ++ b::post ∧ T b.1 ∧ ¬Visits (xs++pre) b.1 ∧
      ∀ i, T i → Visits ((xs++pre)++[b]) i := by
  induction ys generalizing xs with
  | nil =>
    obtain ⟨i,hi,no⟩ := new
    exact False.elim (no (by simpa using full i hi))
  | cons b ys ih =>
    by_cases done : ∀ i, T i → Visits (xs++[b]) i
    · obtain ⟨i,hi,no⟩ := new
      have hit := ((visits_append ..).mp (done i hi)).resolve_left no
      have eq : b.1 = i := by simpa [Visits] using hit
      exact ⟨[],b,ys,rfl,by rwa [eq],by simpa [eq],by simpa⟩
    obtain ⟨i,h⟩ := Classical.not_forall.mp done
    have miss : T i ∧ ¬ Visits (xs++[b]) i := Classical.byContradiction
      (fun bad => h (fun t => Classical.byContradiction (fun no => bad ⟨t,no⟩)))
    obtain ⟨pre,a,post,eq,mem,idle,all⟩ :=
      ih (xs := xs++[b]) (by simpa using full) ⟨i,miss⟩
    exact ⟨b::pre,a,post,by simp [eq],mem,by simpa using idle,by simpa using all⟩

theorem retain_path (bound : r ≤ n) (leg : LegalPath w (xs++ys))
    (all : ∀ i, AboveCut r (xs++ys) i → Visits xs i) :
    ∃ us, LegalPath w (xs++us) ∧ (∀ i, Visits (xs++ys) i → Visits (xs++us) i) ∧
      us.length + (high r (run w xs) ys).length = ys.length := by
  obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le bound
  subst n
  let c := run w xs
  obtain ⟨front,back⟩ := (legalPath_append ..).mp leg
  obtain ⟨us,l,_,len,hit,_⟩ := substitute (lower c) (upper c) ys (upper c) []
    (by rw [stack_lower_upper];exact back) trivial (List.nil_sublist _)
  rw [stack_lower_upper] at l len
  refine ⟨us,(legalPath_append ..).mpr ⟨front,l⟩,?_,by simpa only [List.length_nil,Nat.add_zero] using len⟩
  intro i vi
  rw [visits_append]
  induction i using Fin.addCases with
  | left i => exact ((visits_append ..).mp vi).imp id (hit i)
  | right i => exact .inl (all _ ⟨Nat.le_add_right ..,vi⟩)

theorem retain_price {w u : Board n 4} {a : Move n 4}
    {xs ys rest ls : List (Move n 4)} {F : Fin z → Fin n} {S : List (Fin 4)}
    {A : Fin 4} {d : Board z 4}
    (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (rev : Reversed w (((a::xs)++ys)++rest) u ls)
    (bound : r ≤ n) (paid : 2^(t+1)*count (AboveCut r ls) ≤
      (high r (run w ((a::xs)++ys)) rest).length + D)
    (all : ∀ i, AboveCut r ls i → Visits ((a::xs)++ys) i) :
    LeftBill t r (excess S d A) D ls := by
  obtain ⟨us,l,seen,len⟩ := retain_path bound rev.forward
    (fun i h => all i ⟨h.1,(rev.seen i).mpr h.2⟩)
  have countLe := count_incl (A := Visits ls) (D := Visits (((a::xs)++ys)++us))
    (fun i h => seen i ((rev.seen i).mp h))
  rw [List.append_assoc (a::xs)] at l countLe
  have cost := CorrectedLine.sparse line o l
  have mul := Nat.mul_le_mul_left (2^(t+1)) countLe
  rw [LeftBill,rev.length]
  simp only [List.length_append] at cost ⊢
  omega


theorem TowerEnd.last_new_bound {b : Move n p}
    (s : Triangle S) (tw : TowerEnd r u ls Q)
    (rev : Reversed w (xs++b::ys) u ls) (on : Inside S (high r w (xs++b::ys)))
    (ge : r ≤ b.1.val) (idle : ¬ Visits xs b.1)
    (all : ∀ i, AboveCut r ls i → Visits (xs++[b]) i) :
    2^(count (AboveCut r ls)-2) ≤ (high r (run w (xs++[b])) ys).length + 1 := by
  let T := fun i : Fin n => AboveCut r ls i ∧ i < b.1
  have before {i} (h : AboveCut r ls i) (gt : b.1 < i) : Visits xs i := by
    rcases (visits_append ..).mp (all i h) with v|v
    · exact v
    have eq : b.1 = i := by simpa [Visits] using v
    exact False.elim (Fin.ne_of_lt gt eq)
  have hit : Visits (b::ys) b.1 := ⟨_,List.mem_cons_self,rfl⟩
  have mem := on_start on (i := b.1) ⟨ge,(visits_append ..).mpr (.inr hit)⟩
  have countLe : count (AboveCut r ls) ≤ count T + 2 :=
    smaller_count b.1 (fun i j hi hj a c => s.one_above ((legalPath_append ..).mp rev.forward).1
      (inside_before on) ge mem idle a c (before hi a) (before hj c))
  have each (i) : T ((ranks T).get i) := mem_ranks.mp (List.get_mem _ i)
  have lower := tw.after_hit s rev on ge hit (ranks T).get
    (order_get _ (ranks_sorted T)) (fun i => (each i).1) (fun i => (each i).2)
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show count (AboveCut r ls)-2 ≤ count T by omega)
  have le := Nat.le_trans mono lower
  rw [high,if_neg (Nat.not_lt_of_le ge),List.length_cons] at le
  rw [run_append,run,run]
  exact le

/-- If a high rank first moves after the opening, take the last
such activation and keep all high moves up to and including it. -/
theorem tower_fresh {w u : Board n 4} {a : Move n 4} {xs ys ls : List (Move n 4)}
    {F : Fin z → Fin n} {S : List (Fin 4)} {A Q : Fin 4} {d : Board z 4}
    (line : CorrectedLine t) (o : Opening S A d F w a xs)
    (rev : Reversed w ((a::xs)++ys) u ls) (hr : r ≤ n)
    (on : Inside S (high r w ((a::xs)++ys))) (tw : TowerEnd r u ls Q)
    (size : 2 ≤ count (AboveCut r ls))
    (new : ∃ i, AboveCut r ls i ∧ ¬Visits (a::xs) i) :
    LeftBill t r (excess S d A) (2^(t+1)*(t+2)+1) ls := by
  obtain ⟨pre,b,post,eq,mem,idle,all⟩ := last_new (AboveCut r ls)
    (fun i h => (rev.seen i).mp h.2) new
  subst ys
  rw [← List.append_assoc] at rev on
  have tail := tw.last_new_bound o.tri rev on mem.1 idle all
  have pay := price_power t (count (AboveCut r ls)-2)
  rw [Nat.sub_add_cancel size] at pay
  rw [List.append_assoc] at all
  have h : Reversed w (((a::xs)++(pre++[b]))++post) u ls := by
    simpa only [List.append_assoc,List.singleton_append] using rev
  apply retain_price line o h hr _ all
  rw [List.append_assoc] at tail
  omega

end Hanoi.Replay.Switch
