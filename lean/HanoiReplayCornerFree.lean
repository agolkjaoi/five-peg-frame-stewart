import HanoiReplayCornerExtend

/-! Free charge on the left arm. If only one of the two largest
active high ranks moves after the opening, the guard is the other.
Cut at the first departure of the third largest, or pay by a freely
chosen prefix when it has already moved. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n t k q r : Nat} {S : List (Fin p)} {A : Fin p} {c : Board (q+k) p}
  {F : Fin (q+k) → Fin n} {w : Board n p} {a : Move n p} {xs ys zs : List (Move n p)}
  {T : Fin n → Prop} {b d : Fin n} {B : Fin p}

def FreePrice (t K : Nat) (S : List (Fin p)) {k : Nat} (v : Board k p) (A : Fin p)
    (Z : Word p) :=
  Rebuild S (saved S v A) Z (2^(t+1)) (2*2^(t+1)*K + excess S v A)
    (cornerDist S v A + 1 + Z.length + 2^(t+1)*(t+4))

theorem FreePrice.clip {s K : Nat} {v : Board k p} {Z V : Word p}
    (size : K = s+3)
    (play : Plays (K-1) V) (sub : V.Sublist Z)
    (enough : V.length + 2^(K-3) + excess S v A ≤ cornerDist S v A + 1 + Z.length) :
    FreePrice t K S v A Z := by
  subst K
  simp only [Nat.add_sub_cancel] at enough
  exact Rebuild.free_tail (n := s) play sub enough

theorem FreePrice.endpoint {k K : Nat} {v : Board (k+1) p} {Z : Word p}
    (s : Triangle S) (a : A ∈ S) (resident : Resident S v)
    (pos : 0 < k) (room : 2^k ≤ saved S v A) (size : K ≤ k+3)
    (inside : Inside S Z) (clean : ∀ e ∈ Z, e.1 < e.2)
    (transfer : nearCost S v A + 1 ≤ Z.length) :
    FreePrice t K S v A Z := by
  apply Rebuild.edge s a pos room inside clean (fun _ => by omega)
  have price := s.excess_cost a resident
  rw [Nat.pow_succ] at price
  have mul := Nat.mul_le_mul_left (2*2^(t+1)) size
  have bound := free_product t k
  omega

theorem Opening.touch_other (o : Opening S A c F w a xs)
    (diff : a.1 ≠ b) (mem : w b ∈ S)
    (still : ¬Visits ((a::xs)++ys) b) (no : ¬Visits ys a.1)
    (leg : LegalPath (run w (a::xs)) (ys++(b,B)::zs))
    (on : Inside S (high r (run w (a::xs)) (ys++(b,B)::zs))) (ge : r ≤ b.val) :
    run (run w (a::xs)) ys b = A ∨ B = A := by
  by_cases lt : b < a.1
  · left
    rw [← run_append,run_stationary _ b _ (fun m hm e => still ⟨m,hm,e⟩)]
    exact o.start_A lt mem
  have ab : a.1 < b := by omega
  have step := ((legalPath_append ..).mp leg).2.1
  have pair := step.2 _ ab
  rw [run_stationary _ a.1 _ (fun m hm e => no ⟨m,hm,e⟩),o.after_guard] at pair
  obtain ⟨x,y⟩ := on_edge (inside_after on) ge
  have ne : run (run w (a::xs)) ys b ≠ B := step.1
  apply Classical.byContradiction
  intro bad
  have xa : run (run w (a::xs)) ys b ≠ A := fun e => bad (.inl e)
  have ya : B ≠ A := fun e => bad (.inr e)
  have l := o.tri.unique x y ne o.origin xa ya
  have h := o.tri.unique x y ne o.toPeg pair.1.symm pair.2.symm
  exact o.away.2 (l.symm.trans h)


theorem Leaders.early {k : Nat} {c : Board (q+(k+1)) p} {F : Fin (q+(k+1)) → Fin n}
    (h : Leaders T a.1 b d) (o : Opening S A c F w a xs)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (ge : ∀ i, T i → r ≤ i.val) (mem : ∀ i, T i → w i ∈ S) (size : 5 ≤ count T)
    (leg : LegalPath (run w (a::xs)) (ys++(b,B)::zs))
    (on : Inside S (high r (run w (a::xs)) (ys++(b,B)::zs)))
    (still : ¬Visits ((a::xs)++ys) b) (no : ¬Visits ys a.1) (hit : Visits xs d) :
    FreePrice t (count T) S (upper (r := q) c) A (high r (run w (a::xs)) (ys++(b,B)::zs)) := by
  let R := fun i => T i ∧ i ≤ d
  have used (i) (hi : R i) : Visits xs i := by
    by_cases eq : i = d
    · subst i;exact hit
    have lt : i < d := by have := hi.2;omega
    apply Classical.byContradiction
    intro idle
    exact (barrier i d lt _ _ o.legal.2 idle).1
      (by
        have ne := Fin.ne_of_lt (Nat.lt_trans lt h.di)
        simp only [place,if_neg ne,if_neg (Fin.ne_of_lt h.di),
          o.start_A (Nat.lt_trans lt h.di) (mem _ hi.1),o.start_A h.di (mem _ h.next)]) hit
  have small := o.visited_count (T := R) cut (fun _ u => ge _ u.1) used
  have bound : count T ≤ k+3 := by
    have top := h.lower
    have e : count (fun i => T i ∧ i < d) + 1 = count R := by
      have eq := count_remove (i := d) (A := R) ⟨h.next,Nat.le_refl _⟩
      rw [← eq]
      exact congrArg (·+1) (count_congr (fun i => by
        unfold R
        by_cases hi : T i <;> simp [hi] <;> omega))
    omega
  let G : Fin (k+1) → Fin n := fun i => F (Fin.natAdd q i)
  have resident : Resident S (upper (r := q) c) := fun i => o.resident _
  have first : run w (a::xs) ∘ G = upper (r := q) c := by rw [← o.finish]; rfl
  have touch := o.touch_other h.diff (mem _ h.right) still no leg on (ge _ h.right)
  have big := o.before_new all (mem _ h.right)
    (fun v => still ((visits_append ..).mpr (.inl v)))
  have price := corner_before_move o.tri o.origin resident first
    (fun i j lt => o.ranks.order _ _ (by simpa [Fin.lt_def] using lt))
    (fun i => (cut _).mp (Nat.le_add_right ..)) (fun i => big _) leg on (ge _ h.right) touch
  apply FreePrice.endpoint o.tri o.origin resident (by omega) (o.half all) bound on
    (fun e he => proper _ _ leg e ((high_sub ..).subset he))
  rw [high_append,List.length_append,high,if_neg (Nat.not_lt_of_le (ge _ h.right)),List.length_cons]
  omega


theorem Leaders.late (h : Leaders T a.1 b d) (o : Opening S A c F w a xs)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (ge : ∀ i, T i → r ≤ i.val) (mem : ∀ i, T i → w i ∈ S) (size : 5 ≤ count T)
    (leg : LegalPath w (((a::xs)++ys)++(b,B)::zs))
    (on : Inside S (high r w (((a::xs)++ys)++(b,B)::zs))) (miss : ¬Visits xs d) :
    FreePrice t (count T) S (upper (r := q) c) A (high r (run w (a::xs)) (ys++(b,B)::zs)) := by
  have hit := o.tri.forced leg on h.di h.db h.diff (ge _ h.next) (mem _ h.next)
    ((visits_append ..).mpr (.inl ⟨a,List.mem_cons_self,rfl⟩))
  have after := ((visits_append ..).mp hit).resolve_left
    (fun v => miss (((visits_cons ..).mp v).resolve_left (Fin.ne_of_gt h.di)))
  obtain ⟨us,D,vs,eq,idle⟩ := first_disk_move d ys after
  subst ys
  rw [List.append_assoc (a::xs),List.append_assoc us,List.cons_append] at leg on
  let R := fun i => T i ∧ i < d
  let v := run w (a::xs)
  have l : LegalPath v (us++(d,D)::(vs++(b,B)::zs)) := ((legalPath_append ..).mp leg).2
  have inside : Inside S (high r v (us++(d,D)::(vs++(b,B)::zs))) := inside_after on
  have no : ¬ Visits ((a::xs)++us) d := by
    rw [visits_append,visits_cons]
    exact fun x => x.elim (fun y => miss (y.resolve_left (Fin.ne_of_gt h.di)))
      (fun ⟨m,hm,e⟩ => idle m hm e)
  have before := o.depart_cost (T := R) cut all l inside (ge _ h.next) h.di (mem _ h.next)
    no (fun i x => ge _ x.1) (fun i x => x.2) (fun i x => mem _ x.1)
  have live (i) (x : T i) : run v us i ∈ S := on_end (inside_before inside) (ge i x)
    (on_end (inside_before on) (ge i x) (mem i x))
  obtain ⟨V,play,sub⟩ := h.clip (xs := (d,D)::vs) o.tri ((legalPath_append ..).mp l).2
    (inside_after inside) ge live ⟨_,List.mem_cons_self,rfl⟩
  rw [List.append_assoc us,List.cons_append,high_append]
  apply FreePrice.clip (s := count T-3) (by omega) play
    (sub.trans (List.sublist_append_right ..))
  have total : count T ≤ count R + 3 := h.lower
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show count T-3 ≤ count R by omega)
  have resident : Resident S (upper (r := q) c) := fun i => o.resident _
  have cost := o.tri.excess_cost o.origin resident
  have len := sub.length_le
  simp only [v,List.length_append,List.cons_append] at len before ⊢
  omega


theorem Leaders.single (h : Leaders T a.1 b d) (o : Opening S A c F w a xs)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (ge : ∀ i, T i → r ≤ i.val) (mem : ∀ i, T i → w i ∈ S) (size : 5 ≤ count T)
    (leg : LegalPath w ((a::xs)++ys)) (on : Inside S (high r w ((a::xs)++ys)))
    (off : ¬ Visits ys a.1) (outside : ¬ Visits xs b) (hit : Visits ys b) :
    FreePrice t (count T) S (upper (r := q) c) A (high r (run w (a::xs)) ys) := by
  obtain ⟨pre,B,post,e,idle⟩ := first_disk_move b ys hit
  subst ys
  have no : ¬Visits ((a::xs)++pre) b := by
    rw [visits_append,visits_cons]
    exact fun v => v.elim (fun h' => outside (h'.resolve_left h.diff))
      (fun ⟨m,hm,u⟩ => idle m hm u)
  by_cases early : Visits xs d
  · have never : ¬ Visits pre a.1 := fun v => off ((visits_append ..).mpr (.inl v))
    cases k with
    | zero =>
      obtain ⟨m,hm,e⟩ := early
      obtain ⟨j,f⟩ := o.packet m hm
      have impossible := (cut j).mpr (by rw [f,e]; exact ge _ h.next)
      omega
    | succ k =>
      exact h.early o cut all ge mem size ((legalPath_append ..).mp leg).2 (inside_after on) no never early
  rw [← List.append_assoc] at leg on
  exact h.late o cut all ge mem size leg on early

theorem free_new (o : Opening S A c F w a xs) (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val)
    (all : ∀ i, Visits xs (F i)) (size : 5 ≤ count T)
    (leg : LegalPath w ((a::xs)++ys)) (on : Inside S (high r w ((a::xs)++ys)))
    (ge : ∀ i, T i → r ≤ i.val) (act : ∀ i, T i → Visits ((a::xs)++ys) i)
    (guard : T a.1) (new : ∃ i, T i ∧ ¬Visits (a::xs) i) :
    FreePrice t (count T) S (upper (r := q) c) A (high r (run w (a::xs)) ys) := by
  have mem (i) (x : T i) : w i ∈ S := on_start on ⟨ge _ x,act _ x⟩
  obtain ⟨i,b,d,h⟩ := leaders (T := T) (by omega)
  have il := h.outside o all mem guard new
  have bl := h.swap.outside o all mem guard new
  have live (j) (x : T j) (miss : ¬ Visits xs j) : a.1 = j ∨ Visits ys j := by
    have seen := act _ x
    rw [visits_append,visits_cons] at seen
    exact seen.imp (fun v => v.resolve_right miss) id
  by_cases l : Visits ys i
  · by_cases v : Visits ys b
    · have here (j) (x : T j) : run w (a::xs) j ∈ S :=
        on_end (inside_before on) (ge _ x) (mem j x)
      obtain ⟨V,play,sub,price⟩ := h.both o.tri ((legalPath_append ..).mp leg).2
        (inside_after on) ge here l v
      have resident : Resident S (upper (r := q) c) := fun j => o.resident _
      have eq := o.tri.excess_eq o.origin resident
      exact FreePrice.clip (s := count T-3) (by omega) play sub (by omega)
    have eq := (live b h.right bl).resolve_right v
    subst b
    exact h.swap.single o cut all ge mem size leg on v il l
  have eq := (live i h.left il).resolve_right l
  subst i
  exact h.single o cut all ge mem size leg on l bl ((live _ h.right bl).resolve_left h.diff)


theorem free_arm {m : Nat} {S : List (Fin 4)} {A : Fin 4} {c : Board (q+k) 4}
    {F : Fin (q+k) → Fin (r+m)} {w u : Board (r+m) 4}
    {a : Move (r+m) 4} {xs ys ls : List (Move (r+m) 4)}
    (o : Opening S A c F w a xs) (pos : 0 < k)
    (cut : ∀ i, q ≤ i.val ↔ r ≤ (F i).val) (all : ∀ i, Visits xs (F i))
    (rev : Reversed w ((a::xs)++ys) u ls) (cover : Covers r ls)
    (on : Inside S (high r w ((a::xs)++ys)))
    (size : t+5 ≤ count (AboveCut r ls)) :
    LeftBill t r (excess S c A) (2^(t+1)*(t+4)) ls := by
  by_cases new : ∃ i, AboveCut r ls i ∧ ¬ Visits (a::xs) i
  · apply rebuild_arm o pos cut all rev cover
    rw [high_append,List.length_append,(o.cut_length pos cut).2]
    let i : Fin (q+k) := ⟨q,by omega⟩
    have large := Nat.le_trans ((cut i).mp (Nat.le_refl _)) (Nat.le_of_lt (o.larger i))
    have guard : AboveCut r ls a.1 :=
      ⟨large,(rev.seen _).mpr ((visits_append ..).mpr (.inl ⟨_,List.mem_cons_self,rfl⟩))⟩
    exact free_new (t := t) o cut all (by omega) rev.forward on (fun _ h => h.1)
      (fun i h => (rev.seen i).mp h.2) guard new
  have cap := o.count_before (ls := ls) cut (fun i h => Classical.byContradiction
    (fun no => new ⟨i,h,no⟩))
  match k with
  | 0 => omega
  | 1 => omega
  | k+2 => exact free_large_packet o (by omega) cut all rev cover cap

end Hanoi.Replay.Switch
