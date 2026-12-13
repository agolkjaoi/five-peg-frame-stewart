import HanoiReplay

/-! A cut for simultaneous essential replays. The central move, if any, is
included in both outward paths. This makes every low disk active on both
sides and costs at most one extra letter. -/
namespace Hanoi.Replay
open Essential GrosuCut

variable {n p r : Nat} {w : Word p}

/-- The two arms are oriented away from the cut. The left arm is read
backwards in the original word. Only the upper boards must agree. -/
structure Fork (n : Nat) (w : Word p) where
  low : Nat
  bound : low ≤ n
  u : Board n p
  v : Board n p
  xs : List (Move n p)
  ys : List (Move n p)
  P : Fin p
  Q : Fin p
  diff : P ≠ Q
  left : LegalPath u xs
  right : LegalPath v ys
  loL : Covers low xs
  loR : Covers low ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  common : ∀ i : Fin n, low ≤ i.val → u i = v i
  offL : Avoids P (high low u xs)
  offR : Avoids Q (high low v ys)
  pre : (word u xs).reverse <+: w
  suf : word v ys <:+ w
  len : xs.length + ys.length ≤ w.length + 1

def Fork.flip (f : Fork n w) : Fork n w.reverse :=
  ⟨f.low, f.bound, f.v, f.u, f.ys, f.xs, f.Q, f.P, f.diff.symm,
   f.right, f.left, f.loR, f.loL, fun i => (f.seen i).symm,
   fun i h => (f.common i h).symm, f.offR, f.offL, f.suf.reverse,
   by simpa using f.pre.reverse, by rw [List.length_reverse,Nat.add_comm]; exact f.len⟩

private structure Join (w : Word p) (r : Nat) (c : Board n p)
    (xs ys : List (Move n p)) : Prop where
  left : LegalPath c xs
  right : LegalPath c ys
  loL : Covers r xs
  loR : Covers r ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  eq : (word c xs).reverse ++ word c ys = w

variable {c : Board n p} {xs ys : List (Move n p)}

private theorem Join.swap (h : Join w r c xs ys) : Join w.reverse r c ys xs :=
  ⟨h.right,h.left,h.loR,h.loL,fun i => (h.seen i).symm, by simp [← h.eq]⟩

private theorem Join.finish (h : Join w r c xs ys) (hr : r ≤ n)
    {P Q : Fin p} (ne : P ≠ Q) (a : Avoids P (high r c xs)) (b : Avoids Q (high r c ys)) :
    Nonempty (Fork n w) := by
  refine ⟨⟨r,hr,c,c,xs,ys,P,Q,ne,h.left,h.right,h.loL,h.loR,h.seen,
    fun _ _ => rfl,a,b,?_,?_,?_⟩⟩
  · rw [← h.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq]

private def Possible (n : Nat) (w : Word p) (r : Nat) : Prop :=
  ∃ c : Board n p, ∃ xs ys, Join w r c xs ys

private theorem maximal {r : Nat} (hr : r ≤ n) (a : Possible n w r) :
    ∃ t, t ≤ n ∧ Possible n w t ∧ (t < n → ¬Possible n w (t+1)) := by
  by_cases improve : r < n ∧ Possible n w (r+1)
  · exact maximal (r := r+1) (by omega) improve.2
  · exact ⟨r,hr,a,fun lt b => improve ⟨lt,b⟩⟩
termination_by n-r

private theorem grow {b : Fin n} (hb : b.val = r) (h : Covers r xs)
    (v : Visits xs b) : Covers (r+1) xs := by
  intro i hi
  by_cases e : i = b
  · exact e.symm ▸ v
  · exact h i (by omega)

private theorem not_both (h : Join w r c xs ys) (no : ¬Possible n w (r+1))
    (b : Fin n) (hb : b.val = r) (a : Visits xs b) (d : Visits ys b) : False :=
  no ⟨c,xs,ys,{ h with loL := grow hb h.loL a, loR := grow hb h.loR d }⟩

private theorem Join.slide {a : Move n p} (h : Join w r c xs (a::ys))
    (tail : Covers r ys) : Join w r (place c a.1 a.2) ((a.1,c a.1)::xs) ys := by
  obtain ⟨step,restore⟩ := undo c a h.right.1
  refine ⟨⟨step,by rw [restore]; exact h.left⟩,h.right.2,
    fun i hi => (visits_cons ..).mpr (.inr (h.loL i hi)),tail,?_,?_⟩
  · intro i
    have v := h.seen i
    rw [visits_cons] at v ⊢
    exact v.elim (fun l => .inl (.inr l)) (fun t => t.elim (fun e => .inl (.inl e)) Or.inr)
  · simp only [← h.eq,word,restore,List.reverse_cons,List.append_assoc,List.singleton_append]
    simp [place,edge_symm (c a.1) a.2]

private theorem center {a : Move n p} (h : Join w r c xs (a::ys))
    (no : ¬Possible n w (r+1)) (tail : Covers r ys)
    (ha : a.1.val = r) (fix : ¬Visits xs a.1) : Nonempty (Fork n w) := by
  have s := h.slide tail
  have v : Visits ((a.1,c a.1)::xs) a.1 := (visits_cons ..).mpr (.inl rfl)
  have v' : Visits (a::ys) a.1 := (visits_cons ..).mpr (.inl rfl)
  have fixed : ¬Visits ys a.1 := not_both s no a.1 ha v
  refine ⟨⟨r+1,by omega,_,_,_,_,_,_,h.right.1.1,s.left,h.right,
    grow ha s.loL v,grow ha h.loR v',?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (h.seen i).imp (fun l => (visits_cons ..).mpr (.inr l)) id
  · intro i hi
    simp [place,show i ≠ a.1 by omega]
  · have restore := (undo c a h.right.1).2
    simp only [high,if_pos (show a.1.val < r+1 by omega),restore]
    exact locked _ (by omega) _ _ h.left fix
  · have off := locked a.1 (show a.1.val ≤ r+1 by omega) _ _ h.right.2 fixed
    rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
    simpa only [high,if_pos (show a.1.val < r+1 by omega)] using off
  · rw [← s.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem lastLow {a : Move n p} (h : Join w r c xs (a::ys))
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) (miss : ¬Covers r ys) :
    Nonempty (Fork n w) := by
  have crit : a.1.val < r ∧ ¬Visits ys a.1 := by
    apply Classical.byContradiction
    intro fail
    apply miss
    intro i hi
    rcases (visits_cons ..).mp (h.loR i hi) with e | v
    · subst i; exact Classical.byContradiction (fun nv => fail ⟨hi,nv⟩)
    · exact v
  have vb : Visits ys b := by
    rcases (visits_cons ..).mp ((h.seen b).resolve_left fix) with e | v
    · omega
    · exact v
  have ne : c b ≠ a.2 := by
    have bar := barrier a.1 b (by omega) _ _ h.right.2 crit.2
    intro eq
    exact bar.1 (by simp [place,show b ≠ a.1 by omega,eq]) vb
  apply h.finish (by omega) ne (locked b (by omega) _ _ h.left fix)
  have off := locked a.1 (show a.1.val ≤ r by omega) _ _ h.right.2 crit.2
  rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
  simpa only [high,if_pos crit.1] using off

private theorem seek (h : Join w r c xs ys) (no : ¬Possible n w (r+1))
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) : Nonempty (Fork n w) := by
  induction ys generalizing c xs with
  | nil => simpa [Visits] using (h.seen b).resolve_left fix
  | cons a ys ih =>
    by_cases tail : Covers r ys
    · by_cases eq : a.1 = b
      · subst b; exact center h no tail hb fix
      · apply ih (h.slide tail)
        rw [visits_cons]
        exact fun v => fix (v.resolve_left eq)
    · exact lastLow h b hb fix tail

theorem high_empty (h : n ≤ r) (c : Board n p) (xs : List (Move n p)) :
    high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [high,if_pos (show a.1.val < r by omega),ih]

theorem fork (hp : 2 ≤ p) (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) : Nonempty (Fork n (word c ms)) := by
  have start : Possible n (word c ms) 0 :=
    ⟨c,[],ms,trivial,leg,fun _ hi => by omega,fun _ hi => by omega,fun i => .inr (all i),rfl⟩
  obtain ⟨r,hr,⟨d,xs,ys,h⟩,maxr⟩ := maximal (Nat.zero_le n) start
  by_cases lt : r < n
  · have no := maxr lt
    let b : Fin n := ⟨r,lt⟩
    by_cases v : Visits xs b
    · have no' : ¬Possible n (word c ms).reverse (r+1) := by
        rintro ⟨e,as,bs,h'⟩
        exact no ⟨e,bs,as,by simpa using h'.swap⟩
      obtain ⟨f⟩ := seek h.swap no' b rfl (not_both h no b rfl v)
      simpa using (show Nonempty (Fork n (word c ms).reverse.reverse) from ⟨f.flip⟩)
    · exact seek h no b rfl v
  · have ne : (⟨0,by omega⟩ : Fin p) ≠ ⟨1,by omega⟩ := by simp
    apply h.finish hr ne <;> simp [high_empty (show n ≤ r by omega),Avoids]

end Hanoi.Replay
