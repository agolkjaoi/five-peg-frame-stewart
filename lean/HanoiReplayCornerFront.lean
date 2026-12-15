import HanoiReplayCornerTerminal

/-! The three largest active ranks in a free arm. Between a move of
one of the largest two and the first subsequent move of the other,
the third largest must move. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual GrosuCut

variable {p n k r : Nat} {S : List (Fin p)} {A : Fin p} {w : Board n p}
  {xs ys zs : List (Move n p)} {i b d : Fin n} {T : Fin n → Prop}

structure Leaders (T : Fin n → Prop) (i b d : Fin n) : Prop where
  left : T i
  right : T b
  next : T d
  diff : i ≠ b
  di : d < i
  db : d < b
  top : ∀ a, T a → a ≠ i → a ≠ b → a ≤ d

theorem Leaders.swap (h : Leaders T i b d) : Leaders T b i d :=
  ⟨h.right,h.left,h.next,h.diff.symm,h.db,h.di,fun a x y z => h.top a x z y⟩

theorem leaders (size : 3 ≤ count T) : ∃ i b d, Leaders T i b d := by
  change 3 ≤ (ranks T).length at size
  let I : Fin (ranks T).length := ⟨(ranks T).length-1,by omega⟩
  let B : Fin (ranks T).length := ⟨(ranks T).length-2,by omega⟩
  let D : Fin (ranks T).length := ⟨(ranks T).length-3,by omega⟩
  have ord := order_get _ (ranks_sorted T)
  have bi := ord B I (by simp [B,I,Fin.lt_def];omega)
  have db := ord D B (by simp [D,B,Fin.lt_def];omega)
  refine ⟨_,_,_,mem_ranks.mp (List.get_mem _ I),mem_ranks.mp (List.get_mem _ B),
    mem_ranks.mp (List.get_mem _ D),Fin.ne_of_gt bi,Nat.lt_trans db bi,db,?_⟩
  intro a ha neI neB
  obtain ⟨j,rfl⟩ := (members T _).mp ha
  have ji : j ≠ I := fun e => neI (congrArg _ e)
  have jb : j ≠ B := fun e => neB (congrArg _ e)
  by_cases same : j = D
  · subst j;exact Nat.le_refl _
  exact Nat.le_of_lt (ord j D (by simp [Fin.ext_iff,I,B,D] at ji jb same; simp [D,Fin.lt_def];omega))

theorem Leaders.lower (h : Leaders T i b d) :
    count T ≤ count (fun a => T a ∧ a < d)+3 := by
  have upper := smaller_count (T := fun a => T a ∧ a ≠ i) d (by
    intro x y hx hy dx dy
    have a : x = b := Classical.byContradiction (fun ne =>
      Nat.not_le_of_lt dx (h.top x hx.1 hx.2 ne))
    have c : y = b := Classical.byContradiction (fun ne =>
      Nat.not_le_of_lt dy (h.top y hy.1 hy.2 ne))
    exact a.trans c.symm)
  have low := count_incl (A := fun a => (T a ∧ a ≠ i) ∧ a < d)
    (D := fun a => T a ∧ a < d) (fun _ x => ⟨x.1.1,x.2⟩)
  have total := count_remove h.left
  dsimp only at upper
  omega

theorem active_slice (leg : LegalPath w xs) (ge : ∀ i, T i → r ≤ i.val)
    (act : ∀ i, T i → Visits xs i) : ∃ V, Plays (count T) V ∧ V.Sublist (high r w xs) := by
  obtain ⟨ms,l,_,_,hit,_,inc⟩ := select (ranks T).get (order_get _ (ranks_sorted T)) _ _ leg
  have mem (i) := mem_ranks.mp (List.get_mem (ranks T) i)
  have sub := inc r 0 (fun i _ => ge _ (mem i))
  rw [high_zero] at sub
  exact ⟨_,⟨_,_,l,fun i => hit _ (act _ (mem i)),rfl⟩,sub⟩


/-- Starting at the departure of d and running through the next
chosen move of b, every active rank except possibly i moves. -/
theorem Leaders.clip {B : Fin p} (h : Leaders T i b d) (s : Triangle S)
    (leg : LegalPath w (xs++(b,B)::ys)) (on : Inside S (high r w (xs++(b,B)::ys)))
    (ge : ∀ a, T a → r ≤ a.val) (mem : ∀ a, T a → w a ∈ S)
    (hit : Visits xs d) :
    ∃ V, Plays (count T - 1) V ∧ V.Sublist (high r w (xs++(b,B)::ys)) := by
  have l := (legalPath_append ..).mp leg
  have atB {a} (ha : T a) (lt : a < b) : run w xs a = third S (run w xs b) B :=
    third_at_move s l.2 (inside_after on) (ge _ h.right) lt
      (on_end (inside_before on) (ge a ha) (mem a ha))
  have size := count_remove h.left
  rw [← size,Nat.add_sub_cancel]
  apply active_slice leg (fun _ y => ge _ y.1)
  rintro a ⟨ha,ne⟩
  rw [visits_append]
  by_cases e : a = b
  · subst a;exact .inr ⟨_,List.mem_cons_self,rfl⟩
  have le := h.top a ha ne e
  by_cases eq : a = d
  · subst a;exact .inl hit
  exact .inl (active_after w xs l.1 (show a < d by omega) hit
    ((atB ha (Nat.lt_of_le_of_lt le h.db)).trans (atB h.next h.db).symm))

theorem Triangle.forced {B : Fin p} (s : Triangle S)
    (leg : LegalPath w (xs++(b,B)::ys)) (on : Inside S (high r w (xs++(b,B)::ys)))
    (di : d < i) (db : d < b) (ne : i ≠ b) (ge : r ≤ d.val)
    (mem : w d ∈ S) (hit : Visits xs i) :
    Visits xs d := by
  apply Classical.byContradiction
  intro idle
  have l := (legalPath_append w (xs++[(b,B)]) ys).mp (by simpa using leg)
  have path : Inside S (high r w ((xs++[(b,B)])++ys)) := by simpa using on
  have no : ¬Visits (xs++[(b,B)]) d := by
    rw [visits_append]
    exact fun v => v.elim idle (fun h => Fin.ne_of_gt db (by simpa [Visits] using h))
  exact ne (s.one_above l.1 (inside_before path) ge mem no di db
    ((visits_append ..).mpr (.inl hit)) ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩)))

theorem Leaders.last_order (h : Leaders T i b d) (x : Visits xs i) (y : Visits xs b) :
    (∃ us V vs, xs = us ++ (b,V)::vs ∧ Visits us i) ∨
    (∃ us V vs, xs = us ++ (i,V)::vs ∧ Visits us b) := by
  obtain ⟨us,V,vs,e,stop⟩ := last_occurrence x
  subst xs
  rcases (visits_append ..).mp y with earlier|later
  · exact .inr ⟨_,_,_,rfl,earlier⟩
  obtain ⟨m,mem,eq⟩ := ((visits_cons ..).mp later).resolve_left h.diff
  obtain ⟨pre,post,e⟩ := List.append_of_mem mem
  subst vs
  obtain ⟨j,B⟩ := m
  change j = b at eq
  subst j
  exact .inl ⟨us++(i,V)::pre,B,post,by simp,
    (visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩)⟩


theorem Leaders.before_departure {D : Fin p} (h : Leaders T i b d)
    (s : Triangle S) (leg : LegalPath w (xs++(d,D)::ys))
    (on : Inside S (high r w (xs++(d,D)::ys)))
    (ge : ∀ a, T a → r ≤ a.val) (same : ∀ a, T a → a ≤ d → w a = A)
    (a : A ∈ S) (idle : ¬Visits xs d) :
    2^(count T-3) ≤ (high r w xs).length + 1 := by
  let R := fun x => T x ∧ x < d
  have mem (x) : R ((ranks R).get x) := mem_ranks.mp (List.get_mem _ x)
  have start : w ∘ (ranks R).get = fun _ => A :=
    funext (fun j => same _ (mem j).1 (Nat.le_of_lt (mem j).2))
  have fix := run_stationary w d xs (fun u hu e => idle ⟨u,hu,e⟩)
  have near := corner_before_move s a (fun _ => a) start (order_get _ (ranks_sorted R))
    (fun j => ge _ (mem j).1) (fun j => (mem j).2) leg on (ge _ h.next)
    (.inl (fix.trans (same _ h.next (Nat.le_refl _))))
  obtain ⟨B,bb,ab,eq⟩ := (s.near a (fun _ : Fin (count R) => A)).1
  have cost := s.dist_other bb a ab.symm (count R)
  rw [eq] at cost
  have upper : count T ≤ count R + 3 := h.lower
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show count T-3 ≤ count R by omega)
  exact Nat.le_trans pow (cost ▸ Nat.add_le_add_right near 1)

theorem Leaders.two_moves {B : Fin p} (h : Leaders T i b d) (s : Triangle S)
    (leg : LegalPath w (xs++(b,B)::ys)) (on : Inside S (high r w (xs++(b,B)::ys)))
    (ge : ∀ a, T a → r ≤ a.val) (mem : ∀ a, T a → w a ∈ S)
    (hit : Visits xs i) :
    ∃ V, Plays (count T-1) V ∧ V.Sublist (high r w (xs++(b,B)::ys)) ∧
      V.length + 2^(count T-3) ≤ (high r w (xs++(b,B)::ys)).length := by
  obtain ⟨pre,C,post,e,_⟩ := last_occurrence hit
  subst xs
  rw [List.append_assoc] at leg on ⊢
  let y := run w pre
  let v := place y i C
  have l : LegalPath y ((i,C)::(post++(b,B)::ys)) := ((legalPath_append ..).mp leg).2
  have tail : Inside S (high r y ((i,C)::(post++(b,B)::ys))) := inside_after on
  let A := third S (y i) C
  obtain ⟨x,c⟩ := on_edge tail (ge _ h.left)
  have a : A ∈ S := (s.other x c l.1.1).1
  have entry (j) (t : T j) : y j ∈ S := on_end (inside_before on) (ge j t) (mem _ t)
  have same (j) (t : T j) (le : j ≤ d) : v j = A := by
    have lt := Nat.lt_of_le_of_lt le h.di
    have step := third_at_move s l tail (ge _ h.left) lt (entry _ t)
    simpa only [v,place,if_neg (Fin.ne_of_lt lt)] using step
  have forced := s.forced (xs := (i,C)::post) l tail h.di h.db h.diff
    (ge _ h.next) (entry _ h.next) ⟨_,List.mem_cons_self,rfl⟩
  have moved := ((visits_cons ..).mp forced).resolve_left (Fin.ne_of_gt h.di)
  obtain ⟨us,D,vs,eq,idle⟩ := first_disk_move d post moved
  have path : LegalPath v (post++(b,B)::ys) := l.2
  have stay : Inside S (high r v (post++(b,B)::ys)) := by
    intro P no
    have off := tail P no
    rw [high,if_neg (Nat.not_lt_of_le (ge _ h.left))] at off
    exact off.step.2
  subst post
  rw [List.append_assoc,List.cons_append] at path stay
  have price := h.before_departure s path stay ge same a
    (fun ⟨m,hm,e⟩ => idle m hm e)
  have live (j) (t : T j) : v j ∈ S := by
    by_cases e : j = i
    · subst j;simpa [v,place] using c
    simpa [v,place,e] using entry j t
  have res (j) (t : T j) : run v us j ∈ S := on_end (inside_before stay) (ge j t) (live j t)
  obtain ⟨V,play,sub⟩ := h.clip (xs := (d,D)::vs) s ((legalPath_append ..).mp path).2
    (inside_after stay) ge res ⟨_,List.mem_cons_self,rfl⟩
  refine ⟨V,play,?_,?_⟩
  · rw [high_append,List.cons_append,high,if_neg (Nat.not_lt_of_le (ge _ h.left)),
      List.append_assoc,List.cons_append,high_append]
    exact (sub.trans (List.sublist_append_right ..)).cons _ |>.trans (List.sublist_append_right ..)
  rw [high_append,List.cons_append,high,if_neg (Nat.not_lt_of_le (ge _ h.left)),
    List.append_assoc,List.cons_append,high_append,List.length_append,List.length_cons,List.length_append]
  have length := sub.length_le
  simp only [v,y,List.cons_append] at price length ⊢
  omega


theorem Leaders.both (h : Leaders T i b d) (s : Triangle S)
    (leg : LegalPath w xs) (on : Inside S (high r w xs)) (ge : ∀ a, T a → r ≤ a.val)
    (mem : ∀ a, T a → w a ∈ S) (x : Visits xs i) (y : Visits xs b) :
    ∃ V, Plays (count T-1) V ∧ V.Sublist (high r w xs) ∧
      V.length + 2^(count T-3) ≤ (high r w xs).length := by
  rcases h.last_order x y with ⟨us,B,vs,rfl,hit⟩|⟨us,B,vs,rfl,hit⟩
  · exact h.two_moves s leg on ge mem hit
  exact h.swap.two_moves s leg on ge mem hit

/-- A high disk missed by the opening must be larger than every
packet disk. This includes ranks between two private disks. -/
theorem Opening.before_new {z : Nat} {F : Fin z → Fin n} {a : Move n p} {c : Board z p}
    (o : Opening S A c F w a xs) (all : ∀ j, Visits xs (F j))
    (mem : w i ∈ S) (idle : ¬Visits (a::xs) i) (j) : F j < i := by
  have no (b) : F b ≠ i := fun e => idle ((visits_cons ..).mpr (.inr (e ▸ all b)))
  by_cases lt : i < F j
  · obtain ⟨k,e⟩ := o.ranks.clean j _ lt mem
    exact False.elim (no k e)
  have := no j;omega

theorem Leaders.outside {z : Nat} {F : Fin z → Fin n} {a : Move n p} {c : Board z p}
    (h : Leaders T i b d) (o : Opening S A c F w a xs)
    (all : ∀ j, Visits xs (F j)) (mem : ∀ j, T j → w j ∈ S) (guard : T a.1)
    (new : ∃ j, T j ∧ ¬ Visits (a::xs) j) : ¬ Visits xs i := by
  obtain ⟨g,tg,miss⟩ := new
  rintro ⟨m,hm,e⟩
  obtain ⟨j,u⟩ := o.packet m hm
  have eq := u.trans e
  have lt := o.before_new all (mem _ tg) miss j
  have big := o.larger j
  have ga : a.1 ≠ g := fun v => miss ⟨_,List.mem_cons_self,v⟩
  have force (x) (tx : T x) (gt : i < x) : x = b := Classical.byContradiction
    (fun no => Nat.not_le_of_lt (Nat.lt_trans h.di gt) (h.top x tx (Fin.ne_of_gt gt) no))
  exact ga ((force _ guard (by rwa [← eq])).trans (force _ tg (by rwa [← eq])).symm)

end Hanoi.Replay.Switch
