import HanoiTowerClip
import HanoiReplayFiveExact

/-! Returning to a nearly full tower.

The disks of ranks at least a begin on P. No restriction is imposed
on the initial positions below a. If the first departure of a high
disk is cheap, descend to a smaller one or lose a peg. -/
namespace Hanoi.Replay.Tail
open Essential GrosuCut Propagation

variable {n i a p U : Nat}

def Sharp (i n : Nat) : Prop :=
  ∀ V : Word (i+3), Plays n V → distance i n + (2*i+5) ≤ 4*V.length

theorem sharp_five (hn : 4 ≤ n) : Sharp 2 n := by
  rintro _ ⟨c,xs,l,v,rfl⟩
  rw [length_word,five_distance]
  exact (five_essential_exact n hn).2 c xs l v

private theorem missing {c : Board n (i+4)} {xs : List (Move n (i+4))}
    {P L : Fin (i+4)} (lt : a < n)
    (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c xs) (live : ∀ j, a ≤ j.val → Visits xs j)
    (off : Avoids L (high a c xs)) :
    distance i (n-a) + 1 ≤ 2*xs.length := by
  obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  subst n
  cases h with
  | zero => omega
  | succ h =>
    rw [Nat.add_sub_cancel_left]
    obtain ⟨ys,ly,eq,hit⟩ := projectUpper a (m := h+1) _ _ leg
    have same : upper (r := a) c = fun _ => P := funext (fun j => base _ (by simp))
    rw [same] at ly eq
    have tower : Tower (h+1) P (high a c xs) :=
      ⟨ys,ly,fun j => hit j (live _ (by simp)),by rw [← eq]; exact .refl _⟩
    obtain ⟨V,⟨zs,lz,vz,sub⟩,inc⟩ := tower.shrink off
    have len := (inc.trans (high_sub ..)).length_le
    have len' := sub.length_le
    rw [List.length_map,length_word] at len
    rw [length_word] at len'
    have pay := tower_at_visit (v := h) id (fun _ _ h => h) _ [] zs lz
      (vz _) (omitPeg L P) (Reach.refl _) (tower_lower i _)
    simp only [List.length_nil] at pay
    omega

/-- A complete low projection and a high tower missing one peg
pay both distance terms. There is no allowance for an artificial
preparation. The two clipping constants differ by four. -/
theorem active_clip {c : Board n (i+4)} {P L : Fin (i+4)}
    {xs : List (Move n (i+4))}
    (lt : a ≤ n) (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c xs) (live : ∀ j, a ≤ j.val → Visits xs j)
    (off : Avoids L (high a c xs)) (lo : Covers a xs)
    (sharp : Sharp (i+1) n) :
    distance (i+1) n + distance i (n-a) + 4 ≤ 4*xs.length := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt
  obtain ⟨_,V,play,sub,cost⟩ := clip_upper (q := i+2) (tower_clip i)
    lt P L _ base leg live off
  rw [Nat.add_sub_cancel_left] at play cost ⊢
  obtain ⟨W,ok,_,len⟩ := reinsert a _ _ leg lo sub play
  have := sharp W ok
  omega

/-- At the first bottom departure, the same allowance U is passed
from the smaller ranks to the larger without accumulating. The other
branch uses one fewer peg for the high ranks alone. -/
theorem descent_credit {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {xs : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ m.val) (last : m.val+1 = n)
    (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c (xs++[(m,X)])) (idle : ¬Visits xs m)
    (exactCost : Sharp (i+1) n)
    (prior : ∀ d : Fin n, a ≤ d.val → d < m →
      ∀ us D vs, xs = us ++ (d,D)::vs → ¬Visits us d →
        distance (i+1) (d.val+1) ≤ 2*us.length+1+2*U) :
    distance (i+1) n ≤ 2*xs.length+1+2*U ∨
      (distance i (n-a) ≤ 2*xs.length+1+2*U ∧
       (Covers a xs → distance (i+1) n + distance i (n-a) ≤ 4*xs.length)) := by
  have ⟨lx,step⟩ := (legalPath_append c xs [(m,X)]).mp leg
  have old : run c xs m=P :=
    (run_stationary c m xs (fun a h e => idle ⟨a,h,e⟩)).trans (base m lt)
  have clear (j) (h : j < m) : run c xs j ≠ P ∧ run c xs j ≠ X := by
    rw [← old]; exact step.1.2 j h
  have moved (j) (ge : a ≤ j.val) (h : j < m) : Visits xs j := by
    apply Classical.byContradiction
    intro no
    exact (clear j h).1 ((run_stationary _ j xs (fun a h e => no ⟨a,h,e⟩)).trans (base j ge))
  have live (j : Fin n) (ge : a ≤ j.val) : Visits (xs++[(m,X)]) j := by
    rw [visits_append]
    by_cases eq : j = m
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    exact .inl (moved j ge (by omega))
  obtain ⟨d,L,small,lp,ll,off,hit⟩ := visitor_cut c P X m xs (base m lt) last (by omega) idle clear
  have safe (r : Nat) (gt : d.val < r) (le : r ≤ m.val) :
      Avoids L (high r c (xs++[(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high (fun j ge => off j (by omega)))
    simp only [high,old,if_neg (show ¬m.val < r by omega)]
    exact Avoids.single lp.symm ll.symm
  by_cases da : d.val < a
  · have pay := missing (by omega : a < n) base leg live (safe a da lt)
    simp only [List.length_append,List.length_cons,List.length_nil] at pay
    refine Or.inr ⟨by omega,fun low => ?_⟩
    have lo : Covers a (xs++[(m,X)]) :=
      fun j h => (visits_append ..).mpr (.inl (low j h))
    have h := active_clip (by omega : a ≤ n) base leg live (safe a da lt) lo exactCost
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  left
  obtain ⟨_,V,play,inc,cost⟩ := clip_upper (q := i+2) (tower_clip i)
    (show d.val+1 ≤ n from d.isLt) P L _ (c := c) (fun j ge => base j (by omega))
    leg (fun j ge => live j (by omega)) (safe _ (by omega) (by omega))
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move d xs (moved d (by omega) small)
  have fixed : ¬Visits us d := fun ⟨t,h,e⟩ => fix t h e
  have saved := prior d (by omega) small us D vs rfl fixed
  have hi (k) (ge : d ≤ k) : ¬Visits us k := by
    by_cases e : k=d
    · exact e.symm ▸ fixed
    exact (barrier d k (by omega) c us ((legalPath_append ..).mp lx).1 fixed).1
      ((base k (by omega)).trans (base d (by omega)).symm)
  have empty := high_idle (d.val+1) c us (fun k ge => hi k (by omega))
  have lo : Covers (d.val+1) (((d,D)::vs)++[(m,X)]) := by
    intro j low
    rw [visits_append]
    left
    by_cases eq : j=d
    · exact ⟨_,List.mem_cons_self,eq.symm⟩
    obtain ⟨k,ge,km,on⟩ := hit j (by omega)
    have seen := on.split.resolve_left (fun early => (clear j (by omega)).1
      ((early.start_of_idle (hi k ge)).symm.trans (base k (by omega))))
    have v := ((visits_append ..).mp (moved k (by omega) km)).resolve_left (hi k ge)
    apply seen.activation ((legalPath_append ..).mp lx).2 (show j < k by omega) v
    rw [run_append]
  have split : distance (i+1) n ≤ 2*distance (i+1) (d.val+1)+distance i (n-(d.val+1)) := by
    have h := (distance_spec (i+1) (d.val+1+(n-(d.val+1)))).2 _
      (split_transfer (p := i+3) (by omega) (distance_spec (i+1) (d.val+1)).1
        (distance_spec i (n-(d.val+1))).1)
    rwa [Nat.add_sub_of_le (show d.val+1 ≤ n from d.isLt)] at h
  rw [List.append_assoc] at leg inc cost
  obtain ⟨W,h,_,pay⟩ := clip_join c _ _ leg (show d.val+1 ≤ n from d.isLt)
    (a := distance (i+1) n - 4*U) (b := distance (i+1) (d.val+1) - 2*U)
    lo (by omega) empty play inc cost (by omega)
  have := exactCost W h
  simp only [length_word,List.length_append,List.length_cons,List.length_nil] at pay ⊢
  omega

theorem descent {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {xs : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ m.val) (last : m.val+1 = n)
    (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c (xs++[(m,X)])) (idle : ¬Visits xs m)
    (exactCost : Sharp (i+1) n)
    (prior : ∀ d : Fin n, a ≤ d.val → d < m →
      ∀ us D vs, xs = us ++ (d,D)::vs → ¬Visits us d →
        distance (i+1) (d.val+1) ≤ 2*us.length+1+2*U) :
    min (distance (i+1) n) (distance i (n-a)) ≤ 2*xs.length+1+2*U := by
  rcases descent_credit pos lt last base leg idle exactCost prior with h | ⟨h,_⟩ <;> omega

private def liftMove {k : Nat} (h : k ≤ n) (x : Move k p) : Move n p :=
  (Fin.castLE h x.1,x.2)

private theorem trim {k : Nat} (h : k ≤ n) {c : Board n p} {xs : List (Move n p)}
    (leg : LegalPath c xs) (below : ∀ x ∈ xs, x.1.val < k) :
    ∃ ys, xs = ys.map (liftMove h) ∧ LegalPath (c ∘ Fin.castLE h) ys ∧
      run (c ∘ Fin.castLE h) ys = run c xs ∘ Fin.castLE h := by
  induction xs generalizing c with
  | nil => exact ⟨[],rfl,trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,A⟩ := x
    let d : Fin k := ⟨j.val,below (j,A) List.mem_cons_self⟩
    obtain ⟨ys,eq,l,last⟩ := ih leg.2 (fun y hy => below y (List.mem_cons_of_mem _ hy))
    have same : place (c ∘ Fin.castLE h) d A = (place c j A) ∘ Fin.castLE h := by
      funext u
      simp [place,Fin.ext_iff,d]
    refine ⟨(d,A)::ys,by rw [List.map_cons,←eq]; rfl,⟨⟨leg.1.1,fun u hu =>
      leg.1.2 (Fin.castLE h u) hu⟩,by rwa [same]⟩,?_⟩
    simp only [run,same,last]

private theorem idle_map {k : Nat} {h : k ≤ n} {ys : List (Move k p)} {d : Fin k} :
    ¬Visits (ys.map (liftMove h)) (Fin.castLE h d) ↔ ¬Visits ys d := by
  constructor
  · rintro idle ⟨x,hx,e⟩
    exact idle ⟨_,List.mem_map_of_mem hx,congrArg (Fin.castLE h) e⟩
  · rintro idle ⟨x,hx,e⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact idle ⟨y,hy,Fin.ext (congrArg (@Fin.val n) e)⟩

/-- Use descent at any high disk in a fixed ambient path. The ranks
above it are still blocked at the first departure. -/
theorem at_rank_credit {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {xs : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ m.val) (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c (xs++[(m,X)])) (idle : ¬Visits xs m)
    (exactCost : Sharp (i+1) (m.val+1))
    (prior : ∀ d : Fin n, a ≤ d.val → d < m →
      ∀ us D vs, xs = us ++ (d,D)::vs → ¬Visits us d →
        distance (i+1) (d.val+1) ≤ 2*us.length+1+2*U) :
    distance (i+1) (m.val+1) ≤ 2*xs.length+1+2*U ∨
      (distance i (m.val+1-a) ≤ 2*xs.length+1+2*U ∧
       (Covers a xs → distance (i+1) (m.val+1) + distance i (m.val+1-a) ≤ 4*xs.length)) := by
  have ⟨lx,step⟩ := (legalPath_append ..).mp leg
  have below (x) (hx : x ∈ xs) : x.1.val < m.val+1 := by
    by_cases le : x.1 ≤ m
    · omega
    exact False.elim ((barrier m x.1 (by omega) c xs lx idle).1
      ((base _ (by omega)).trans (base m lt).symm) ⟨_,hx,rfl⟩)
  obtain ⟨ys,rfl,ly,last⟩ := trim m.isLt lx below
  rw [List.length_map]
  let M := Fin.last m.val
  have small : LegalPath (c ∘ Fin.castLE m.isLt) (ys++[(M,X)]) := by
    refine (legalPath_append ..).mpr ⟨ly,?_⟩
    rw [last]
    exact ⟨⟨step.1.1,fun j h => step.1.2 (Fin.castLE m.isLt j) h⟩,trivial⟩
  have step' := descent_credit (U := U) (m := M) pos lt rfl (fun j ge => base (Fin.castLE m.isLt j) ge)
    small (idle_map.mp idle) exactCost
  refine (fun credit => ?_) (step' ?_)
  · rcases credit with paid | ⟨bare,more⟩
    · exact Or.inl paid
    refine Or.inr ⟨bare,fun lo => more (fun j h => ?_)⟩
    exact Classical.byContradiction (fun no => idle_map.mpr no
      (lo (Fin.castLE m.isLt j) h))
  intro d ge lt' us D vs eq fix
  have pay := prior (Fin.castLE m.isLt d) ge lt' (us.map (liftMove m.isLt))
    D (vs.map (liftMove m.isLt)) (by rw [eq,List.map_append,List.map_cons]; rfl)
    (idle_map.mpr fix)
  simpa using pay

theorem at_rank {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {xs : List (Move n (i+4))}
    (pos : 0 < a) (lt : a ≤ m.val) (base : ∀ j, a ≤ j.val → c j = P)
    (leg : LegalPath c (xs++[(m,X)])) (idle : ¬Visits xs m)
    (exactCost : Sharp (i+1) (m.val+1))
    (prior : ∀ d : Fin n, a ≤ d.val → d < m →
      ∀ us D vs, xs = us ++ (d,D)::vs → ¬Visits us d →
        distance (i+1) (d.val+1) ≤ 2*us.length+1+2*U) :
    min (distance (i+1) (m.val+1)) (distance i (m.val+1-a)) ≤ 2*xs.length+1+2*U := by
  rcases at_rank_credit pos lt base leg idle exactCost prior with h | ⟨h,_⟩ <;> omega

/-- A reserve of moves before an observation and a tower on P at
that observation jointly suffice at every rank where the price on
one fewer peg does not yet suffice. -/
theorem return_tower {c : Board n (i+4)} {P : Fin (i+4)} {pre : List (Move n (i+4))}
    (pos : 0 < a) (base : ∀ j, a ≤ j.val → c j = P)
    (waiting : ∀ j, a ≤ j.val → ¬Visits pre j)
    (sharp : ∀ j : Fin n, a ≤ j.val → Sharp (i+1) (j.val+1) ∨
      distance (i+1) (j.val+1) ≤ 2*U+1)
    (reserve : ∀ j : Fin n, a ≤ j.val →
       distance (i+1) (j.val+1) ≤ distance i (j.val+1-a) ∨
       ∃ v, ∃ f : Fin (v+1) → Fin n, (∀ b d, b < d → f b < f d) ∧
         f (Fin.last v) = j ∧ run c pre ∘ f = (fun _ => P) ∧
         distance (i+1) (j.val+1) ≤ 2*pre.length + distance (i+1) (v+1)+2*U)
    (m : Fin n) (ge : a ≤ m.val) (xs : List (Move n (i+4))) (X : Fin (i+4))
    (leg : LegalPath c ((pre++xs)++[(m,X)])) (idle : ¬Visits (pre++xs) m) :
    distance (i+1) (m.val+1) ≤ 2*(pre.length+xs.length)+1+2*U := by
  generalize he : m.val = z
  induction z using Nat.strongRecOn generalizing m xs X with
  | ind z ih =>
    rcases sharp m ge with exactCost | paid
    case inr => rw [he] at paid; omega
    rcases reserve m ge with enough | ⟨v,f,order,last,onP,pay⟩
    · have aux := at_rank (U := U) pos ge base leg idle exactCost
      rw [Nat.min_eq_left enough,List.length_append,he] at aux
      apply aux
      intro d da dm us D vs eq fixed
      have le : pre.length ≤ us.length := by
        apply Classical.byContradiction
        intro h
        have split := congrArg (fun ss => ss[us.length]?) eq
        dsimp only at split
        rw [List.getElem?_append_left (by omega : us.length < pre.length),List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self,List.getElem?_cons_zero] at split
        exact waiting d da ⟨_,List.mem_of_getElem? split,rfl⟩
      obtain ⟨ys,rfl⟩ : ∃ ys, us = pre++ys := by
        refine ⟨us.drop pre.length,?_⟩
        have e := congrArg (List.take pre.length) eq
        rw [List.take_left,List.take_append_of_le_length le] at e
        exact (congrArg (fun w => w ++ us.drop pre.length) e |>.trans (List.take_append_drop ..)).symm
      have step : LegalPath c ((pre++ys)++[(d,D)]) := by
        rw [eq] at leg
        exact ((legalPath_append _ _ (vs++[(m,X)])).mp (by simpa using leg)).1
      rw [List.length_append]
      exact ih d.val (by omega) d da ys D step fixed rfl
    · have after := ((legalPath_append _ pre (xs++[(m,X)])).mp (by simpa using leg)).2
      have hit : Visits ([]++(xs++[(m,X)])) (f (Fin.last v)) :=
        ⟨(m,X),by simp,last.symm⟩
      have cost := tower_at_visit f order _ [] (xs++[(m,X)]) after hit P
        (B := 0) (by rw [run,onP]; exact Reach.refl _) (tower_lower (i+1) _)
      simp only [List.length_nil,List.length_append,List.length_cons] at cost
      rw [he] at pay
      omega

private theorem distance_inc (i : Nat) {r s : Nat} (le : r ≤ s) :
    distance i r ≤ distance i s := by
  apply (distance_spec i r).2
  intro A B
  obtain ⟨xs,l,e,len⟩ := (distance_spec i s).1 A B
  obtain ⟨ys,ly,last,sub,_⟩ := select (Fin.castLE le) (fun _ _ h => h) _ _ l
  rw [e] at last
  have h := sub.length_le
  rw [length_word,length_word] at h
  exact ⟨ys,ly,last,by omega⟩

private theorem count_inc {A B : Fin n → Prop} (h : ∀ j, A j → B j) : count A ≤ count B := by
  have e : count B = count A + count (fun j => B j ∧ ¬ A j) :=
    count_union_disjoint (fun j => by
      by_cases a : A j <;> simp [a,h j]) (fun _ a b => b.2 a)
  omega

private theorem sorted_pile {c : Board n p} {P : Fin p} (j : Fin n) (onP : c j = P)
    (V : Nat) (few : count (fun k => c k ≠ P) ≤ V) :
    ∃ v, ∃ f : Fin (v+1) → Fin n, (∀ b d, b < d → f b < f d) ∧ f (Fin.last v) = j ∧
      c ∘ f = (fun _ => P) ∧ max 1 (j.val+1-V) ≤ v+1 := by
  let A : Fin n → Prop := fun k => k.val < j.val+1 ∧ c k = P
  have inA : A j := ⟨by omega,onP⟩
  have split : count (fun k : Fin n => k.val < j.val+1) =
      count A + count (fun k => k.val < j.val+1 ∧ c k ≠ P) := by
    apply count_union_disjoint
    · intro k; unfold A; by_cases h : c k = P <;> simp [h]
    · exact fun _ a b => b.2 a.2
  rw [count_lt j.isLt] at split
  have le := count_inc (A := fun k : Fin n => k.val < j.val+1 ∧ c k ≠ P)
    (B := fun k => c k ≠ P) (fun _ h => h.2)
  have pos : 0 < count A := List.length_pos_of_mem (mem_ranks.mpr inA)
  let v := count A - 1
  have eq : v+1 = (ranks A).length := by change v+1 = count A; unfold v; omega
  let f : Fin (v+1) → Fin n := fun i => (ranks A).get (Fin.cast eq i)
  have mem (i) : A (f i) := mem_ranks.mp (List.get_mem ..)
  have ord (i k) (h : i < k) : f i < f k :=
    order_get _ (ranks_sorted A) _ _ h
  refine ⟨v,f,ord,?_,funext (fun i => (mem i).2),by unfold v; omega⟩
  have bound := (mem (Fin.last v)).1
  obtain ⟨k,hit⟩ := (members A j).mp inA
  let b := Fin.cast eq.symm k
  have fb : f b = j := by simpa [f,b] using hit
  by_cases e : b = Fin.last v
  · rwa [e] at fb
  have less := ord b (Fin.last v) (by have : (Fin.last v).val = v := rfl; omega)
  omega

private theorem paid_prefix {c : Board n (i+3)} {P : Fin (i+3)}
    {pre : List (Move n (i+3))} (leg : LegalPath c pre)
    (A : Fin n → Prop) (onP : ∀ j, A j → c j = P)
    (departed : ∀ j, A j → Visits pre j) :
    distance i (count A) ≤ 2*pre.length := by
  by_cases empty : count A = 0
  · rw [empty]
    have e : Towers i 0 0 := by
      intro p q
      have same : (fun _ : Fin 0 => p) = (fun _ => q) := funext (fun t => Fin.elim0 t)
      rw [same]
      exact Reach.refl _
    have := (distance_spec i 0).2 0 e
    omega
  let v := count A - 1
  have eq : v+1 = (ranks A).length := by change v+1 = count A; unfold v; omega
  let f : Fin (v+1) → Fin n := fun i => (ranks A).get (Fin.cast eq i)
  have mem (j) : A (f j) := mem_ranks.mp (List.get_mem ..)
  have ord (j k) (h : j < k) : f j < f k := order_get _ (ranks_sorted A) _ _ h
  have same : c ∘ f = fun _ => P := funext (fun j => onP _ (mem j))
  have pay := tower_at_visit f ord _ [] pre leg (departed _ (mem _)) P
    (B := 0) (by rw [run,same]; exact Reach.refl _) (tower_lower i _)
  change v+1 = count A at eq
  rw [eq,List.length_nil] at pay
  omega

/-- In the observed board at most V disks are outside the tower.
There were at most J outsiders initially. The first a ranks consist of
those outsiders and the ordinary disks that departed by the observation.
Only scalar comparisons are needed in addition to the essential bound. -/
theorem observed_bound {c : Board n (i+4)} {P X : Fin (i+4)} {m : Fin n}
    {pre xs : List (Move n (i+4))} {J V : Nat} {W : Nat → Nat}
    (pos : 0 < a) (ge : a ≤ m.val)
    (initial : count (fun j => c j ≠ P) ≤ J)
    (base : ∀ j, a ≤ j.val → c j = P)
    (departed : ∀ j, j.val < a → c j = P → Visits pre j)
    (waiting : ∀ j, a ≤ j.val → ¬Visits pre j)
    (few : count (fun j => run c pre j ≠ P) ≤ V)
    (leg : LegalPath c ((pre++xs)++[(m,X)])) (idle : ¬Visits (pre++xs) m)
    (sharp : ∀ s, a < s → s ≤ n → Sharp (i+1) s ∨ distance (i+1) s ≤ 2*U+1)
    (fewer : ∀ s, a < s → s ≤ n → distance (i+1) s ≤ distance i (W s))
    (sum : ∀ s, a < s → s ≤ n → distance (i+1) s ≤
      distance (i+1) (s-W s-J) + distance (i+1) (max 1 (s-V)) + 2*U) :
    distance (i+1) (m.val+1) ≤ 2*(pre.length+xs.length)+1+2*U := by
  refine return_tower pos base waiting (fun j h => sharp _ (by omega) j.isLt) ?_ m ge xs X leg idle
  intro j ja
  let s := j.val+1
  have sa : a < s := by unfold s; omega
  by_cases large : W s ≤ s-a
  · exact .inl (Nat.le_trans (fewer s sa j.isLt) (distance_inc i large))
  right
  have atP : run c pre j = P :=
    (run_stationary _ _ _ (fun x hx e => waiting j ja ⟨x,hx,e⟩)).trans (base j ja)
  obtain ⟨v,f,ord,last,onP,size⟩ := sorted_pile j atP V few
  refine ⟨v,f,ord,last,onP,?_⟩
  let A : Fin n → Prop := fun k => k.val < a ∧ c k = P
  have split : count (fun k : Fin n => k.val < a) = count A + count (fun k => c k ≠ P) := by
    apply count_union_disjoint
    · intro k
      by_cases h : c k = P
      · simp [A,h]
      have lt : k.val < a := Nat.lt_of_not_ge (fun e => h (base k e))
      simp [A,h,lt]
    · exact fun _ h ne => ne h.2
  rw [count_lt (by omega : a ≤ n)] at split
  have lpre := ((legalPath_append ..).mp ((legalPath_append ..).mp leg).1).1
  have pay := paid_prefix (P := P) lpre A (fun _ z => z.2) (fun k z => departed k z.1 z.2)
  have h₁ := Nat.le_trans (distance_inc (i+1) (by omega : s-W s-J ≤ count A)) pay
  have h₂ : distance (i+1) (max 1 (s-V)) ≤ distance (i+1) (v+1) := distance_inc (i+1) size
  have := sum s sa j.isLt
  change distance (i+1) s ≤ _
  omega

/-- Five pegs, with only the two scalar tests as additional inputs. -/
theorem observed_five {c : Board n 5} {P X : Fin 5} {m : Fin n}
    {pre xs : List (Move n 5)} {J V : Nat} {W : Nat → Nat}
    (pos : 0 < a) (ge : a ≤ m.val) (budget : 3 ≤ U)
    (initial : count (fun j => c j ≠ P) ≤ J)
    (base : ∀ j, a ≤ j.val → c j = P)
    (departed : ∀ j, j.val < a → c j = P → Visits pre j)
    (waiting : ∀ j, a ≤ j.val → ¬Visits pre j)
    (few : count (fun j => run c pre j ≠ P) ≤ V)
    (leg : LegalPath c ((pre++xs)++[(m,X)])) (idle : ¬Visits (pre++xs) m)
    (fewer : ∀ s, a < s → s ≤ n → frameFive s ≤ frameFour (W s))
    (sum : ∀ s, a < s → s ≤ n → frameFive s ≤
      frameFive (s-W s-J) + frameFive (max 1 (s-V)) + 2*U) :
    frameFive (m.val+1) ≤ 2*(pre.length+xs.length)+1+2*U := by
  rw [←five_distance]
  refine observed_bound (i := 1) (W := W) pos ge initial base departed waiting few leg idle ?_ ?_ ?_
  · intro s _ _
    by_cases h : 4 ≤ s
    · exact .inl (sharp_five h)
    have plan : Plan 2 3 7 := .split (u := 0) (k := 3) (by decide) (.empty 1)
      (.split (u := 0) (k := 3) (by decide) (.empty 0) (.three 3))
    have upper := Nat.le_trans (distance_inc 2 (by omega : s ≤ 3))
      ((distance_spec 2 3).2 _ plan.transfer)
    right
    change distance 2 s ≤ _
    omega
  · intro s h hn
    rw [five_distance,four_distance]
    exact fewer s h hn
  · intro s h hn
    rw [five_distance,five_distance,five_distance]
    exact sum s h hn

end Hanoi.Replay.Tail
