import HanoiPropagation

/-! A projected path can lose a peg even when the identity of the empty
peg changes during play. The original source keeps a fixed label. -/
namespace Hanoi.PegCompression

variable {k n : Nat} {A : Fin (k+2)} {a : Fin (k+1)}

def HasHole (A : Fin (k+2)) (c : Board n (k+2)) := ∃ h, h ≠ A ∧ ∀ d, c d ≠ h

structure Naming (A : Fin (k+2)) (a : Fin (k+1)) where
  hole : Fin (k+2)
  outside : A ≠ hole
  name : Fin (k+2) → Fin (k+1)
  pinned : name A=a
  injective : ∀ {u v}, u ≠ hole → v ≠ hole → name u=name v → u=v

private def Naming.replace (g : Naming A a) (U : Fin (k+2)) (ua : A ≠ U) (uh : U ≠ g.hole) :
    Naming A a where
  hole := U
  outside := ua
  name x := if x=g.hole then g.name U else g.name x
  pinned := by simp [g.outside,g.pinned]
  injective := by
    intro u v nu nv
    by_cases x : u=g.hole <;> by_cases y : v=g.hole <;> simp only [x,y,if_true,if_false]
    · simp
    · intro eq; exact False.elim (nv (g.injective uh y eq).symm)
    · intro eq; exact False.elim (nu (g.injective x uh eq))
    · exact g.injective x y

private theorem naming_step {c : Board n (k+2)} {d : Fin n} {dst : Fin (k+2)}
    (g : Naming A a) (empty : ∀ i, c i ≠ g.hole) (vacant : HasHole A (place c d dst)) :
    ∃ h : Naming A a, (∀ i, place c d dst i ≠ h.hole) ∧ ∀ i, h.name (c i)=g.name (c i) := by
  by_cases hit : dst=g.hole
  · obtain ⟨U,ua,free⟩ := vacant
    have uh : U ≠ g.hole := by simpa [place,hit,eq_comm] using (free d)
    exact ⟨g.replace U ua.symm uh,free,fun i => by simp [Naming.replace,empty i]⟩
  · exact ⟨g,fun i => by by_cases eq : i=d <;> simp [place,eq,hit,empty],fun _ => rfl⟩

private theorem replay_step {c : Board n (k+2)} {d : Fin n} {dst : Fin (k+2)}
    (legal : Legal c (d,dst)) (g h : Naming A a) (before : ∀ j, c j ≠ g.hole)
    (afterStep : ∀ j, place c d dst j ≠ h.hole) (agree : ∀ j, h.name (c j)=g.name (c j)) :
    Reach (g.name ∘ c) (h.name ∘ place c d dst) 1 := by
  have update : h.name ∘ place c d dst=place (g.name ∘ c) d (h.name dst) := by
    funext j
    by_cases eq : j=d <;> simp [Function.comp_apply,place,eq,agree]
  rw [update]
  by_cases silent : g.name (c d)=h.name dst
  · have same : place (g.name ∘ c) d (h.name dst)=g.name ∘ c := by
      funext j
      by_cases eq : j=d <;> simp [place,eq,Function.comp_apply,silent]
    rw [same]; exact (Reach.refl _).weaken (by decide)
  · refine ⟨[(d,h.name dst)],⟨⟨silent,?_⟩,True.intro⟩,rfl,Nat.le_refl _⟩
    intro j lt
    change j < d at lt
    have diff : j ≠ d := by omega
    have src := (legal.2 j lt).1
    have dstFree := (legal.2 j lt).2
    have jFree : c j ≠ h.hole := by simpa [place,diff] using afterStep j
    have hole : dst ≠ h.hole := by simpa [place] using afterStep d
    exact ⟨fun eq => src (g.injective (before j) (before d) eq),
      fun eq => dstFree (h.injective jFree hole ((agree j).trans eq))⟩

/-- The disk path can be replayed with one fewer peg and no more moves.
Only the source label is pinned. The returned naming identifies the final piles. -/
theorem compress {c : Board n (k+2)} (ms : List (Move n (k+2)))
    (legal : LegalPath c ms) (free : Throughout (HasHole A) c ms)
    (g : Naming A a) (empty : ∀ d, c d ≠ g.hole) :
    ∃ h : Naming A a, (∀ d, run c ms d ≠ h.hole) ∧
      Reach (g.name ∘ c) (h.name ∘ run c ms) ms.length := by
  induction ms generalizing c g with
  | nil => exact ⟨g,empty,Reach.refl _⟩
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    have next : HasHole A (place c d dst) := by
      cases ms with
      | nil => exact free.2
      | cons _ _ => exact free.2.1
    obtain ⟨h,afterStep,agree⟩ := naming_step g empty next
    obtain ⟨z,last,rest⟩ := ih legal.2 free.2 h afterStep
    have one := replay_step legal.1 g h empty afterStep agree
    exact ⟨z,last,by simpa only [Nat.add_comm 1,List.length_cons] using one.trans rest⟩

/-- Two final empty pegs outside the source give at least one after
compression, regardless of which peg is omitted in the final naming. -/
theorem compressed_evacuation {ms : List (Move n (k+2))} {C X : Fin (k+2)}
    (ax : A ≠ X) (ac : A ≠ C) (cx : C ≠ X) (legal : LegalPath (fun _ => A) ms)
    (free : Throughout (HasHole A) (fun _ => A) ms)
    (last : ∀ d, run (fun _ => A) ms d ≠ A ∧ run (fun _ => A) ms d ≠ C ∧ run (fun _ => A) ms d ≠ X) :
    ∃ (u v : Fin (k+1)) (l : Nat), u ≠ v ∧ EvacuationLength n u v l ∧ l ≤ ms.length := by
  let g : Naming A (omitPeg X A) := ⟨X,ax,omitPeg X,rfl,fun h₁ h₂ e => omit_inj h₁ h₂ e⟩
  obtain ⟨h,off,path⟩ := compress ms legal free g (fun _ => ax)
  obtain ⟨ys,hl,he,len⟩ := path
  have other (U : Fin (k+2)) (au : A ≠ U) (uh : U ≠ h.hole) (ends : ∀ d, run (fun _ => A) ms d ≠ U) :
      ∃ (u v : Fin (k+1)) (l : Nat), u ≠ v ∧ EvacuationLength n u v l ∧ l ≤ ms.length := by
    refine ⟨omitPeg X A,h.name U,ys.length,?_,⟨ys,hl,?_,rfl⟩,len⟩
    · exact fun eq => au (h.injective h.outside uh (h.pinned.trans eq))
    · intro d
      change run (g.name ∘ fun _ => A) ys d ≠ omitPeg X A ∧ run (g.name ∘ fun _ => A) ys d ≠ h.name U
      rw [he]
      exact ⟨fun eq => (last d).1 (h.injective (off d) h.outside (eq.trans h.pinned.symm)),
        fun eq => ends d (h.injective (off d) uh eq)⟩
  by_cases ch : C=h.hole
  · exact other X ax (ch ▸ cx.symm) (fun d => (last d).2.2)
  · exact other C ac ch (fun d => (last d).2.1)

def pile (b : Board n k) (C : Fin k) := (List.finRange n).filter (fun d => b d == C)
def rest (b : Board n k) (C : Fin k) := (List.finRange n).filter (fun d => b d != C)

/-- Remove the disks ending on C. At the specified board the retained
disks leave some peg other than A empty. -/
def roomOffPile {p : Nat} (A C : Fin p) (last u : Board n p) :=
  ∃ U, U ≠ A ∧ ∀ d, last d ≠ C → u d ≠ U

theorem pile_sizes {p : Nat} (b : Board n p) (C : Fin p) :
    (pile b C).length+(rest b C).length=n := by
  have partition (xs : List (Fin n)) :
      (xs.filter (fun d => b d == C)).length+(xs.filter (fun d => b d != C)).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons d ds ih => by_cases eq : b d=C <;> simp [eq] <;> omega
  simpa [pile,rest] using partition (List.finRange n)

private theorem complementary_counts {α : Type} (f : α → Bool) (xs : List α) :
    xs.countP f + xs.countP (fun x => !f x)=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : f x <;> simp [List.countP_cons,eq] <;> omega

/-- Charge every omitted move at its actual price. The remaining disks need
only leave a non-source hole after both the pile and these disks are removed. -/
theorem split_lower_after_deletions (i : Nat) (A X C : Fin (i+4)) (ax : A ≠ X) (ac : A ≠ C) (cx : C ≠ X)
    (ms : List (Move n (i+4))) (legal : LegalPath (fun _ => A) ms)
    (endOn : Evacuated (fun q => q ≠ A ∧ q ≠ X) (run (fun _ => A) ms))
    (keep : Fin n → Bool)
    (free : Throughout (fun u => ∃ U, U ≠ A ∧ ∀ d, keep d=true → run (fun _ => A) ms d ≠ C → u d ≠ U)
      (fun _ => A) ms) :
    let b := run (fun _ => A) ms
    2*Propagation.distance (i+1) ((pile b C).filter keep).length +
      Propagation.distance i (((rest b C).filter keep).length+1) + 2*ms.countP (fun m => !keep m.1) ≤ 2*ms.length+1 := by
  let b := run (fun _ => A) ms
  let s := (pile b C).filter keep
  let r := (rest b C).filter keep
  let f := fun (d : Fin n) => b d == C
  have small (d : Fin s.length) : b (s.get d)=C := by
    exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp (List.get_mem s d)).1).2
  have retained (d : Fin r.length) : b (r.get d) ≠ C := by
    simpa [rest] using (List.mem_filter.mp (List.mem_filter.mp (List.get_mem r d)).1).2
  have ks (d : Fin s.length) : keep (s.get d)=true := (List.mem_filter.mp (List.get_mem s d)).2
  have kr (d : Fin r.length) : keep (r.get d)=true := (List.mem_filter.mp (List.get_mem r d)).2
  obtain ⟨left,ll,le,lc⟩ := project_selected s.get
    (Essential.order_get s (((Grosu.ranks_sorted n).filter _).filter keep)) (fun d => keep d && f d)
    (fun d => by simp only [Bool.and_eq_true]; exact ⟨ks d,beq_iff_eq.mpr (small d)⟩) _ ms legal
  have tower := Propagation.tower_lower (i+1) s.length A C ac left ll
    (le.trans (funext small))
  have space : Throughout (fun u => HasHole A (u ∘ r.get)) (fun _ => A) ms :=
    free.mono (fun u ⟨U,ua,un⟩ => ⟨U,ua,fun d => un _ (kr d) (retained d)⟩)
  obtain ⟨right,rl,re,rc,rf⟩ := project_selected_throughout r.get
    (Essential.order_get r (((Grosu.ranks_sorted n).filter _).filter keep)) (fun d => keep d && !f d)
    (fun d => by simp only [Bool.and_eq_true]; exact ⟨kr d,by simpa [f] using retained d⟩) _ ms legal (HasHole A) space
  have holes (d : Fin r.length) : run (fun _ => A) right d ≠ A ∧
      run (fun _ => A) right d ≠ C ∧ run (fun _ => A) right d ≠ X := by
    change run ((fun _ => A) ∘ r.get) right d ≠ A ∧
      run ((fun _ => A) ∘ r.get) right d ≠ C ∧ run ((fun _ => A) ∘ r.get) right d ≠ X
    rw [re]; exact ⟨(endOn _).1,retained _,(endOn _).2⟩
  obtain ⟨u,v,l,uv,ev,price⟩ := compressed_evacuation ax ac cx rl rf holes
  have other := tower_bound_at_evacuation uv ev (Propagation.tower_lower i (r.length+1))
  have add (xs : List (Move n (i+4))) : xs.countP (fun m => keep m.1 && f m.1) +
      xs.countP (fun m => keep m.1 && !f m.1) = xs.countP (fun m => keep m.1) := by
    induction xs with
    | nil => rfl
    | cons m xs ih => cases hk : keep m.1 <;> cases hf : f m.1 <;> simp [List.countP_cons,hk,hf] <;> omega
  have both := add ms
  have money := complementary_counts (fun m : Move n (i+4) => keep m.1) ms
  change 2*Propagation.distance (i+1) s.length+Propagation.distance i (r.length+1)+_ ≤ _
  omega

/-- The true costs of the two parts of an FS split are paid by disjoint
sets of moves. The disks ending on C need not be an interval of ranks. -/
theorem split_lower (i : Nat) (A X C : Fin (i+4)) (ax : A ≠ X) (ac : A ≠ C) (cx : C ≠ X)
    (ms : List (Move n (i+4))) (legal : LegalPath (fun _ => A) ms)
    (endOn : Evacuated (fun q => q ≠ A ∧ q ≠ X) (run (fun _ => A) ms))
    (free : Throughout (roomOffPile A C (run (fun _ => A) ms)) (fun _ => A) ms) :
    let b := run (fun _ => A) ms
    2*Propagation.distance (i+1) (pile b C).length + Propagation.distance i ((rest b C).length+1)
      ≤ 2*ms.length+1 := by
  have keepAll (xs : List (Fin n)) : xs.filter (fun _ => true)=xs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simpa [keepAll] using split_lower_after_deletions i A X C ax ac cx ms legal endOn (fun _ => true)
    (free.mono (fun _ ⟨U,ua,occupancy⟩ => ⟨U,ua,fun d _ => occupancy d⟩))

/-- In a putative first failure, every occupied final pile has a witness
board on which disks outside that pile occupy every non-source peg. -/
theorem congestion_of_short_evacuation (i l e : Nat) (A X : Fin (i+4)) (ax : A ≠ X)
    (ms : List (Move n (i+4))) (legal : LegalPath (fun _ => A) ms)
    (endOn : Evacuated (fun q => q ≠ A ∧ q ≠ X) (run (fun _ => A) ms))
    (cell : n+1=Propagation.start (i+1) l+e) (fit : e ≤ Propagation.width (i+1) l)
    (cheap : 2*ms.length+1 < Propagation.cost (i+1) l e)
    (same : ∀ m, m<n+1 → Propagation.Plan (i+1) m (Propagation.distance (i+1) m))
    (fewer : ∀ m, m<n+1 → Propagation.Plan i m (Propagation.distance i m))
    (C : Fin (i+4)) (occ : ∃ d, run (fun _ => A) ms d=C) :
    ∃ pre post, ms=pre++post ∧ ∀ U, U ≠ A →
      ∃ d, run (fun _ => A) ms d ≠ C ∧ run (fun _ => A) pre d=U := by
  classical
  let b := run (fun _ => A) ms
  obtain ⟨d,dc⟩ := occ
  have ca : C ≠ A ∧ C ≠ X := dc ▸ endOn d
  have membership : d ∈ pile b C := List.mem_filter.mpr
    ⟨List.mem_iff_get.mpr ⟨⟨d,by simp⟩,by simp⟩,by simpa using dc⟩
  have nonempty : 0 < (pile b C).length := List.length_pos_of_mem membership
  apply Classical.byContradiction
  intro noWitness
  have free : Throughout (roomOffPile A C b) (fun _ => A) ms := by
    apply throughout_of_prefixes
    intro pre post eq
    apply Classical.byContradiction
    intro packed
    apply noWitness
    refine ⟨pre,post,eq,fun U ua => ?_⟩
    apply Classical.byContradiction
    intro absent
    exact packed ⟨U,ua,fun d off eq => absent ⟨d,off,eq⟩⟩
  have lower := split_lower i A X C ax ca.1.symm ca.2 ms legal endOn free
  have sizes := pile_sizes b C
  have plan := Propagation.Plan.split (Nat.zero_lt_succ _)
    (same (pile b C).length (by omega)) (fewer ((rest b C).length+1) (by omega))
  have eq : (pile b C).length+((rest b C).length+1)=Propagation.start (i+1) l+e := by omega
  have minimum := (Propagation.optimal_split_cost (i+1) l e fit).2 _ (eq ▸ plan)
  exact (Nat.not_lt_of_ge (Nat.le_trans minimum lower)) cheap

/-- All the congestion witnesses can be sought in the same shortest
evacuation extracted from the failed tower lower bound. -/
theorem first_failure_witness (i l e : Nat) (cell : n+1=Propagation.start (i+1) l+e)
    (fit : e ≤ Propagation.width (i+1) l)
    (same : ∀ m, m<n+1 → Propagation.Plan (i+1) m (Propagation.distance (i+1) m))
    (fewer : ∀ m, m<n+1 → Propagation.Plan i m (Propagation.distance i m))
    (failure : ¬ TowerLowerBound (n+1) (i+4) (Propagation.cost (i+1) l e)) :
    ∃ (A X : Fin (i+4)) (ms : List (Move n (i+4))), A ≠ X ∧
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ 2*ms.length+1 < Propagation.cost (i+1) l e ∧
      ∀ C, (∃ d, run (fun _ => A) ms d=C) →
        ∃ pre post, ms=pre++post ∧ ∀ U, U ≠ A →
          ∃ d, run (fun _ => A) ms d ≠ C ∧ run (fun _ => A) pre d=U := by
  obtain ⟨A,X,ms,ax,best,short⟩ := short_evacuation_of_tower_failure failure
  exact ⟨A,X,ms,ax,best,short,
    congestion_of_short_evacuation i l e A X ax ms best.legal best.evacuated cell fit short same fewer⟩

end Hanoi.PegCompression
