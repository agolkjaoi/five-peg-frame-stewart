import HanoiReplaySwitchSixSmall
import HanoiGatherTen

/-! At level six, eleven shares can always be copied through the
switch after excluding the visitors and choosing six cheap ranks. -/
namespace Hanoi.Replay.Switch
open Essential General GatherBook

variable {n r : Nat} {c : Board n 6} {P Q B : Fin 6} {f b : Fin n}
    {xs pre mid post left front : List (Move n 6)} {S D T : Fin n → Prop}

theorem work_once (one : ∀ i, S i → work (fun j => j=i) left ≤ 1) :
    work S left ≤ count S := by
  generalize h : count S = a
  induction a using Nat.strongRecOn generalizing S with
  | ind a ih =>
    by_cases any : ∃ i, S i
    case neg =>
      have zero : S = fun _ => False := by
        funext i
        exact propext ⟨fun u => any ⟨i,u⟩,False.elim⟩
      simp [zero,work]
    obtain ⟨i,hi⟩ := any
    let A := fun j => S j ∧ j ≠ i
    have eq : count A + 1 = a := (count_remove hi).trans h
    have le := ih (count A) (by omega) (S := A) (fun _ j => one _ j.1) rfl
    have part : work S left = work A left + work (fun j => j=i) left := by
      apply work_partition
      · intro j _
        by_cases same : j = i <;> simp [A,same,hi]
      exact fun _ a => a.2
    have := one i hi
    omega

theorem eleven_moves (leg : LegalPath c left) (off : Avoids P (word c left))
    (seen : ∀ i, S i → Visits left i) (size : count S = 11) :
    12 ≤ work S left := by
  obtain ⟨as,proj⟩ := focusRanks S leg
  have all (i) : Visits as i := proj.hit _ (seen _ ((members S _).mpr ⟨i,rfl⟩))
  have play : Plays (count S) (word (c ∘ (ranks S).get) as) := ⟨_,_,proj.legal,all,rfl⟩
  obtain ⟨V,v,len⟩ := play.shrink (off.sub proj.letters)
  have rate := Support.play (General.line 2 0 (fun j _ => five j)) v
  rw [size,General.seed,show IntervalBound.tri 4 = 10 by rfl] at rate
  have eq := congrArg List.length len
  rw [List.length_map,length_word,proj.len] at eq
  omega

theorem choose_including {a : Nat} (sub : ∀ i, T i → D i)
    (few : count T ≤ a) (many : a ≤ count D) :
    ∃ E : Fin n → Prop, (∀ i, T i → E i) ∧ (∀ i, E i → D i) ∧ count E = a := by
  have sz := remove_size sub
  obtain ⟨J,inc,len⟩ := choose_size (S := fun i => D i ∧ ¬T i) (d := a-count T) (by omega)
  refine ⟨fun i => J i ∨ T i,fun _ ti => .inr ti,fun i h => h.elim
    (fun ji => (inc i ji).1) (sub i),?_⟩
  rw [count_union_disjoint (B := J) (C := T) (fun _ => Iff.rfl) (fun i ji => (inc i ji).2)]
  omega

theorem select_eleven {front : List (Move n 6)} (ne : P ≠ Q)
    (leg : LegalPath c left) (off : Avoids P (word c left))
    (seen : ∀ i, S i → Visits left i) (away : ∀ i, S i → c i ≠ Q)
    (size : count S = 11) {L : Fin n → Prop}
    (inside : ∀ i, L i → S i) (moved : ∀ i, L i → Visits front i)
    (small : count L ≤ 4) (B : Fin 6) :
    ∃ J : Fin n → Prop, (∀ i, J i → S i) ∧ (∀ i, J i → ¬L i) ∧ count J = 6 ∧
      ∃ d, Reach (down P Q ∘ run c front ∘ (ranks J).get) (fun _ => down P Q B) d ∧
        d ≤ 8 + work (fun i => S i ∧ ¬J i) (left++front) := by
  let D := fun i => S i ∧ 2 ≤ work (fun j => j = i) (left++front)
  let T := fun i => S i ∧ ¬D i
  have live (i) (si : S i) : Visits (left++front) i :=
    (visits_append ..).mpr (.inl (seen i si))
  have paid (J E : Fin n → Prop) (js : ∀ i, J i → S i) (j6 : count J = 6)
      (ed : ∀ i, E i → D i) (no : ∀ i, E i → ¬J i) :
      5 + count E ≤ work (fun i => S i ∧ ¬J i) (left++front) := by
    have h := extra_work (S := fun i => S i ∧ ¬J i)
      (fun i e => And.intro (ed i e).1 (no i e)) (fun i s => live i s.1)
      (fun i e => (ed i e).2)
    have := remove_size js
    omega
  have eqL (i) (li : L i) : D i := by
    have first := work_seen (seen i (inside i li))
    have second := work_seen (moved i li)
    exact ⟨inside i li,by rw [work_append]; omega⟩
  have atLeast : 1 ≤ count D := by
    apply Nat.le_of_not_gt
    intro few
    have lb := eleven_moves leg off seen size
    have ub := work_once (S := S) (left := left) (by
      intro i si
      apply Nat.le_of_not_gt
      intro hi
      have di : D i := ⟨si,by rw [work_append]; omega⟩
      have one := count_subset (J := fun j => j=i) (S := D) (fun _ e => e.symm ▸ di)
      rw [count_one] at one
      omega)
    omega
  by_cases many : 4 ≤ count D
  · obtain ⟨E,le,ed,e4⟩ := choose_including eqL small many
    have leftOver := remove_size (S := S) (fun i e => (ed i e).1)
    obtain ⟨J,sub,j6⟩ := choose_size (S := fun i => S i ∧ ¬E i) (d := 6) (by omega)
    have js (i) (ji : J i) := (sub i ji).1
    have credit := paid J E js j6 ed (fun i ei ji => (sub i ji).2 ei)
    refine ⟨J,js,fun i ji li => (sub i ji).2 (le i li),j6,17,?_,by omega⟩
    have lim : limit (ranks J).length = 17 := by
      change limit (count J) = 17
      rw [j6]; rfl
    rw [← lim]
    exact small_gather _ _ (Nat.le_of_eq j6)
  have simple (i) (ti : T i) :
      movesOf [i] left = 1 ∧ run c front i = c i := by
    have hi : ¬2 ≤ work (fun j => j = i) (left++front) := fun h => ti.2 ⟨ti.1,h⟩
    rw [work_append,single_work,single_work] at hi
    have lo := work_seen (seen i ti.1)
    rw [single_work] at lo
    exact ⟨by omega,Grosu.stationary_of_zero _ _ _ (by omega)⟩
  have cap := row_cap (S := T) ne leg off (fun i ti => (simple i ti).1)
    (fun i ti => seen i ti.1) (fun i ti => away i ti.1) (down P Q B)
  let f := home (down P Q B) ∘ (down P Q ∘ run c front)
  have start : (ranks T).map f = (ranks T).map (home (down P Q B) ∘ (down P Q ∘ c)) := by
    apply List.map_congr_left
    intro i m
    simp only [f,Function.comp_apply,(simple i (mem_ranks.mp m)).2]
  have td : count T + count D = 11 := (remove_size (S := S) (D := D) (fun _ di => di.1)).trans size
  have pick : FindSix ((ranks T).map f) (13 + count D) := by
    rw [start]
    by_cases one : count D = 1
    · rw [one]
      apply six_from_ten _ cap
      rw [List.length_map]
      change count T = 10
      omega
    by_cases two : count D = 2
    · rw [two]
      apply six_from_nine _ cap
      rw [List.length_map]
      change count T = 9
      omega
    rw [show count D = 3 by omega]
    apply six_from_eight _ cap
    rw [List.length_map]
    change count T = 8
    omega
  obtain ⟨J,sub,j6,gather⟩ := selected (S := T) (c := down P Q ∘ run c front)
    (a := down P Q B) pick
  have js (i) (ji : J i) := (sub i ji).1
  have credit := paid J D js j6 (fun _ h => h) (fun i di ji => (sub i ji).2 di)
  exact ⟨J,js,fun i ji li => (sub i ji).2 (eqL i li),j6,_,gather,by omega⟩

theorem Located.eleven_clear (loc : Located c xs P Q f b pre mid post r B)
    (o : Oriented c left xs P Q f)
    (rg : Range 2 (count (Ordinary c xs P b)) (count (Shares c xs P r))
      (work (fun i => i.val < r) (pre++mid)))
    (eleven : count (Shares c xs P r) = 11) :
    CanClear 0 2 c xs left (pre++mid) r P Q B := by
  have le := rg.joint
  have low := loc.prefix_line 2
  have part := loc.group_work (ys := pre) (fun i hi => by
    rw [loc.cut.split,List.append_assoc,visits_append]; exact .inl hi)
  rw [work_append,part,eleven] at le
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at le low
  have top := loc.touch_upper
  have small : count (Touched c xs P r (pre++mid)) ≤ 4 := by
    apply Nat.le_of_not_gt
    intro large
    have ord := rg.level_six.1
    have := loc.touch_lower (by omega) (by omega)
    omega
  obtain ⟨J,sub,free,j6,d,gather,credit⟩ := select_eleven (front := pre++mid)
    (S := Shares c xs P r) (L := Touched c xs P r (pre++mid)) o.ne o.l o.offP
    (fun i si => o.shared (Nat.le_trans loc.bound loc.upper) i si.1 si.2)
    (fun _ si => o.offQ.start si.1.2) eleven (fun _ h => h.1)
    (fun _ h => Classical.byContradiction fun no => h.1.2 (h.2.start_of_idle no)) small B
  apply loc.final_gather (by decide) o.ne sub (fun i ji h => free i ji ⟨sub i ji,h⟩) gather
  rw [eleven,j6]
  omega

end Hanoi.Replay.Switch
