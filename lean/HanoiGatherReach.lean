import HanoiGatherCheck

/-! Soundness of the six-disk corner table. A row lists pegs in
increasing order of disk size. The conclusion is a legal path. -/
namespace Hanoi.Replay.GatherBook
variable {n : Nat} {xs : Row} {c : Board n 4}

theorem extend_row {L : List Row} (h : xs ∈ L) (a : Fin 4) :
    a::xs ∈ L.flatMap (fun ys => [0::ys,1::ys,2::ys,3::ys]) := by
  refine List.mem_flatMap.mpr ⟨xs,h,?_⟩
  have e : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  simpa using e

theorem contains (xs : Row) : xs ∈ rows xs.length := by
  induction xs with
  | nil => simp [rows]
  | cons a xs ih => exact extend_row ih a

theorem verified (xs : Row) (small : xs.length ≤ 6) : valid xs = true := by
  have ok := tests
  simp only [Bool.and_eq_true] at ok
  have pass : test xs.length = true := by
    have h : xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 ∨ xs.length = 3 ∨
        xs.length = 4 ∨ xs.length = 5 ∨ xs.length = 6 := by omega
    obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := ok
    rcases h with h|h|h|h|h|h|h <;> rw [h]
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
  exact List.all_eq_true.mp pass _ (contains xs)

theorem bound (xs : Row) (small : xs.length ≤ 6) : price xs ≤ limit xs.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (verified xs small)).1

theorem place_row (i : Fin n) (a : Fin 4) :
    List.ofFn (place c i a) = (List.ofFn c).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j u v
  rw [List.getElem_set v,List.getElem_ofFn,List.getElem_ofFn]
  simp [place,Fin.ext_iff,eq_comm]

theorem descend (small : n ≤ 6) :
    c = (fun _ => 0) ∨ ∃ (i : Fin n) (y : Fin 4), Legal c (i,y) ∧
      price (List.ofFn (place c i y)) < price (List.ofFn c) := by
  let xs := List.ofFn c
  let d := entry xs / 128
  let y : Fin 4 := ⟨entry xs / 32 % 4, Nat.mod_lt _ (by decide)⟩
  have h := (Bool.and_eq_true_iff.mp (verified xs (by simp [xs,small]))).2
  rcases Bool.or_eq_true_iff.mp h with clear | move
  · exact .inl (funext fun i => eq_of_beq
      (List.all_eq_true.mp clear (c i) (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  right
  have good : (((decide (d < xs.length) && (xs[d]?.getD 0 != y)) &&
      (xs.take d).all (fun z => z != xs[d]?.getD 0 && z != y)) &&
      decide (price (xs.set d y) < price xs)) = true := move
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at good
  obtain ⟨⟨⟨lt,diff⟩,above⟩,less⟩ := good
  let i : Fin n := ⟨d,by simpa [xs] using lt⟩
  have src : xs[d]?.getD 0 = c i := by
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_ofFn lt
  rw [src] at diff above
  refine ⟨i,y,⟨diff,?_⟩,by rw [place_row]; exact less⟩
  intro j sm
  have tj : j.val < (xs.take d).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨sm,Nat.lt_trans sm lt⟩
  have mem : c j ∈ xs.take d := List.mem_iff_getElem.mpr
    ⟨j.val,tj,by rw [List.getElem_take]; exact List.getElem_ofFn _⟩
  simpa only [Bool.and_eq_true,bne_iff_ne] using List.all_eq_true.mp above _ mem

theorem to_zero (small : n ≤ 6) :
    Reach c (fun _ => 0) (price (List.ofFn c)) := by
  generalize h : price (List.ofFn c) = d
  induction d using Nat.strongRecOn generalizing c with
  | ind d ih =>
    rcases descend (c := c) small with e | ⟨i,y,leg,less⟩
    · rw [e]; exact (Reach.refl _).weaken (Nat.zero_le _)
    rw [h] at less
    obtain ⟨ys,path,last,len⟩ := ih _ less rfl
    exact ⟨(i,y)::ys,⟨leg,path⟩,last,by rw [List.length_cons]; omega⟩

/-- Swap the prescribed peg with peg zero. -/
def home (a x : Fin 4) : Fin 4 :=
  if x = 0 then a else if x = a then 0 else x

theorem home_twice (a x : Fin 4) : home a (home a x) = x := by
  by_cases h : x = 0
  · simp [home,h]
  by_cases k : x = a
  · simp [home,h,k]
  simp [home,h,k]

theorem home_inj (a : Fin 4) {x y : Fin 4} (h : home a x = home a y) : x = y :=
  (home_twice a x).symm.trans ((congrArg (home a) h).trans (home_twice a y))

theorem gather (c : Board n 4) (a : Fin 4) (small : n ≤ 6) :
    Reach c (fun _ => a) (price (List.ofFn (home a ∘ c))) := by
  obtain ⟨ys,l,last,len⟩ := to_zero (c := home a ∘ c) small
  obtain ⟨zs,path,atEnd,letters,_⟩ := relabel (home a) (fun _ => True)
    (fun _ _ _ _ => home_inj a) _ ys l (fun _ => trivial) (fun _ _ => trivial)
  have eq : home a ∘ (home a ∘ c) = c := funext (fun i => home_twice _ _)
  rw [eq] at path atEnd
  have sz := congrArg List.length letters
  rw [List.length_map,length_word,length_word] at sz
  rw [last] at atEnd
  exact ⟨zs,path,atEnd.trans (funext fun _ => by simp [home]),by omega⟩

theorem small_gather (c : Board n 4) (a : Fin 4) (small : n ≤ 6) :
    Reach c (fun _ => a) (limit n) := by
  apply (gather c a small).weaken
  simpa only [List.length_ofFn] using
    bound (List.ofFn (home a ∘ c)) (by simpa)

end Hanoi.Replay.GatherBook
