import HanoiReplayCornerSubstitute

/-! A free choice of the first letters. Only the suffix is constrained
by the actual trajectory. This removes the cyclic matching condition. -/
namespace Hanoi.Replay.Switch
open Essential General General.Virtual FrameLevels

variable {p n t μ budget L pay : Nat} {A B C : Fin p} {S : List (Fin p)} {Z : Word p}

theorem inside_pair (a : A ∈ S) (b : B ∈ S) : Inside S [edge A B] :=
  fun _ no => Avoids.single (fun e => no (e ▸ a)) (fun e => no (e ▸ b))

theorem inside_append {U V : Word p} (u : Inside S U) (v : Inside S V) : Inside S (U++V) :=
  fun _ no => (u _ no).append (v _ no)

/-- For any prescribed final pair, activate n+2 disks in 2^n+1
letters. With n positive the first 2^n letters already touch all
three pegs. -/
theorem Triangle.end_pair (s : Triangle S) (a : A ∈ S) (c : C ∈ S) (ac : A ≠ C)
    (n : Nat) (pos : 0 < n) :
    ∃ U, Plays (n+2) (U ++ [edge A C]) ∧ Inside S U ∧
      U.length = 2^n ∧ ∀ P ∈ S, ¬Avoids P U := by
  obtain ⟨B,b,ab,cb⟩ := spare s.nd s.size a c ac
  obtain ⟨xs,l,cost⟩ := full_three s.nd s.size a b ab n
  let lo : Board n p := fun _ => A
  let hi : Board 2 p := fun i => if i = 0 then A else B
  let m : Move (n+2) p := (Fin.natAdd n 1,C)
  let e : Move (n+2) p := (Fin.natAdd n 0,C)
  let v := place hi 1 C
  have start : hi 1 = B := by simp [hi]
  have endA : v 0 = A := by simp [v,hi,place]
  have initial : Legal (stack lo hi) m := by
    rw [show m = (Fin.natAdd n 1,C) from rfl,legal_right]
    refine ⟨⟨by simpa [start] using Ne.symm cb,?_⟩,fun i => ⟨by rw [start]; exact ab,ac⟩⟩
    intro i lt
    have eq : i = 0 := by omega
    subst i;exact ⟨by rw [start];exact ab,ac⟩
  have first : place (stack lo hi) m.1 m.2 = stack lo v := place_right ..
  have last : Legal (stack (fun _ : Fin n => B) v) e := by
    rw [show e = (Fin.natAdd n 0,C) from rfl,legal_right]
    exact ⟨⟨by simpa only [endA] using ac,fun i lt => by change i < (0 : Fin 2) at lt;omega⟩,
      fun _ => ⟨by rw [endA]; exact ab.symm,cb.symm⟩⟩
  let ys := xs.map (renumber (Fin.castAdd 2))
  obtain ⟨leg,finish,letters⟩ := path_stack v l.legal
  rw [l.last] at finish
  have act (i : Fin n) : Visits xs i := by
    apply Classical.byContradiction
    intro no
    have idle := run_stationary lo i xs (fun u h u' => no ⟨u,h,u'⟩)
    change run (fun _ => A) xs i = A at idle
    rw [l.last] at idle
    exact ab idle.symm
  let U := edge B C :: word lo xs
  refine ⟨U,⟨stack lo hi,m::(ys++[e]),⟨initial,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · rw [first]
    exact (legalPath_append ..).mpr ⟨leg,by rw [show run _ ys = _ from finish];exact ⟨last,trivial⟩⟩
  · intro i
    rw [visits_cons,visits_append]
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨u,h,eq⟩ := act i
      exact .inr (.inl ⟨_,List.mem_map.mpr ⟨u,h,rfl⟩,congrArg (Fin.castAdd 2) eq⟩)
    | right i =>
      by_cases eq : i = 1
      · subst i;exact .inl rfl
      have zero : i = 0 := by omega
      subst i;exact .inr (.inr ⟨_,List.mem_cons_self,rfl⟩)
  · rw [word,first,word_append]
    simp only [ys,lo,m,e,U,letters,finish,word,stack_right,start,endA,List.cons_append]
  · exact inside_append (inside_pair b c) l.inside
  · simp only [U,List.length_cons,length_word,cost]
  intro P mem off
  have pair := off.step.1
  have eq := (s.unique b c cb.symm mem pair.1 pair.2).symm.trans
    (s.unique b c cb.symm a ab.symm ac.symm)
  exact off.step.2.start (act ⟨0,pos⟩) eq.symm


/-- With a spare unit of budget the entire new word is made before
the join. In the tight case a single later letter suffices. -/
theorem Rebuild.synth (s : Triangle S) (a : A ∈ S) (c : C ∈ S) (ac : A ≠ C)
    (pos : 0 < n) (room : 2^n ≤ budget)
    (tight : budget = 2^n → [edge A C].Sublist Z)
    (eq : L + (2^n+1) ≤ pay + μ*(n+2)) :
    Rebuild S budget Z μ L pay := by
  obtain ⟨U,play,inside,len,all⟩ := s.end_pair a c ac n pos
  by_cases full : budget = 2^n
  · refine ⟨_,U,[edge A C],play,inside,.inr ⟨by omega,all⟩,tight full,?_⟩
    simp only [List.length_cons,List.length_nil]; omega
  refine ⟨n+2,U++[edge A C],[],by rw [List.append_nil];exact play,
    inside_append inside (inside_pair a c),.inr ⟨?_,?_⟩,List.nil_sublist _,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil];omega
  · intro P mem off
    exact all _ mem (off.sub (List.sublist_append_left ..))
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem Rebuild.fresh (s : Triangle S) (a : A ∈ S) (pos : 0 < n)
    (room : 2^n < budget) (eq : L + (2^n+1) ≤ pay + μ*(n+2)) :
    Rebuild S budget Z μ L pay := by
  obtain ⟨C,c,ac,_⟩ := (s.near a (fun _ : Fin 0 => A)).1
  exact Rebuild.synth s a c ac pos (Nat.le_of_lt room) (fun e => by omega) eq

theorem Rebuild.edge (s : Triangle S) (a : A ∈ S) (pos : 0 < n) (room : 2^n ≤ budget)
    (inside : Inside S Z) (proper : ∀ e ∈ Z, e.1 < e.2)
    (tail : budget = 2^n → 0 < Z.length)
    (eq : L + (2^n+1) ≤ pay + μ*(n+2)) :
    Rebuild S budget Z μ L pay := by
  by_cases le : 2^n < budget
  · exact Rebuild.fresh s a pos le eq
  have len := tail (by omega)
  obtain ⟨⟨X,Y⟩,e⟩ := List.exists_mem_of_ne_nil Z (by intro empty;rw [empty] at len;exact Nat.lt_irrefl _ len)
  have x : X ∈ S := Classical.byContradiction (fun no => (inside _ no _ e).1 rfl)
  have y : Y ∈ S := Classical.byContradiction (fun no => (inside _ no _ e).2 rfl)
  have lt : X < Y := proper _ e
  exact Rebuild.synth s x y (Fin.ne_of_lt lt) pos room
    (fun _ => by rw [Replay.edge,if_pos lt];exact List.singleton_sublist.mpr e) eq

/-- Upper moves only after the join. -/
theorem Rebuild.tail {V : Word p} {j : Nat} (play : Plays j V) (sub : V.Sublist Z)
    (eq : L + V.length ≤ pay + μ*j) :
    Rebuild S budget Z μ L pay :=
  ⟨j,[],V,play,fun _ _ => by simp [Avoids],.inl rfl,sub,by simpa using eq⟩


/-- Scalar arithmetic for a free price on n+3 disks and a tower price
on n+2. Both use the same power 2^n. -/
theorem price_power (t n : Nat) :
    2^(t+1)*(n+2) ≤ 2^n + 2^(t+1)*(t+2) := by
  have h := three_support (t+1) n
  have := Nat.two_pow_pos (t+1)
  have := Nat.two_pow_pos n
  simp only [Nat.mul_add,Nat.mul_one] at h ⊢
  omega

theorem tower_product (t n : Nat) :
    2*2^(t+1)*(n+2) ≤ 2^n + 2^(t+1)*(n+2) + 2^(t+1)*(t+2) := by
  have := price_power t n
  rw [Nat.mul_assoc];omega

theorem free_product (t n : Nat) :
    2*2^(t+1)*(n+3) ≤ 2^n + 2^(t+1)*(n+2) + 2^(t+1)*(t+4) := by
  have h := price_power t n
  simp only [Nat.mul_add,Nat.mul_assoc] at h ⊢
  omega

theorem Rebuild.free_tail {n : Nat} {U : Word p} {t δ : Nat}
    (play : Plays (n+2) U) (sub : U.Sublist Z)
    (size : U.length + 2^n + δ ≤ pay) :
    Rebuild S budget Z (2^(t+1)) (2*2^(t+1)*(n+3) + δ) (pay + 2^(t+1)*(t+4)) :=
  Rebuild.tail play sub (by have := free_product t n; omega)

end Hanoi.Replay.Switch
