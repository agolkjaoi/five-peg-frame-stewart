import HanoiEndgame

/-! Locating the first and last designated marks and the two marks
surrounding an actual move. Blocks own their moves up to, but excluding,
the next mark. A mark at the final board can have no moves. -/
namespace Hanoi
open MarkProblem

theorem parkingMoves_append (xs ys : List (ParkingBlock n)) :
    parkingMoves (xs++ys) = parkingMoves xs ++ parkingMoves ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,parkingMoves,ih,List.append_assoc]

namespace MarkProblem

abbrev Unmarked (bs : List (ParkingBlock n)) := ∀ b ∈ bs, b.kind ≠ .designated

def StartsDesignated (bs : List (ParkingBlock n)) : Prop :=
  ∃ b rest, bs=b::rest ∧ b.kind=.designated

private theorem first_cut (bs : List (ParkingBlock n)) :
    ∃ pre tail, bs=pre++tail ∧ Unmarked pre ∧ (tail=[] ∨ StartsDesignated tail) := by
  induction bs with
  | nil => exact ⟨[],[],rfl,by simp [Unmarked],Or.inl rfl⟩
  | cons b bs ih =>
    by_cases h : b.kind=.designated
    · exact ⟨[],b::bs,rfl,by simp [Unmarked],Or.inr ⟨b,bs,rfl,h⟩⟩
    · obtain ⟨pre,tail,eq,plain,done⟩ := ih
      exact ⟨b::pre,tail,by simp [eq],by simpa [Unmarked] using And.intro h plain,done⟩

private theorem last_cut (bs : List (ParkingBlock n)) :
    Unmarked bs ∨ ∃ mid post, bs=mid++post ∧ StartsDesignated post ∧ Unmarked (post.drop 1) := by
  induction bs with
  | nil => exact Or.inl (by simp [Unmarked])
  | cons b bs ih =>
    rcases ih with plain | ⟨mid,post,eq,start,last⟩
    · by_cases h : b.kind=.designated
      · exact Or.inr ⟨[],b::bs,rfl,⟨b,bs,rfl,h⟩,plain⟩
      · exact Or.inl (by simpa [Unmarked] using And.intro h plain)
    · exact Or.inr ⟨b::mid,post,by simp [eq],start,last⟩

/-- The terminal designated block belongs to post. In particular mid is
empty if the first and last designated marks coincide. -/
theorem designated_span (bs : List (ParkingBlock n)) :
    Unmarked bs ∨ ∃ pre mid post, bs=pre++(mid++post) ∧ Unmarked pre ∧
      StartsDesignated (mid++post) ∧ StartsDesignated post ∧ Unmarked (post.drop 1) := by
  obtain ⟨pre,tail,eq,plain,empty | start⟩ := first_cut bs
  · exact Or.inl (by simpa [eq,empty] using plain)
  · rcases last_cut tail with none | ⟨mid,post,h,last,afterLast⟩
    · obtain ⟨b,rest,rfl,h⟩ := start
      exact False.elim (none b List.mem_cons_self h)
    · exact Or.inr ⟨pre,mid,post,by rw [eq,h],plain,h ▸ start,last,afterLast⟩

structure DesignatedState (g : MarkProblem n) (lim : Limits n) (spent : Nat) (c : Board n 5) : Prop where
  landed : c lim.bottom=g.P
  late : lim.W ≤ spent+lim.late
  crowd : g.outsideCount c ≤ lim.K
  clear : g.TwoClear c
  outside : g.Outside c

theorem marked_after (pre post : List (ParkingBlock n)) {g : MarkProblem n} {lim : Limits n}
    {s : Nat} {c : Board n 5} (marks : g.Marked lim s c (pre++post)) :
    g.Marked lim (s+movesOf g.small (parkingMoves pre)) (run c (parkingMoves pre)) post := by
  induction pre generalizing s c with
  | nil => simpa [parkingMoves,movesOf,run] using marks
  | cons b bs ih =>
    simpa [parkingMoves,run_append,movesOf,List.countP_append,Nat.add_assoc] using ih marks.2.2.2.2

theorem designated_state (pre post : List (ParkingBlock n)) {g : MarkProblem n} {lim : Limits n}
    {s : Nat} {c : Board n 5} (marks : g.Marked lim s c (pre++post)) (start : StartsDesignated post) :
    DesignatedState g lim (s+movesOf g.small (parkingMoves pre)) (run c (parkingMoves pre)) := by
  obtain ⟨b,rest,rfl,tag⟩ := start
  obtain ⟨label,clear,⟨i,hi,out,_⟩,_,_⟩ := marked_after pre _ marks
  rw [tag,MarkProblem.label] at label
  split at label
  · rename_i h
    exact ⟨h.1,h.2.1,h.2.2,clear,i,hi,out⟩
  · contradiction

/-- The location is recorded twice, in blocks and in individual moves.
Both equalities refer to the same occurrence even if the disk moves often. -/
structure PivotWindow (mid post : List (ParkingBlock n)) (front : List (Move n 5)) (m : Move n 5) where
  lead : List (ParkingBlock n)
  window : List (ParkingBlock n)
  trail : List (ParkingBlock n)
  left : List (Move n 5)
  right : List (Move n 5)
  parts : mid=lead++(window++trail)
  first : StartsDesignated (window++(trail++post))
  last : StartsDesignated (trail++post)
  consecutive : Unmarked (window.drop 1)
  before : front=parkingMoves lead++left
  atMove : parkingMoves window=left++m::right

theorem enclose_move (mid post : List (ParkingBlock n))
    (start : StartsDesignated (mid++post)) (last : StartsDesignated post)
    (front back : List (Move n 5)) (m : Move n 5) (hit : parkingMoves mid=front++m::back) :
    Nonempty (PivotWindow mid post front m) := by
  cases mid with
  | nil => simp [parkingMoves] at hit
  | cons b bs =>
    obtain ⟨extra,tail,split,plain,next⟩ := first_cut bs
    let win := b::extra
    have blocks : b::bs=win++tail := by simp [win,split]
    have nextMark : StartsDesignated (tail++post) := by
      rcases next with rfl | ⟨a,rest,rfl,kind⟩
      · exact last
      · exact ⟨a,rest++post,rfl,kind⟩
    have cut : parkingMoves win++parkingMoves tail=front++m::back := by
      rwa [blocks,parkingMoves_append] at hit
    have locate : (∃ skip, front=parkingMoves win++skip ∧ parkingMoves tail=skip++m::back) ∨
        ∃ right, parkingMoves win=front++m::right := by
      rcases List.append_eq_append_iff.mp cut with skip | ⟨rest,winEq,endEq⟩
      · exact Or.inl skip
      · cases rest with
        | nil => exact Or.inl ⟨[],by simpa using winEq.symm,by simpa using endEq.symm⟩
        | cons a rest => exact Or.inr ⟨rest,(List.cons.inj endEq).1 ▸ winEq⟩
    rcases locate with ⟨skip,frontEq,tailEq⟩ | ⟨right,winEq⟩
    · have shorter : tail.length < (b::bs).length := by rw [split]; simp; omega
      obtain ⟨⟨lead,window,trail,left,right,parts,first,last',gap,before,atMove⟩⟩ :=
        enclose_move tail post nextMark last skip back m tailEq
      exact ⟨⟨win++lead,window,trail,left,right,by rw [blocks,parts,List.append_assoc],
        first,last',gap,by rw [frontEq,before,parkingMoves_append,List.append_assoc],atMove⟩⟩
    · exact ⟨⟨[],win,tail,front,right,blocks,by simpa [blocks,List.append_assoc] using start,
        nextMark,plain,rfl,winEq⟩⟩
termination_by mid.length

/-- Rank x uses P if some occurrence has P as its source or destination.
The board at the source is obtained by replaying the preceding moves. -/
def UsesPeg (P : Fin 5) (c : Board n 5) (ms : List (Move n 5)) (x : Fin n) :=
  ∃ front dst back, ms=front++(x,dst)::back ∧ (run c front x=P ∨ dst=P)

private theorem greatest_below (pred : Fin n → Prop) (k : Nat) :
    (∀ x : Fin n, x.val < k → ¬pred x) ∨
    ∃ x : Fin n, x.val < k ∧ pred x ∧ ∀ i : Fin n, i.val < k → pred i → i ≤ x := by
  classical
  induction k with
  | zero => exact Or.inl (by omega)
  | succ k ih =>
    by_cases atK : ∃ x, x.val=k ∧ pred x
    · obtain ⟨x,h,hx⟩ := atK
      exact Or.inr ⟨x,by omega,hx,fun _ _ _ => by omega⟩
    · have below (i : Fin n) (hi : i.val < k+1) (p : pred i) : i.val < k := by
        have ne : i.val ≠ k := fun eq => atK ⟨i,eq,p⟩
        omega
      rcases ih with none | ⟨x,h,hx,top⟩
      · exact Or.inl (fun i hi p => none i (below i hi p) p)
      · exact Or.inr ⟨x,by omega,hx,fun i hi p => top i (below i hi p) p⟩

theorem largest_reuse (b : Fin n) (P : Fin 5) (c : Board n 5) (mid post : List (ParkingBlock n))
    (start : StartsDesignated (mid++post)) (last : StartsDesignated post) :
    (∀ i, i < b → ¬UsesPeg P c (parkingMoves mid) i) ∨
    ∃ x : Fin n, x < b ∧ (∀ i, i < b → UsesPeg P c (parkingMoves mid) i → i ≤ x) ∧
      ∃ front dst, (run c front x=P ∨ dst=P) ∧ Nonempty (PivotWindow mid post front (x,dst)) := by
  rcases greatest_below (UsesPeg P c (parkingMoves mid)) b.val with none | ⟨x,h,hx,top⟩
  · exact Or.inl none
  · obtain ⟨front,dst,back,hit,touch⟩ := hx
    exact Or.inr ⟨x,h,top,front,dst,touch,enclose_move mid post start last front back _ hit⟩

end MarkProblem

theorem legalParking_parts (xs ys : List (ParkingBlock n)) {P : Fin 5} {big : List (Fin n)} {c : Board n 5}
    (valid : LegalParking P big c (xs++ys)) :
    LegalParking P big c xs ∧ LegalParking P big (run c (parkingMoves xs)) ys := by
  induction xs generalizing c with
  | nil => exact ⟨True.intro,valid⟩
  | cons b bs ih =>
    obtain ⟨legal,off,free,rest⟩ := valid
    obtain ⟨first,last⟩ := ih rest
    exact ⟨⟨legal,off,free,first⟩,by simpa only [parkingMoves,run_append] using last⟩

theorem Throughout.finish {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A (run c ms) := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ih h.2

theorem Throughout.both {A B : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (a : Throughout A c ms) (b : Throughout B c ms) : Throughout (fun u => A u ∧ B u) c ms := by
  induction ms generalizing c with
  | nil => exact ⟨a,b⟩
  | cons m ms ih => exact ⟨⟨a.1,b.1⟩,ih a.2 b.2⟩

namespace MarkProblem

theorem diskPrefix_sublist {i r n : Nat} (le : i ≤ r) (bound : r ≤ n) :
    (diskPrefix i (Nat.le_trans le bound)).Sublist (diskPrefix r bound) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | step h ih => rw [diskPrefix_succ]; exact (ih (by omega)).trans (List.sublist_append_left ..)

theorem outsideBelow_le_count {g : MarkProblem n} {b : Fin n}
    (disks : g.small=diskPrefix (b.val+1) b.isLt) (x : Fin n) (le : x ≤ b) (c : Board n 5) :
    outsideBelow x g.P c ≤ g.outsideCount c := by
  have sub := diskPrefix_sublist (show x.val ≤ b.val+1 by omega) b.isLt
  have count := sub.countP_le (p := fun d => decide (c d ≠ g.P))
  simpa [outsideCount,disks,outsideBelow,diskPrefix,List.countP_map,Function.comp_def,belowIndex] using count

theorem arrival_uses {P : Fin 5} {c : Board n 5} {ms : List (Move n 5)} {m : Move n 5}
    (hm : m ∈ ms) (dst : m.2=P) : UsesPeg P c ms m.1 := by
  obtain ⟨front,back,eq⟩ := List.mem_iff_append.mp hm
  exact ⟨front,m.2,back,eq,Or.inr dst⟩

theorem vacant_of_designated {g : MarkProblem n} {lim : Limits n} {s : Nat} {c : Board n 5}
    (state : DesignatedState g lim s c) {Y : List (Fin n)} (sub : ∀ i ∈ Y, i ∈ g.small)
    (off : OffPeg g.P Y c) : VacantOnFour g.P Y c := by
  obtain ⟨u,_,_,up,_,clear⟩ := state.clear
  exact ⟨omitPeg g.P u,fun d hd eq => (clear d (sub d hd)).1 (omit_inj (off d hd) up eq)⟩

/-- At a designated mark with no later reuse, keep all disks below b
which are already off P. Their count agrees with the no-reuse form of (8). -/
def outsideAt (b : Fin n) (P : Fin 5) (c : Board n 5) :=
  (diskPrefix b.val (Nat.le_of_lt b.isLt)).filter (fun i => decide (c i ≠ P))

theorem outsideAt_spec (b : Fin n) (P : Fin 5) (c : Board n 5) (ms : List (Move n 5)) :
    let Y := outsideAt b P c
    Y.Nodup ∧ Y.length=outsideBelow b P c ∧
      (∀ i, i ∈ Y ↔ i < b ∧ c i ≠ P) ∧
      movesOf Y ms = ms.countP (fun m => decide (m.1 < b ∧ c m.1 ≠ P)) := by
  have mem (i : Fin n) : i ∈ outsideAt b P c ↔ i < b ∧ c i ≠ P := by
    constructor
    · intro h
      obtain ⟨hi,out⟩ := List.mem_filter.mp h
      obtain ⟨idx,_,eq⟩ := List.mem_map.mp hi
      exact ⟨eq ▸ idx.isLt,of_decide_eq_true out⟩
    · rintro ⟨hi,out⟩
      exact List.mem_filter.mpr ⟨diskPrefix_contains _ _ i hi,decide_eq_true out⟩
  refine ⟨((diskPrefix_sorted b.val _).filter _).imp (fun h => by omega),?_,mem,?_⟩
  · simp [outsideAt,outsideBelow,diskPrefix,←List.countP_eq_length_filter,List.countP_map,Function.comp_def,belowIndex]
    congr 1
  · simp only [movesOf,mem]

theorem candidate_count_le (x b : Fin n) (P : Fin 5) (c : Board n 5) :
    (outsideCandidates x b P c).length ≤ outsideBelow b P c := by
  rw [(outsideCandidates_spec x b P c []).2.1]
  apply List.countP_mono_left
  intro i _ hit
  have out := (of_decide_eq_true hit).2.2
  simpa using out

end MarkProblem
end Hanoi
