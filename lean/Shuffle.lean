import Target

namespace Shuffling
open Discrepancy
variable {α β : Type}

def put (x : α) : List α → List (List α)
 | [] => [[x]]
 | a::l => (x::a::l) :: (put x l).map (a::·)

def mix : List α → List (List α)
 | [] => [[]]
 | x::l => (mix l).flatMap (put x)

theorem flat (l : List α) (g : α → List β) (f : β → Int) :
    total (l.flatMap g) f = total l (fun x => total (g x) f) := by
  induction l <;> simp_all only [List.flatMap_nil,List.flatMap_cons,total,totalAppend]

theorem putting (x : α) (l : List α) (f : List α → Int) :
    total (put x l) f = f (x::l) + match l with
    | [] => 0
    | a::t => total (put x t) (fun u => f (a::u)) := by
  cases l <;> simp only [put,total,totalMap]

theorem two (x y : α) (l : List α) (f : List α → Int) :
    total (put x l) (fun u => total (put y u) f) =
    total (put y l) (fun u => total (put x u) f) := by
  induction l generalizing f with
  | nil => simp only [put,List.map_cons,List.map_nil,total]; omega
  | cons a l ih =>
    simp only [put,total,totalMap,← totalAdd]
    exact (by
      have := ih (fun t => f (a::t))
      simp only [totalAdd] at *
      omega)

theorem same {l r : List α} (p : l.Perm r) (f : List α → Int) :
    total (mix l) f = total (mix r) f := by
  induction p generalizing f with
  | nil => rfl
  | cons _ _ ih => simp only [mix,flat]; exact ih _
  | swap => simp only [mix,flat]; apply congrTotal; intro; intro; apply two
  | trans _ _ i j => exact (i f).trans (j f)

theorem putMap (g : α → β) (x : α) (l : List α) :
    put (g x) (l.map g) = (put x l).map (List.map g) := by
  induction l <;> simp_all [put,Function.comp_def]

theorem mixMap (g : α → β) (l : List α) :
    mix (l.map g) = (mix l).map (List.map g) := by
  induction l <;> simp_all [mix,List.map_flatMap,List.flatMap_map,Function.comp_def,putMap]

theorem placed (x : α) {l u : List α} (h : u ∈ put x l) : u.Perm (x::l) := by
  induction l generalizing u with
  | nil => simp [put] at h; subst u; exact .refl _
  | cons a l ih =>
    simp only [put,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨v,hv,rfl⟩
    · exact .refl _
    · exact ((ih hv).cons a).trans (.swap _ _ _)

theorem mixed {u l : List α} (h : u ∈ mix l) : u.Perm l := by
  induction l generalizing u with
  | nil => simp [mix] at h; subst u; exact .refl _
  | cons x l ih =>
    obtain ⟨v,hv,p⟩ := List.mem_flatMap.mp h
    exact (placed x p).trans ((ih hv).cons _)

theorem self (l : List α) : l ∈ mix l := by
  induction l with
  | nil => simp [mix]
  | cons x l ih =>
    apply List.mem_flatMap.mpr
    exact ⟨l,ih,by cases l <;> simp [put]⟩

def count (n : Nat) := (mix (List.replicate n ())).length

theorem size (l : List α) : (mix l).length = count l.length := by
  have h : l.map (fun _ => ()) = List.replicate l.length () := by
    induction l <;> simp_all [List.replicate_succ]
  rw [count,← h,mixMap,List.length_map]

theorem positive (n : Nat) : 0 < count n :=
  List.length_pos_of_mem (self _)

end Shuffling
