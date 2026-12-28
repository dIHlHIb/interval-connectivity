import Turns

namespace Encoding
open StreamGraph Discrepancy Shuffling

theorem totalTiny {α : Type} {l : List α} {f : α → Int} {B : Int}
    (h : ∀ a ∈ l, tiny (f a) B) : tiny (total l f) (l.length * B) := by
  have hi := mono (xs := l) (fun a ha => (h a ha).2)
  have lo := mono (xs := l) (fun a ha => (h a ha).1)
  rw [totalConst] at hi lo
  rw [Int.mul_neg] at lo
  exact ⟨lo,hi⟩

theorem dotSum {α : Type} (l : List α) (u : α → Weight) (n : Nat) :
    dot n (fun x y z => total l (fun i => u i x y z)) = total l (fun i => dot n (u i)) := by
  unfold dot
  simp only [← totalRight]
  apply allTotal

theorem dotSub (n : Nat) (u v : Weight) :
    dot n (fun x y z => u x y z - v x y z) = dot n u - dot n v := by
  simp only [dot,allSum,volume,Int.sub_mul,totalSub]

variable {S p m n L : Nat}

def sumCoins (coins : List (Conversation S)) (p : Nat) (l : List Column) :=
  total coins (fun r => raw r p l)

def response (coins : List (Conversation S)) (p : Nat) (pad l : List Column) :=
  total (mix (l++pad)) (sumCoins coins p)

theorem stable (coins : List (Conversation S)) (p : Nat) (pad : List Column) :
    regular (response coins p pad) := fun _ _ h => same (h.append_right pad) _

def mass (coins : List (Conversation S)) (m : Nat) : Int :=
  (count m : Int)*coins.length

theorem positiveMass {coins : List (Conversation S)} (ne : coins ≠ []) (m : Nat) :
    0 < mass coins m := by
  have hc := Shuffling.positive m
  have hp := List.length_pos_iff.mpr ne
  exact Int.mul_pos (by omega) (by omega)

theorem coinBound (coins : List (Conversation S)) (p : Nat) (w : Net)
    (room : 24*(L+2) ≤ n) :
    tiny (((2^(L+2):Nat):Int)*dot n (fun x y z => sumCoins coins p (w.map (read x y z))))
      ((coins.length:Int)*(((2^(3*p*S):Nat):Int)*space n)) := by
  unfold sumCoins
  rw [dotSum coins (fun r x y z => raw r p (w.map (read x y z))),← totalLeft]
  exact totalTiny fun r _ => single r p w room

theorem average (coins : List (Conversation S)) (p : Nat) (w : Net) (pad : List Column)
    (room : 24*(L+2) ≤ n) :
    tiny (((2^(L+2):Nat):Int)*dot n (fun x y z => response coins p pad (w.map (read x y z))))
      (mass coins (w.length+pad.length)*(((2^(3*p*S):Nat):Int)*space n)) := by
  let u := w ++ pad.map plain
  have len : (mix u).length = count (w.length+pad.length) := by simp [Shuffling.size,u]
  have e (x y z : Bits) :
      response coins p pad (w.map (read x y z)) =
      total (mix u) (fun ws => sumCoins coins p (ws.map (read x y z))) := by
    have eq : u.map (read x y z) = w.map (read x y z) ++ pad := by
      rw [show u = _ from rfl,List.map_append,List.map_map,
        show (read x y z ∘ plain) = id from rfl,List.map_id]
    rw [response,← eq,mixMap,totalMap]
  simp only [e]
  rw [dotSum (mix u) (fun ws x y z => sumCoins coins p (ws.map (read x y z))),
    ← totalLeft,mass,Int.mul_assoc,← len]
  exact totalTiny fun ws _ => coinBound coins p ws room

theorem expenseBound (coins : List (Conversation S)) (p : Nat) (pad : List Column)
    (room : 24*(L+2) ≤ n) {j : Nat} {u : Weight}
    (h : Expense (response coins p pad) m j u) :
    tiny (((2^(L+2):Nat):Int)*dot n u)
      (((2^j:Nat):Int)*(mass coins (m+pad.length)*(((2^(3*p*S):Nat):Int)*space n))) := by
  induction h with
  | basic w e =>
    subst m
    rw [Nat.pow_zero,Int.ofNat_one,Int.one_mul]
    exact average coins p w pad room
  | @sub j u v _ _ a b =>
    rw [dotSub,Int.mul_sub,Nat.pow_succ 2 j,Nat.mul_comm _ 2,Int.ofNat_mul,Int.mul_assoc]
    unfold tiny at *
    omega

theorem bounded (coins : List (Conversation S)) (p : Nat) (pad l : List Column) :
    tiny (response coins p pad l) (mass coins (l.length+pad.length)) := by
  unfold response mass
  rw [← List.length_append,← Shuffling.size,← Int.mul_one (coins.length:Int)]
  apply totalTiny
  intro cs _
  apply totalTiny
  intro r _
  unfold raw
  cases r.answer (exchange r cs p) <;> simp [tiny,sign]

theorem scoreCorrect (coins : List (Conversation S)) (p : Nat) (l : List Column) (b : Bool)
    (h : errorThird (coins.map fun r => r.answer (exchange r l p)) b) :
    (coins.length:Int) ≤ 3*(sign (!b)*sumCoins coins p l) := by
  have H := errorScore (coins.map fun r => r.answer (exchange r l p)) b
  have eq (a : Bool) : sign a * sign b = sign (!b) * sign (!a) := by
    cases a <;> cases b <;> decide
  rw [totalMap,List.length_map] at H
  simp only [eq,totalLeft] at H
  unfold errorThird at h
  rw [List.length_map] at h
  unfold sumCoins raw
  omega

theorem good (coins : List (Conversation S)) (p : Nat) (pad l : List Column)
    (ok : ∀ cs : List Column, cs.length = m → triangles cs ≤ 1 →
      errorThird (coins.map fun r => r.answer (exchange r cs p)) (decide (triangles cs = 0)))
    (len : l.length + pad.length = m) (ht : triangles pad = 0) (hl : triangles l ≤ 1) :
    mass coins m ≤ 3*(sign (!(decide (triangles l = 0))) * response coins p pad l) := by
  have hs (cs : List Column) (h : cs ∈ mix (l++pad)) := mixed h
  have a (cs : List Column) (h : cs ∈ mix (l++pad)) :
      (coins.length:Int) ≤ 3*(sign (!(decide (triangles l = 0))) * sumCoins coins p cs) := by
    have le := (hs cs h).length_eq
    have tr := respects (hs cs h)
    rw [List.length_append,len] at le
    rw [join,ht,Nat.add_zero] at tr
    rw [← tr]
    exact scoreCorrect coins p cs _ (ok cs le (by omega))
  have hh := mono a
  rw [totalConst,Shuffling.size,List.length_append,len,totalLeft,totalLeft] at hh
  exact hh

end Encoding
