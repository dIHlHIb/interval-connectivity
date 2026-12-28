import Coins

namespace Encoding
open StreamGraph Discrepancy Differences

theorem exactDot (n : Nat) (v : Int) :
    dot n (fun x y z => sign (coeff n x y z)*v) = (space n:Int)*v := by
  rw [← allConst]
  have eq (x y z : Bits) (hx : x.length = n) (hy : y.length = n) (hz : z.length = n) :
      sign (coeff n x y z)*v*chi x y z = v := by
    rw [chi_eq hx hy hz]
    cases coeff n x y z <;> simp [sign]
  exact Int.le_antisymm
    (allMono fun x y z a b c => by rw [eq x y z a b c]; exact Int.le_refl _)
    (allMono fun x y z a b c => by rw [eq x y z a b c]; exact Int.le_refl _)

theorem strip {P B v : Int} (hp : 0 < P) (h : tiny (P*v) (P*B)) : tiny v B := by
  have l := h.1
  rw [← Int.mul_neg] at l
  exact ⟨Int.le_of_mul_le_mul_left l hp,Int.le_of_mul_le_mul_left h.2 hp⟩

theorem removeScale (j C n : Nat) (B v : Int)
    (h : tiny (((2^(j+C+32*j):Nat):Int)*((space n:Int)*v))
      (((2^j:Nat):Int)*(B*(((2^C:Nat):Int)*space n)))) :
    tiny (((2^(32*j):Nat):Int)*v) B := by
  let P := ((2^j:Nat):Int)*(((2^C:Nat):Int)*space n)
  have pos : 0 < P := by
    have a := Nat.two_pow_pos j
    have b := Nat.two_pow_pos C
    have c : 0 < space n := Nat.pow_pos (Nat.two_pow_pos _)
    exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  apply strip pos
  rw [Nat.pow_add,Nat.pow_add 2 j C,Int.ofNat_mul,Int.ofNat_mul] at h
  unfold P
  have he : ∀ a b c d : Int, a = c → b = d → tiny a b → tiny c d :=
    by intro a b c d e f; rw [e,f]; exact id
  refine he _ _ _ _ ?_ ?_ h <;> ac_rfl

variable {S p m : Nat}

theorem differences {l : List Column} (g : ∀ b, Codes l (bit 840 b))
    (coins : List (Conversation S)) (p : Nat) (pad : List Column) {M h j : Nat}
    (dj : 3*p*S+2 ≤ j) (room : h*j ≤ M) :
    tiny (((2^(32*j):Nat):Int) * diff
      (fun i => response coins p pad (shape l M i)) h j 0)
      (mass coins (M*(4+l.length)+pad.length)) := by
  let L := j+3*p*S+32*j-2
  have he : L+2 = j+3*p*S+32*j := by unfold L; omega
  have ok : 24*(L+2) ≤ 840*j := by omega
  have a := expenseBound coins p pad ok (test g (stable coins p pad) room)
  rw [he,exactDot] at a
  exact removeScale j (3*p*S) (840*j) _ _ a

theorem wide (sep : Separation) : CommunicationBound := by
  obtain ⟨K,sep⟩ := sep
  obtain ⟨l,hl,g⟩ := generate 840
  let R := 4+l.length
  refine ⟨(4*K+1)*R,?_⟩
  intro m S p public ne ok
  let M := m/R
  let pad : List Column := List.replicate (m%R) (false,false,false)
  let d := 3*p*S+2
  have len : M*(4+l.length)+pad.length = m := by
    rw [show pad = _ from rfl,List.length_replicate,Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div m R
  have ht : triangles pad = 0 := by
    unfold pad
    generalize m%R = q
    induction q <;> simp_all only [List.replicate_succ,List.replicate_zero,triangles,
      show hit (false,false,false) = 0 from rfl,Nat.zero_add]
  let f := fun i => response public p pad (shape l M i)
  have small : M ≤ K*d^2 := by
    by_cases more : 1 ≤ M
    · apply Nat.le_of_lt
      refine sep f M d (mass public m) (by unfold d; omega) (positiveMass ne _) ?_ ?_ ?_
      · intro i hi
        have b := bounded public p pad (shape l M i)
        rw [sizeShape _ hi,len] at b
        exact b
      · have c (i : Nat) (hi : i ≤ 1) := good public p pad (shape l M i) ok
          (by rw [sizeShape _ (by omega),len]) ht (by rw [hitsShape l hl]; exact hi)
        have h0 := c 0 (by decide)
        have h1 := c 1 (by decide)
        rw [hitsShape l hl,show sign (!decide (0 = 0)) = 1 from rfl,Int.one_mul] at h0
        rw [hitsShape l hl,show sign (!decide (1 = 0)) = -1 from rfl,Int.neg_one_mul] at h1
        dsimp only [f]
        omega
      · intro h j h1 h2
        have b := differences g public p pad h1 h2
        rw [len] at b
        exact b
    · omega
  let u := 3*p*S+1
  have sq : d^2 ≤ 4*u^2 := by
    rw [show 4*u^2 = (2*u)^2 by rw [Nat.mul_pow]]
    exact Nat.pow_le_pow_left (by unfold d u; omega) _
  have t := Nat.le_trans small (Nat.mul_le_mul_left K sq)
  have b : M+1 ≤ (4*K+1)*u^2 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm 4]
    have : 0 < u^2 := Nat.pow_pos (by unfold u; omega)
    omega
  have rem : m%R < R := Nat.mod_lt _ (by unfold R; omega)
  have le : m ≤ (M+1)*R := by
    rw [Nat.succ_mul]
    unfold pad at len
    rw [List.length_replicate] at len
    change M*R+m%R = m at len
    omega
  apply Nat.le_trans le
  rw [Nat.mul_right_comm (4*K+1) R]
  exact Nat.mul_le_mul_right _ b

theorem transferBound (h : CommunicationBound) : ConnectivityBound := by
  obtain ⟨A,h⟩ := h
  refine ⟨30*A*16,?_⟩
  intro n p S coins hn hp hs ok
  have le := connectivitySpace hn hp hs (h _) ok
  rw [Nat.mul_pow,← Nat.mul_assoc] at le
  exact le

#print axioms wide
#print axioms transferBound
end Encoding
