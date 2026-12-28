import Target

namespace Differences

abbrev Seq := Nat → Int

/- Strict degree bound. Factor out the linear term at any point. -/
def Poly : Nat → Seq → Prop
  | 0, p => ∀ x, p x = 0
  | d+1, p => ∀ a : Nat, ∃ q : Seq, Poly d q ∧ ∀ x : Nat,
      p x - p a = ((x:Int)-a)*q x

variable {d n : Nat} {p q : Seq}

theorem Poly.zero (d : Nat) : Poly d (fun _ => 0) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun _ => ⟨_,ih,fun _ => by simp⟩

theorem Poly.raise (h : Poly d p) : Poly (d+1) p := by
  induction d generalizing p with
  | zero =>
    exact fun _ => ⟨_,zero _,fun x => by simp [show ∀ t, p t = 0 from h]⟩
  | succ d ih =>
    rw [Poly] at h ⊢
    intro a
    obtain ⟨f,hf,r⟩ := h a
    exact ⟨f,ih hf,r⟩

theorem Poly.weaken (h : Poly d p) (le : d ≤ n) : Poly n p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact (ih (by omega)).raise

theorem Poly.const (v : Int) : Poly (d+1) (fun _ => v) :=
  fun _ => ⟨_,zero _,fun _ => by simp⟩

theorem Poly.sub (hp : Poly d p) (hq : Poly d q) :
    Poly d (fun x => p x - q x) := by
  induction d generalizing p q with
  | zero =>
    rw [Poly] at *
    intro x
    rw [hp,hq]; rfl
  | succ d ih =>
    rw [Poly] at *
    intro a
    obtain ⟨f,hf,ef⟩ := hp a
    obtain ⟨g,hg,eg⟩ := hq a
    refine ⟨_,ih hf hg,?_⟩
    intro x
    rw [Int.mul_sub,← ef,← eg]; omega

theorem Poly.scale (hp : Poly d p) (v : Int) : Poly d (fun x => v * p x) := by
  induction d generalizing p with
  | zero =>
    rw [Poly] at *
    intro x
    simp [hp]
  | succ d ih =>
    rw [Poly] at *
    intro a
    obtain ⟨f,hf,ef⟩ := hp a
    refine ⟨_,ih hf,?_⟩
    intro x
    rw [← Int.mul_sub,ef,Int.mul_left_comm]

theorem Poly.linear (hp : Poly d p) (b : Nat) :
    Poly (d+1) (fun x => ((x:Int)-b)*p x) := by
  induction d generalizing p with
  | zero =>
    have hh : p = fun _ => 0 := funext hp
    rw [hh]
    simpa using zero 1
  | succ d ih =>
    intro a
    have h := hp
    rw [Poly] at h
    obtain ⟨f,hf,ef⟩ := h a
    refine ⟨_,hp.sub (hf.raise.scale ((b:Int)-a)),?_⟩
    intro x
    dsimp only
    rw [Int.mul_sub,Int.mul_left_comm _ ((b:Int)-a),← ef,
      Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.sub_mul]
    omega

theorem Poly.shift (hp : Poly d p) (h : Nat) : Poly d (fun x => p (x+h)) := by
  induction d generalizing p with
  | zero => exact fun x => (show ∀ y, p y = 0 from hp) _
  | succ d ih =>
    intro a
    rw [Poly] at hp
    obtain ⟨v,hv,ev⟩ := hp (a+h)
    refine ⟨_,ih hv,?_⟩
    intro x
    rw [ev,Int.ofNat_add,Int.ofNat_add,show (x:Int)+h-((a:Int)+h) = x-a by omega]

theorem Poly.step (hp : Poly (d+1) p) (h : Nat) :
    Poly d (fun x => p x - p (x+h)) := by
  induction d generalizing p with
  | zero =>
    rw [Poly] at hp
    intro x
    obtain ⟨f,hf,ef⟩ := hp (x+h)
    rw [Poly] at hf
    dsimp only
    rw [ef,hf,Int.mul_zero]
  | succ d ih =>
    rw [Poly] at hp
    obtain ⟨f,hf,ef⟩ := hp 0
    have aft := hf.shift h
    have e : (fun x => p x - p (x+h)) =
        (fun x : Nat => ((x:Int)-0)*(f x-f (x+h)) - h*f (x+h)) := by
      funext x
      have a := ef x
      have b := ef (x+h)
      simp only [Int.ofNat_zero,Int.sub_zero,Int.ofNat_add,Int.add_mul,Int.mul_sub] at *
      omega
    rw [e]
    exact ((ih hf).linear 0).sub (aft.scale h)

theorem Poly.vanish (hp : Poly d p) (h : Nat) (le : d ≤ n) (r : Nat) :
    diff p h n r = 0 := by
  have aux (q : Seq) (k x : Nat) :
      diff q h (k+1) x = diff (fun y => q y - q (y+h)) h k x := by
    induction k generalizing x with
    | zero => rfl
    | succ k j => rw [diff, j, j,diff]
  have down (k : Nat) (v : Seq) (hv : Poly k v) (x : Nat) : diff v h k x = 0 := by
    induction k generalizing v x with
    | zero => exact (show ∀ t, v t = 0 from hv) _
    | succ k j => rw [aux]; exact j _ (hv.step h) x
  exact down _ _ (hp.weaken le) r

end Differences
