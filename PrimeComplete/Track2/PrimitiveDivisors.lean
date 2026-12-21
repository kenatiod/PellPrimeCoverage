module

public import PrimeComplete.Track2.CombinedCharacterMatrix
public import PrimeComplete.Track2.PellIndexBounds

@[expose] public section

/-!
# Actual Pell ranks of apparition and normalized Lucas primitive divisors

The rank-of-apparition bound is formalized without a split hypothesis.
The remaining primitive-divisor theorem concerns existence, not the local
rank implication. Ordinary Carmichael primitive existence is not assumed
as an axiom in this module.
-/

namespace PrimeComplete.Track2

open Finset

variable {D : ℤ}

/-- Conversely to the earlier scalar-square observation, if the squared
reduced Pell power is one, the y-coordinate vanishes modulo an odd prime.
The norm identity makes the element equal to its conjugate. -/
theorem dvd_y_of_reducePell_pow_two_eq_one (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (f : Pell.Solution₁ D) (n : ℕ)
    (h : (reducePell D q f)^(2*n) = 1) :
    (q : ℤ) ∣ (f^n).y := by
  let z : ModQuad D q := ⟨((f^n).x : ZMod q), ((f^n).y : ZMod q)⟩
  have hsq : z*z = 1 := by
    rw [mul_comm 2 n, pow_mul, ← map_pow, pow_two] at h
    exact h
  have hP := congrArg (fun x : ℤ => (x : ZMod q)) (f^n).prop
  push_cast at hP
  have hnorm : z * star z = 1 := by
    apply QuadraticAlgebra.ext
    · simp [z, QuadraticAlgebra.re_one] <;> linear_combination hP
    · simp [z, QuadraticAlgebra.im_one] <;> ring
  have hstar : z = star z := by
    calc
      z = z*(z*star z) := by rw [hnorm, mul_one]
      _ = (z*z)*star z := by rw [mul_assoc]
      _ = star z := by rw [hsq, one_mul]
  have hi : ((f^n).y : ZMod q) = -((f^n).y : ZMod q) := by
    simpa [z] using congrArg (fun w : ModQuad D q => w.im) hstar
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  letI : Fact (2 < q) := ⟨hqgt⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    apply CharP.neg_one_ne_one (ZMod q) q
    linear_combination -h0
  have hy0 : (2 : ZMod q)*((f^n).y : ZMod q) = 0 := by linear_combination hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((mul_eq_zero.mp hy0).resolve_left htwo)

/-- The order of the square of the reduced Pell unit is precisely the
rank of apparition in the actual y-sequence at an odd prime. -/
noncomputable def pellRank (f : Pell.Solution₁ D) (q : ℕ) : ℕ :=
  orderOf ((reducePell D q f)^2)

theorem pell_y_dvd_iff_rank_dvd (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (f : Pell.Solution₁ D) (n : ℕ) :
    (q : ℤ) ∣ (f^n).y ↔ pellRank f q ∣ n := by
  rw [pellRank, orderOf_dvd_iff_pow_eq_one, ← pow_mul]
  exact ⟨reducePell_pow_two_of_dvd_y f n,
    dvd_y_of_reducePell_pow_two_eq_one q hq2 f n⟩

/-- Rank divides half the norm-one period for every odd unramified prime,
with the same proof in the split and nonsplit cases. -/
theorem pell_rank_dvd_half_order (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hD : ¬ ((q : ℤ) ∣ D)) (f : Pell.Solution₁ D) :
    pellRank f q ∣ normOneOrder D q / 2 := by
  have hDJ : jacobiSym D q ≠ 0 := by
    intro hz
    have hL : legendreSym q D = 0 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp
      ((legendreSym.eq_zero_iff q D).mp hL))
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hN : 2*(normOneOrder D q / 2) = normOneOrder D q := by
    unfold normOneOrder
    rcases (jacobiSym.trichotomy D q).resolve_left hDJ with hχ | hχ <;>
      rw [hχ] <;> omega
  apply (pell_y_dvd_iff_rank_dvd q hq2 f _).mp
  apply dvd_y_of_reducePell_pow_two_eq_one q hq2
  rw [hN]
  exact reducePell_pow_normOneOrder q hq2 hDJ f

/-- A positive primitive index is exactly the rank, not merely a
multiple of it. -/
theorem pell_rank_eq_of_primitive (f : Pell.Solution₁ D) {d q : ℕ}
    (h : IndexBounds.UnramifiedPrimitive f d q) : pellRank f q = d := by
  obtain ⟨hdpos, hp, hq2, _, hd, he⟩ := h
  letI : Fact q.Prime := ⟨hp⟩
  have hrd := (pell_y_dvd_iff_rank_dvd q hq2 f d).mp hd
  have hrpos : 0 < pellRank f q := by
    by_contra! hr
    have h0 : pellRank f q = 0 := by omega
    rw [h0] at hrd
    simp at hrd
    omega
  have hle := Nat.le_of_dvd hdpos hrd
  have hge : d ≤ pellRank f q := by
    by_contra! hlt
    exact he _ hrpos hlt ((pell_y_dvd_iff_rank_dvd q hq2 f _).mpr (dvd_refl _))
  omega

theorem primitive_rank_dvd_half_order (f : Pell.Solution₁ D) {d q : ℕ}
    (h : IndexBounds.UnramifiedPrimitive f d q) :
    d ∣ normOneOrder D q / 2 := by
  have he := pell_rank_eq_of_primitive f h
  obtain ⟨_, hp, hq2, hD, _, _⟩ := h
  letI : Fact q.Prime := ⟨hp⟩
  rw [← he]
  exact pell_rank_dvd_half_order q hq2 hD f

/-- General divisor matching now has only the primitive-existence input;
the former local-order hypothesis has been discharged. -/
theorem divisor_capacity_matching_of_primitive (f : Pell.Solution₁ D)
    (n : ℕ) (Q : Finset ℕ) (hsmooth : IndexBounds.OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q) :
    ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 :=
  IndexBounds.divisor_capacity_matching f n Q hsmooth hprimitive
    (fun q => normOneOrder D q / 2) (fun _ _ h => primitive_rank_dvd_half_order f h)

theorem no_smooth_of_no_divisor_matching_of_primitive (f : Pell.Solution₁ D)
    (n : ℕ) (Q : Finset ℕ)
    (hprimitive : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q)
    (hno : ¬ ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2) :
    ¬ IndexBounds.OddExternalSmooth D (f^n).y Q := by
  intro hsmooth
  exact hno (divisor_capacity_matching_of_primitive f n Q hsmooth hprimitive)

/-! ## Normalized Lucas/Pell representation

Replace parameter D by x₁²−1 = D y₁², and use the unit (x₁,1).
Its y-coordinate is the normalized Lucas sequence U_n = y_n/y₁.
No division by y₁ is needed in the formal representation.
-/

def normalizedPell (f : Pell.Solution₁ D) : Pell.Solution₁ (f.x^2-1) :=
  Pell.Solution₁.mk f.x 1 (by ring)

def normalizedU (f : Pell.Solution₁ D) (n : ℕ) : ℤ :=
  (normalizedPell f ^ n).y

theorem normalized_pell_coordinates (f : Pell.Solution₁ D) (n : ℕ) :
    (f^n).x = (normalizedPell f ^ n).x ∧ (f^n).y = f.y * normalizedU f n := by
  induction n with
  | zero => simp [normalizedU]
  | succ n ih =>
    rcases ih with ⟨hx, hy⟩
    simp only [normalizedU, pow_succ f n, pow_succ (normalizedPell f) n,
      Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    change (f^n).x*f.x + D*((f^n).y*f.y) =
      (normalizedPell f ^ n).x*f.x + (f.x^2-1)*((normalizedPell f ^ n).y*1) ∧
      (f^n).x*f.y + (f^n).y*f.x =
      f.y*((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x)
    rw [hx, hy]
    unfold normalizedU
    constructor
    · linear_combination -(normalizedPell f ^ n).y * f.prop
    · ring

@[simp] theorem normalizedU_zero (f : Pell.Solution₁ D) : normalizedU f 0 = 0 := by
  simp [normalizedU]

@[simp] theorem normalizedU_one (f : Pell.Solution₁ D) : normalizedU f 1 = 1 := by
  simp [normalizedU, normalizedPell]

/-- This is exactly the Lucas recurrence for L=2x₁, M=1. -/
theorem normalizedU_recurrence (f : Pell.Solution₁ D) (n : ℕ) :
    normalizedU f (n+2) = 2*f.x*normalizedU f (n+1) - normalizedU f n := by
  unfold normalizedU
  change ((normalizedPell f ^ n * normalizedPell f) * normalizedPell f).y =
    2*f.x*(normalizedPell f ^ n * normalizedPell f).y - (normalizedPell f ^ n).y
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  change ((normalizedPell f ^ n).x*f.x +
      (f.x^2-1)*((normalizedPell f ^ n).y*1))*1 +
      ((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x)*f.x =
    2*f.x*((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x) -
      (normalizedPell f ^ n).y
  ring

/-- Transfer a primitive divisor of the normalized sequence, outside the
discriminant and 2, to an actual unramified Pell primitive divisor. -/
theorem unramified_primitive_of_normalized (f : Pell.Solution₁ D)
    (d q : ℕ) (hdpos : 0 < d) (hp : q.Prime) (hq2 : q ≠ 2)
    (hΔ : ¬ ((q : ℤ) ∣ f.x^2-1))
    (hd : (q : ℤ) ∣ normalizedU f d)
    (he : ∀ n : ℕ, 0 < n → n < d → ¬ ((q : ℤ) ∣ normalizedU f n)) :
    IndexBounds.UnramifiedPrimitive f d q := by
  have heq : f.x^2-1 = D*f.y^2 := by linarith only [f.prop]
  have hD : ¬ ((q : ℤ) ∣ D) := by
    intro h
    apply hΔ
    rw [heq]
    exact dvd_mul_of_dvd_left h _
  have hy : ¬ ((q : ℤ) ∣ f.y) := by
    intro h
    apply hΔ
    rw [heq, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
  refine ⟨hdpos, hp, hq2, hD, ?_, ?_⟩
  · rw [(normalized_pell_coordinates f d).2]
    exact dvd_mul_of_dvd_right hd _
  · intro n hn hnd hq
    rw [(normalized_pell_coordinates f n).2] at hq
    letI : Fact q.Prime := ⟨hp⟩
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq
    push_cast at hzero
    have hy0 : (f.y : ZMod q) ≠ 0 :=
      fun hz => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    exact he n hn hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hzero).resolve_left hy0))

#print axioms dvd_y_of_reducePell_pow_two_eq_one
#print axioms pell_y_dvd_iff_rank_dvd
#print axioms pell_rank_dvd_half_order
#print axioms pell_rank_eq_of_primitive
#print axioms primitive_rank_dvd_half_order
#print axioms divisor_capacity_matching_of_primitive
#print axioms no_smooth_of_no_divisor_matching_of_primitive
#print axioms normalized_pell_coordinates
#print axioms normalizedU_recurrence
#print axioms unramified_primitive_of_normalized

/-! ## Ramified primes in the normalized sequence -/

theorem normalizedV_succ (f : Pell.Solution₁ D) (n : ℕ) :
    (normalizedPell f ^ (n+1)).x =
      (normalizedPell f ^ n).x*f.x + (f.x^2-1)*normalizedU f n := by
  rw [pow_succ (normalizedPell f) n, Pell.Solution₁.x_mul]
  change (normalizedPell f ^ n).x*f.x + (f.x^2-1)*((normalizedPell f ^ n).y*1) = _
  simp [normalizedU]

theorem normalizedU_succ (f : Pell.Solution₁ D) (n : ℕ) :
    normalizedU f (n+1) = (normalizedPell f ^ n).x + normalizedU f n*f.x := by
  unfold normalizedU
  rw [pow_succ (normalizedPell f) n, Pell.Solution₁.y_mul]
  change (normalizedPell f ^ n).x*1 + (normalizedPell f ^ n).y*f.x = _
  simp

/-- When q divides the discriminant factor x₁²−1, the normalized
coordinates reduce to x₁^n and n*x₁^(n−1). The scaled latter identity
avoids subtracting one from the exponent at zero. -/
theorem normalized_ramified_coordinates (f : Pell.Solution₁ D)
    (q : ℕ) (hΔ : (q : ℤ) ∣ f.x^2-1) (n : ℕ) :
    ((normalizedPell f ^ n).x : ZMod q) = (f.x : ZMod q)^n ∧
    (f.x : ZMod q)*(normalizedU f n : ZMod q) =
      (n : ZMod q)*(f.x : ZMod q)^n := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hΔ
  push_cast at hzero
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [normalizedV_succ]
      push_cast
      rw [hzero, zero_mul, add_zero, ih.1, pow_succ]
    · rw [normalizedU_succ]
      push_cast
      rw [ih.1, pow_succ]
      linear_combination (f.x : ZMod q)*ih.2

/-- At an odd or even ramified prime of the normalized discriminant, its
first positive occurrence is precisely its prime index. -/
theorem normalized_ramified_dvd_iff (f : Pell.Solution₁ D)
    (q : ℕ) [Fact q.Prime] (hΔ : (q : ℤ) ∣ f.x^2-1) (n : ℕ) :
    (q : ℤ) ∣ normalizedU f n ↔ q ∣ n := by
  have he := (normalized_ramified_coordinates f q hΔ n).2
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hΔ
  push_cast at hzero
  have hxne : (f.x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz] at hzero
    norm_num at hzero
  constructor
  · intro h
    have hy0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [hy0, mul_zero] at he
    exact (ZMod.natCast_eq_zero_iff n q).mp
      ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hxne))
  · intro h
    have hn0 := (ZMod.natCast_eq_zero_iff n q).mpr h
    rw [hn0, zero_mul] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp he).resolve_left hxne)

theorem normalized_ramified_primitive_index (f : Pell.Solution₁ D)
    (d q : ℕ) [Fact q.Prime] (hdpos : 0 < d) (hΔ : (q : ℤ) ∣ f.x^2-1)
    (hd : (q : ℤ) ∣ normalizedU f d)
    (he : ∀ n : ℕ, 0 < n → n < d → ¬ ((q : ℤ) ∣ normalizedU f n)) :
    d = q := by
  have hqd := (normalized_ramified_dvd_iff f q hΔ d).mp hd
  have hle := Nat.le_of_dvd hdpos hqd
  have hge : d ≤ q := by
    by_contra! hlt
    exact he q (Fact.out : q.Prime).pos hlt
      ((normalized_ramified_dvd_iff f q hΔ q).mpr (dvd_refl _))
  omega

/-- A division-free truncated binomial expansion when the discriminant
factor delta is square-zero in the target ring. The common multiplier
6*x^3 avoids factorial denominators and negative exponents. -/
theorem normalized_square_zero_expansion {R : Type*} [CommRing R]
    (f : Pell.Solution₁ D) (x δ : R) (hx : x = (f.x : R)) (hδ : δ = x^2-1)
    (hnil : δ^2 = 0) (n : ℕ) :
    6*x^3*((normalizedPell f ^ n).x : R) =
      (6*x^3+3*(n : R)*((n : R)-1)*δ*x)*x^n ∧
    6*x^3*(normalizedU f n : R) =
      (6*(n : R)*x^2+(n : R)*((n : R)-1)*((n : R)-2)*δ)*x^n := by
  have hv (m : ℕ) :
      ((normalizedPell f ^ (m+1)).x : R) =
        ((normalizedPell f ^ m).x : R)*x+δ*(normalizedU f m : R) := by
    rw [normalizedV_succ]
    push_cast
    rw [← hx, ← hδ]
  have hu (m : ℕ) :
      (normalizedU f (m+1) : R) =
        ((normalizedPell f ^ m).x : R)+(normalizedU f m : R)*x := by
    rw [normalizedU_succ]
    push_cast
    rw [← hx]
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [hv, pow_succ x n]
      push_cast
      linear_combination x*ih.1 + δ*ih.2 +
        (n : R)*((n : R)-1)*((n : R)-2)*x^n*hnil
    · rw [hu, pow_succ x n]
      push_cast
      linear_combination ih.1 + x*ih.2

private theorem nat_cast_nonzero_of_lt (q n : ℕ) [Fact q.Prime]
    (hn : 0 < n) (hlt : n < q) : (n : ZMod q) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff n q).mp h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)

/-- At a ramified prime q >= 5, the normalized U_q has exactly one factor
of q. This is the discriminant-prime repair needed in the use of the
ordinary Carmichael theorem. -/
theorem normalized_ramified_prime_not_square_dvd (f : Pell.Solution₁ D)
    (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (hΔ : (q : ℤ) ∣ f.x^2-1) :
    ¬ (((q*q : ℕ) : ℤ) ∣ normalizedU f q) := by
  intro hbad
  let x : ZMod (q*q) := f.x
  let δ : ZMod (q*q) := x^2-1
  have hδ2 : ((q*q : ℕ) : ℤ) ∣ (f.x^2-1)^2 := by
    obtain ⟨b, hb⟩ := hΔ
    refine ⟨b^2, ?_⟩
    push_cast
    rw [hb]
    ring
  have hnil : δ^2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hδ2
    push_cast at h
    exact h
  have he := (normalized_square_zero_expansion f x δ rfl rfl hnil q).2
  have hy0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbad
  rw [hy0, mul_zero] at he
  let A : ℤ := (6*f.x^2+((q : ℤ)-1)*((q : ℤ)-2)*(f.x^2-1))*f.x^q
  have hA0 : (((q : ℤ)*A : ℤ) : ZMod (q*q)) = 0 := by
    dsimp [A]
    push_cast
    dsimp [x, δ] at he
    linear_combination -he
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA0
  have hqA : (q : ℤ) ∣ A := by
    obtain ⟨b, hb⟩ := hdvd
    refine ⟨b, ?_⟩
    apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast (Fact.out : q.Prime).ne_zero)
    push_cast at hb
    linear_combination hb
  have hΔ0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hΔ
  push_cast at hΔ0
  have hxne : (f.x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz] at hΔ0
    norm_num at hΔ0
  have hA := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqA
  dsimp [A] at hA
  push_cast at hA
  simp only [hΔ0, mul_zero, add_zero] at hA
  have h6 : (6 : ZMod q) ≠ 0 := by
    rw [show (6 : ZMod q) = 2*3 by ring]
    exact mul_ne_zero (nat_cast_nonzero_of_lt q 2 (by decide) (by omega))
      (nat_cast_nonzero_of_lt q 3 (by decide) (by omega))
  exact (mul_ne_zero (mul_ne_zero h6 (pow_ne_zero _ hxne)) (pow_ne_zero _ hxne)) hA

#print axioms normalized_ramified_dvd_iff
#print axioms normalized_ramified_primitive_index
#print axioms normalized_square_zero_expansion
#print axioms normalized_ramified_prime_not_square_dvd

/-! ## Elementary exceptional indices -/

theorem normalizedU_two (f : Pell.Solution₁ D) : normalizedU f 2 = 2*f.x := by
  simpa using normalizedU_recurrence f 0

theorem normalizedU_three (f : Pell.Solution₁ D) : normalizedU f 3 = 4*f.x^2-1 := by
  have he := normalizedU_recurrence f 1
  norm_num [normalizedU_two] at he
  linear_combination he

theorem normalizedU_six (f : Pell.Solution₁ D) :
    normalizedU f 6 = 2*f.x*(4*f.x^2-1)*(4*f.x^2-3) := by
  have h4 : normalizedU f 4 = 8*f.x^3-4*f.x := by
    have he := normalizedU_recurrence f 2
    norm_num [normalizedU_two, normalizedU_three] at he
    linear_combination he
  have h5 : normalizedU f 5 = 16*f.x^4-12*f.x^2+1 := by
    have he := normalizedU_recurrence f 3
    norm_num [h4, normalizedU_three] at he
    linear_combination he
  have he := normalizedU_recurrence f 4
  norm_num [h4, h5] at he
  linear_combination he

private theorem exists_prime_dvd_int_of_one_lt (a : ℤ) (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ a := by
  have hto : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hne : a.toNat ≠ 1 := by
    intro h
    rw [h] at hto
    norm_num at hto
    omega
  obtain ⟨q, hp, c, hc⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨q, hp, (c : ℤ), ?_⟩
  calc
    a = (a.toNat : ℤ) := hto.symm
    _ = (q : ℤ)*(c : ℤ) := by exact_mod_cast hc

private theorem prime_not_dvd_one_int (q : ℕ) [Fact q.Prime] :
    ¬ ((q : ℤ) ∣ (1 : ℤ)) := by
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  norm_num at hz

/-- It suffices to test proper divisors of d, not every smaller index:
the first occurrence is a rank and divides every occurrence. -/
theorem unramified_primitive_of_normalized_proper_divisors (f : Pell.Solution₁ D)
    (d q : ℕ) (hdpos : 0 < d) (hp : q.Prime) (hq2 : q ≠ 2)
    (hΔ : ¬ ((q : ℤ) ∣ f.x^2-1)) (hd : (q : ℤ) ∣ normalizedU f d)
    (he : ∀ n : ℕ, 0 < n → n < d → n ∣ d → ¬ ((q : ℤ) ∣ normalizedU f n)) :
    IndexBounds.UnramifiedPrimitive f d q := by
  letI : Fact q.Prime := ⟨hp⟩
  let r := pellRank (normalizedPell f) q
  have hr : r ∣ d := (pell_y_dvd_iff_rank_dvd q hq2 (normalizedPell f) d).mp hd
  have hrpos : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz] at hr
    simp at hr
    omega
  have hrle := Nat.le_of_dvd hdpos hr
  have hre : r = d := by
    by_contra! h
    have hlt : r < d := by omega
    exact he r hrpos hlt hr
      ((pell_y_dvd_iff_rank_dvd q hq2 (normalizedPell f) r).mpr (dvd_refl _))
  apply unramified_primitive_of_normalized f d q hdpos hp hq2 hΔ hd
  intro n hn hlt hdiv
  have hrd : r ∣ n := (pell_y_dvd_iff_rank_dvd q hq2 (normalizedPell f) n).mp hdiv
  rw [hre] at hrd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn hrd)

/-- At a prime index, any odd unramified prime of the normalized sequence
is primitive (its only smaller possible positive rank is one). -/
theorem unramified_primitive_of_normalized_prime_index (f : Pell.Solution₁ D)
    (d q : ℕ) (hd : d.Prime) (hp : q.Prime) (hq2 : q ≠ 2)
    (hΔ : ¬ ((q : ℤ) ∣ f.x^2-1)) (hdiv : (q : ℤ) ∣ normalizedU f d) :
    IndexBounds.UnramifiedPrimitive f d q := by
  letI : Fact q.Prime := ⟨hp⟩
  apply unramified_primitive_of_normalized_proper_divisors f d q hd.pos hp hq2 hΔ hdiv
  intro n hn hlt hnd
  rcases (Nat.dvd_prime hd).mp hnd with h | h
  · subst n
    rw [normalizedU_one]
    exact prime_not_dvd_one_int q
  · omega

/-- Index two: an odd prime factor of x₁ is new and unramified. -/
theorem unramified_primitive_two (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) :
    ∃ q, IndexBounds.UnramifiedPrimitive f 2 q := by
  obtain ⟨q, hp, hqx⟩ := exists_prime_dvd_int_of_one_lt f.x hx
  letI : Fact q.Prime := ⟨hp⟩
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    obtain ⟨c, hc⟩ := hqx
    obtain ⟨b, hb⟩ := ho
    omega
  have hΔ : ¬ ((q : ℤ) ∣ f.x^2-1) := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqx
    have hΔ0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hΔ0
    rw [hz] at hΔ0
    norm_num at hΔ0
  refine ⟨q, unramified_primitive_of_normalized_prime_index f 2 q Nat.prime_two hp hq2 hΔ ?_⟩
  rw [normalizedU_two]
  exact dvd_mul_of_dvd_right hqx _

/-- Index three: one of 2*x₁−1, 2*x₁+1 is coprime to 3, and both exceed
one. Its prime divisor is odd and unramified. -/
theorem unramified_primitive_three (f : Pell.Solution₁ D) (hx : 1 < f.x) :
    ∃ q, IndexBounds.UnramifiedPrimitive f 3 q := by
  have hfactor : ∃ a : ℤ, 1 < a ∧ ¬ ((3 : ℤ) ∣ a) ∧ a ∣ normalizedU f 3 := by
    by_cases h : (3 : ℤ) ∣ 2*f.x-1
    · refine ⟨2*f.x+1, by omega, ?_, ?_⟩
      · intro h'
        obtain ⟨c, hc⟩ := h
        obtain ⟨b, hb⟩ := h'
        omega
      · rw [normalizedU_three]
        exact ⟨2*f.x-1, by ring⟩
    · refine ⟨2*f.x-1, by omega, h, ?_⟩
      rw [normalizedU_three]
      exact ⟨2*f.x+1, by ring⟩
  obtain ⟨a, ha, ha3, haU⟩ := hfactor
  obtain ⟨q, hp, hqa⟩ := exists_prime_dvd_int_of_one_lt a ha
  have hdiv := hqa.trans haU
  have hq3 : q ≠ 3 := by
    intro h
    subst q
    exact ha3 hqa
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    rw [normalizedU_three] at hdiv
    obtain ⟨c, hc⟩ := hdiv
    omega
  letI : Fact q.Prime := ⟨hp⟩
  have hΔ : ¬ ((q : ℤ) ∣ f.x^2-1) := by
    intro h
    have hq := (normalized_ramified_dvd_iff f q h 3).mp hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hq
    have := hp.two_le
    omega
  exact ⟨q, unramified_primitive_of_normalized_prime_index f 3 q
    (by decide) hp hq2 hΔ hdiv⟩

/-- Index six: use a prime of 4*x₁²−3 other than 3. Such a
prime exists because, if 3 divides x₁, the factor has exactly one 3;
otherwise it is coprime to 3. -/
theorem unramified_primitive_six (f : Pell.Solution₁ D) (hx : 1 < f.x) :
    ∃ q, IndexBounds.UnramifiedPrimitive f 6 q := by
  let A : ℤ := 4*f.x^2-3
  have hx2 : 2 ≤ f.x := by omega
  have hA : 3 < A := by
    dsimp [A]
    nlinarith [mul_nonneg (show 0 ≤ f.x-2 by omega) (show 0 ≤ f.x+2 by omega)]
  have hfactor : ∃ a : ℤ, 1 < a ∧ ¬ ((3 : ℤ) ∣ a) ∧ a ∣ A := by
    by_cases h : (3 : ℤ) ∣ f.x
    · obtain ⟨c, hc⟩ := h
      let a : ℤ := 12*c^2-1
      have he : A = 3*a := by dsimp [A, a]; rw [hc]; ring
      have ha : 1 < a := by rw [he] at hA; omega
      refine ⟨a, ha, ?_, ⟨3, by rw [he]; ring⟩⟩
      rintro ⟨b, hb⟩
      dsimp [a] at hb
      omega
    · refine ⟨A, by omega, ?_, dvd_refl _⟩
      intro hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      change ((4*f.x^2-3 : ℤ) : ZMod 3) = 0 at hz
      push_cast at hz
      have h4 : (4 : ZMod 3) = 1 := by decide
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h4, h3, one_mul, sub_zero, pow_two] at hz
      have hzero : (f.x : ZMod 3) = 0 := (mul_eq_zero.mp hz).elim id id
      exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
  obtain ⟨a, ha, ha3, haA⟩ := hfactor
  obtain ⟨q, hp, hqa⟩ := exists_prime_dvd_int_of_one_lt a ha
  have hqA := hqa.trans haA
  have hq3 : q ≠ 3 := by intro h; subst q; exact ha3 hqa
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    obtain ⟨c, hc⟩ := hqA
    dsimp [A] at hc
    omega
  letI : Fact q.Prime := ⟨hp⟩
  have hqgt : 3 < q := by have := hp.two_le; omega
  have h2nz : (2 : ZMod q) ≠ 0 :=
    nat_cast_nonzero_of_lt q 2 (by decide) (by omega)
  have h3nz : (3 : ZMod q) ≠ 0 :=
    nat_cast_nonzero_of_lt q 3 (by decide) hqgt
  have hA0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqA
  change ((4*f.x^2-3 : ℤ) : ZMod q) = 0 at hA0
  push_cast at hA0
  have hΔ : ¬ ((q : ℤ) ∣ f.x^2-1) := by
    intro hd
    have hΔ0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at hΔ0
    have h : (1 : ZMod q) = 0 := by linear_combination hA0-4*hΔ0
    exact one_ne_zero h
  have hdiv : (q : ℤ) ∣ normalizedU f 6 := by
    rw [normalizedU_six]
    exact dvd_mul_of_dvd_right hqA _
  refine ⟨q, unramified_primitive_of_normalized_proper_divisors f 6 q
    (by decide) hp hq2 hΔ hdiv ?_⟩
  intro n hn hlt hnd
  interval_cases n
  · rw [normalizedU_one]
    exact prime_not_dvd_one_int q
  · intro h
    rw [normalizedU_two] at h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz
    have h : (3 : ZMod q) = 0 := by
      linear_combination 2*(f.x : ZMod q)*hz-hA0
    exact h3nz h
  · intro h
    rw [normalizedU_three] at h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz
    have h : (2 : ZMod q) = 0 := by linear_combination hz-hA0
    exact h2nz h
  · norm_num at hnd
  · norm_num at hnd

#print axioms unramified_primitive_two
#print axioms unramified_primitive_three
#print axioms unramified_primitive_six

/-! ## Removing the discriminant-prime exception -/

theorem normalizedU_growth (f : Pell.Solution₁ D) (hx : 1 < f.x) (n : ℕ) :
    (n : ℤ) ≤ normalizedU f n ∧ normalizedU f n+1 ≤ normalizedU f (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n : ℤ)+1 ≤ normalizedU f (n+1) := by omega
    have hpos := mul_nonneg (show 0 ≤ 2*f.x-2 by omega)
      (show 0 ≤ normalizedU f (n+1) by omega)
    have hrec := normalizedU_recurrence f n
    constructor
    · omega
    · change normalizedU f (n+1)+1 ≤ normalizedU f (n+2)
      nlinarith only [hrec, hpos, ih.2]

theorem normalizedU_gt_index (f : Pell.Solution₁ D) (hx : 1 < f.x)
    (n : ℕ) (hn : 1 < n) : (n : ℤ) < normalizedU f n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2, by omega⟩
  have hg := normalizedU_growth f hx k
  have h1 : 1 ≤ normalizedU f (k+1) := by omega
  have hpos := mul_nonneg (show 0 ≤ 2*f.x-4 by omega)
    (show 0 ≤ normalizedU f (k+1) by omega)
  have hrec := normalizedU_recurrence f k
  push_cast
  nlinarith only [hrec, hpos, hg.1, hg.2, h1]

theorem two_dvd_normalized_discriminant (f : Pell.Solution₁ D) (ho : Odd f.x) :
    (2 : ℤ) ∣ f.x^2-1 := by
  obtain ⟨k, hk⟩ := ho
  refine ⟨2*(k^2+k), ?_⟩
  rw [hk]
  ring

/-- If a prime q>=5 is ramified in the normalized Lucas sequence,
there is nevertheless an unramified primitive divisor at the prime
index q. This uses the single ramified valuation and U_q > q. -/
theorem unramified_primitive_at_ramified_prime (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (q : ℕ) (hp : q.Prime) (hq : 5 ≤ q)
    (hΔ : (q : ℤ) ∣ f.x^2-1) : ∃ r, IndexBounds.UnramifiedPrimitive f q r := by
  letI : Fact q.Prime := ⟨hp⟩
  have hdiv := (normalized_ramified_dvd_iff f q hΔ q).mpr (dvd_refl _)
  obtain ⟨a, ha⟩ := hdiv
  have hU := normalizedU_gt_index f hx q (by omega)
  have ha_gt : 1 < a := by
    by_contra! h
    have hpos := mul_nonneg (show 0 ≤ (q : ℤ) by positivity) (show 0 ≤ 1-a by omega)
    nlinarith only [ha, hU, hpos]
  have hqna : ¬ ((q : ℤ) ∣ a) := by
    rintro ⟨b, hb⟩
    apply normalized_ramified_prime_not_square_dvd f q hq hΔ
    refine ⟨b, ?_⟩
    push_cast
    rw [ha, hb]
    ring
  obtain ⟨r, hrp, hra⟩ := exists_prime_dvd_int_of_one_lt a ha_gt
  have hrq : r ≠ q := by intro h; subst r; exact hqna hra
  have hrU : (r : ℤ) ∣ normalizedU f q := by
    rw [ha]
    exact dvd_mul_of_dvd_right hra _
  letI : Fact r.Prime := ⟨hrp⟩
  have hrΔ : ¬ ((r : ℤ) ∣ f.x^2-1) := by
    intro h
    have hd := (normalized_ramified_dvd_iff f r h q).mp hrU
    exact hrq ((Nat.prime_dvd_prime_iff_eq hrp hp).mp hd)
  have hr2 : r ≠ 2 := by
    intro h
    subst r
    exact hrΔ (two_dvd_normalized_discriminant f ho)
  exact ⟨r, unramified_primitive_of_normalized_prime_index f q r hp hrp hr2 hrΔ hrU⟩

/-- Every prime index already has an unramified primitive divisor,
without the ordinary Carmichael existence theorem. -/
theorem unramified_primitive_at_prime_index (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (d : ℕ) (hp : d.Prime) :
    ∃ r, IndexBounds.UnramifiedPrimitive f d r := by
  by_cases h2 : d = 2
  · subst d
    exact unramified_primitive_two f hx ho
  by_cases h3 : d = 3
  · subst d
    exact unramified_primitive_three f hx
  have hg : 5 ≤ d := by
    have h4 : d ≠ 4 := by intro h; subst d; exact (by decide : ¬ Nat.Prime 4) hp
    have := hp.two_le
    omega
  by_cases hΔ : (d : ℤ) ∣ f.x^2-1
  · exact unramified_primitive_at_ramified_prime f hx ho d hp hg hΔ
  · obtain ⟨r, hrp, hrU⟩ := exists_prime_dvd_int_of_one_lt (normalizedU f d)
      (by have := normalizedU_gt_index f hx d (by omega); omega)
    letI : Fact r.Prime := ⟨hrp⟩
    have hrΔ : ¬ ((r : ℤ) ∣ f.x^2-1) := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hrp hp).mp
        ((normalized_ramified_dvd_iff f r h d).mp hrU)
      subst r
      exact hΔ h
    have hr2 : r ≠ 2 := by
      intro h
      subst r
      exact hrΔ (two_dvd_normalized_discriminant f ho)
    exact ⟨r, unramified_primitive_of_normalized_prime_index f d r hp hrp hr2 hrΔ hrU⟩

#print axioms unramified_primitive_at_prime_index

/-- Ordinary primitive existence for the normalized real Lucas sequence
L=2*x₁, M=1, outside the three indices handled directly here.
This is a proposition, not an axiom or a proved Carmichael theorem. -/
def OrdinaryCarmichaelForPell (f : Pell.Solution₁ D) : Prop :=
  ∀ d : ℕ, 3 < d → d ≠ 6 →
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ normalizedU f d ∧
      ∀ n : ℕ, 0 < n → n < d → ¬ ((q : ℤ) ∣ normalizedU f n)

/-- Upgrade any ordinary primitive witness above index three to an
unramified actual Pell witness. If it is ramified, its index is the
prime itself and a different unramified prime can be selected. -/
theorem unramified_of_ordinary_normalized_primitive (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (d q : ℕ) (hdgt : 3 < d) (hp : q.Prime)
    (hd : (q : ℤ) ∣ normalizedU f d)
    (he : ∀ n : ℕ, 0 < n → n < d → ¬ ((q : ℤ) ∣ normalizedU f n)) :
    ∃ r, IndexBounds.UnramifiedPrimitive f d r := by
  by_cases hΔ : (q : ℤ) ∣ f.x^2-1
  · letI : Fact q.Prime := ⟨hp⟩
    have h := normalized_ramified_primitive_index f d q (by omega) hΔ hd he
    subst d
    have hq : 5 ≤ q := by
      have h4 : q ≠ 4 := by intro h; subst q; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    exact unramified_primitive_at_ramified_prime f hx ho q hp hq hΔ
  · have hq2 : q ≠ 2 := by
      intro h
      subst q
      exact hΔ (two_dvd_normalized_discriminant f ho)
    exact ⟨q, unramified_primitive_of_normalized f d q (by omega) hp hq2 hΔ hd he⟩

/-- The Pell-specific unramified primitive existence result, conditional
only on ordinary Carmichael existence for the indicated normalized
sequence. Indices 2, 3 and 6 are unconditional. No additional
ramification assumption is left. -/
theorem unramified_primitive_of_ordinary_carmichael (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (hordinary : OrdinaryCarmichaelForPell f)
    (d : ℕ) (hd : 1 < d) : ∃ q, IndexBounds.UnramifiedPrimitive f d q := by
  by_cases h2 : d = 2
  · subst d
    exact unramified_primitive_two f hx ho
  by_cases h3 : d = 3
  · subst d
    exact unramified_primitive_three f hx
  by_cases h6 : d = 6
  · subst d
    exact unramified_primitive_six f hx
  obtain ⟨q, hp, hq, he⟩ := hordinary d (by omega) h6
  exact unramified_of_ordinary_normalized_primitive f hx ho d q (by omega) hp hq he

/-- The full divisor-to-prime matching input is now reduced to ordinary
Carmichael existence. This theorem does not assume the stronger
unramified version or the local rank inequality. -/
theorem divisor_capacity_matching_of_ordinary_carmichael (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (hordinary : OrdinaryCarmichaelForPell f)
    (n : ℕ) (Q : Finset ℕ) (hsmooth : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 := by
  apply divisor_capacity_matching_of_primitive f n Q hsmooth
  intro d hd
  have h := Finset.mem_erase.mp hd
  have hpos := Nat.pos_of_mem_divisors h.2
  exact unramified_primitive_of_ordinary_carmichael f hx ho hordinary d (by omega)

#print axioms normalizedU_gt_index
#print axioms unramified_primitive_at_ramified_prime
#print axioms unramified_of_ordinary_normalized_primitive
#print axioms unramified_primitive_of_ordinary_carmichael
#print axioms divisor_capacity_matching_of_ordinary_carmichael

end PrimeComplete.Track2
