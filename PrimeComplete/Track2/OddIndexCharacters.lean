module

public import PrimeComplete.Track2.LehmerNormalization

@[expose] public section

/-! # Odd original Pell indices and simultaneous fourth-power constraints

The first test uses the observed parity at an odd index. The second
uses a fixed support for a square part, with the same exponents at all
opposite-side primes. Neither test assumes a bound on the exponents.
-/

namespace PrimeComplete.Track2

open Finset
open scoped BigOperators Matrix

/-- An odd power with odd first coordinate requires odd original x.
The unit need not be fundamental. -/
theorem odd_x_of_odd_pell_index {D : ℤ} (f : Pell.Solution₁ D)
    {n : ℕ} (hn : Odd n) (hx : Odd (f^n).x) : Odd f.x := by
  by_cases h : f.x % 2 = 1
  · exact ⟨f.x / 2, by omega⟩
  have he : f.x = 2 * (f.x / 2) := by omega
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, mul_comm 2 k, pow_mul, pow_two, Pell.Solution₁.x_mul,
    Pell.Solution₁.y_mul] at hx
  obtain ⟨j, hj⟩ := hx
  have hv : (f^k).x * (f^k).y + (f^k).y * (f^k).x =
      2 * ((f^k).x * (f^k).y) := by ring
  rw [hv, he] at hj
  ring_nf at hj
  omega

/-- Coverage at an odd original index forces a zero projected signature
even when D is 3 modulo 4. No smoothness premise is needed here. -/
theorem odd_index_character_necessary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (Q : Finset ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hQ2 : ∀ q ∈ Q, q ≠ 2)
    (hd : ∀ q ∈ Q, ∀ i, q ≠ p i)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    {n : ℕ} (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) :
    ∃ w : ι → F2, w ≠ 0 ∧
      (∀ i, (∑ j, internalEntry p i j * w j) = 0) ∧
      ∀ q ∈ Q, 4 ∣ normOneOrder (primeProd univ p) q →
        (∑ j, charBit q (p j : ℤ) * w j) = 0 := by
  obtain ⟨w, hw, hi, hs⟩ :=
    fundamental_split_signature_data p hp hinj hf (odd_x_of_odd_pell_index f hn hx)
  refine ⟨w, hw, hi, ?_⟩
  intro q hq h4
  by_contra bad
  have h2 : 2 ∣ n :=
    (hs q (hQ q hq) (hQ2 q hq) (hd q hq)).2 1 n h4 bad (hc q hq)
  obtain ⟨k, hk⟩ := hn
  omega

#print axioms odd_x_of_odd_pell_index
#print axioms odd_index_character_necessary

/-- A left inverse for the combined threshold-one matrix excludes
every covered odd original index with odd first coordinate, including 1. -/
theorem no_odd_index_of_trivial_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (Q : Finset ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hd : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q 1)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    {n : ℕ} (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) : False := by
  obtain ⟨q, hq, _, _, _, force⟩ :=
    exists_forced_prime_of_odd_fundamental p Q 1 hp hinj hQ hd hker hf
      (odd_x_of_odd_pell_index f hn hx)
  have h2 : 2 ∣ n := force n (hc q hq)
  obtain ⟨k, hk⟩ := hn
  omega

#print axioms no_odd_index_of_trivial_kernel

/-- A trivial *internal* kernel forces even fundamental x. This covers
the unresolved D = 3 mod 4 case without any external-prime premise. -/
theorem even_fundamental_x_of_trivial_internal_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hker : ∀ w : ι → F2,
      (∀ i, (∑ j, internalEntry p i j * w j) = 0) → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f) :
    Even f.x := by
  by_contra he
  have ho : Odd f.x := ⟨f.x / 2, by have := Int.not_even_iff.mp he; omega⟩
  obtain ⟨w, hw, hi, _⟩ := fundamental_split_signature_data p hp hinj hf ho
  exact hw (hker w hi)

/-- At every even original index 2k yielding x = 2m+1, the successor
is the square of the first coordinate at k. -/
theorem square_successor_of_even_index {D : ℤ} (f : Pell.Solution₁ D)
    {k : ℕ} {m : ℤ} (hx : (f^(2*k)).x = 2*m + 1) :
    m + 1 = (f^k).x ^ 2 := by
  rw [mul_comm 2 k, pow_mul, pow_two, Pell.Solution₁.x_mul] at hx
  have hp := (f^k).prop
  have h : 2 * (m + 1) = 2 * (f^k).x ^ 2 := by
    linear_combination -hx - hp
  omega

/-- Even fundamental x routes every consecutive pair to the square
successor case, independently of the complement or smoothness. -/
theorem even_x_pair_square_successor {D : ℤ} (f : Pell.Solution₁ D)
    (he : Even f.x) {n : ℕ} {m : ℤ} (hx : (f^n).x = 2*m+1) :
    ∃ k : ℕ, n = 2*k ∧ m + 1 = (f^k).x ^ 2 := by
  have hn : n = 2 * (n / 2) := by
    by_contra h
    have ho : Odd n := ⟨n / 2, by omega⟩
    obtain ⟨j, hj⟩ := odd_x_of_odd_pell_index f ho ⟨m, hx⟩
    obtain ⟨i, hi⟩ := he
    omega
  refine ⟨n / 2, hn, square_successor_of_even_index f ?_⟩
  rw [← hn]
  exact hx

#print axioms even_fundamental_x_of_trivial_internal_kernel
#print axioms square_successor_of_even_index
#print axioms even_x_pair_square_successor

namespace Simultaneous

private theorem self_add_f2 (x : F2) : x + x = 0 := by
  calc
    x + x = 2 * x := by ring
    _ = 0 := by rw [show (2 : F2) = 0 by decide, zero_mul]

private theorem charBit_mul {q : ℕ} {a b : ℤ}
    (ha : jacobiSym a q ≠ 0) (hb : jacobiSym b q ≠ 0) :
    charBit q (a*b) = charBit q a + charBit q b := by
  rcases (jacobiSym.trichotomy a q).resolve_left ha with h₁ | h₁ <;>
    rcases (jacobiSym.trichotomy b q).resolve_left hb with h₂ | h₂ <;>
    simp [charBit, jacobiSym.mul_left, h₁, h₂, self_add_f2]

private theorem charBit_prod {ι : Type*} [DecidableEq ι]
    (q : ℕ) (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, jacobiSym (f i) q ≠ 0) :
    jacobiSym (∏ i ∈ s, f i) q ≠ 0 ∧
      charBit q (∏ i ∈ s, f i) = ∑ i ∈ s, charBit q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [charBit]
  | @insert i s hi ih =>
    have hn := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨by rw [jacobiSym.mul_left]; exact mul_ne_zero hn hs.1,
      (charBit_mul hn hs.1).trans (by rw [hs.2])⟩

private theorem prime_char_ne_zero {q p : ℕ} [Fact q.Prime]
    (hp : p.Prime) (hne : q ≠ p) : jacobiSym (p : ℤ) q ≠ 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  intro hz
  have hcast := (legendreSym.eq_zero_iff q (p : ℤ)).mp hz
  have hcast' : (p : ZMod q) = 0 := by simpa only [Int.cast_natCast] using hcast
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) hp).mp
    ((ZMod.natCast_eq_zero_iff p q).mp hcast'))


private theorem charBit_pow (q : ℕ) (p : ℤ) (hn : jacobiSym p q ≠ 0) (n : ℕ) :
    jacobiSym (p^n) q ≠ 0 ∧ charBit q (p^n) = charBit q p * (n : F2) := by
  induction n with
  | zero => simp [charBit]
  | succ n ih =>
    rw [pow_succ, jacobiSym.mul_left, charBit_mul ih.1 hn, ih.2]
    exact ⟨mul_ne_zero ih.1 hn, by push_cast; ring⟩

/-- The sign required of the square root when c times its square is 1.
Use c = b on the successor side and c = -a on the predecessor side. -/
def target (c : ℤ) (q : ℕ) : F2 :=
  if (c : ZMod q) ^ (q / 4) = -1 then 1 else 0

theorem fourth_power_row (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1)
    (c v : ℤ) (h : (c : ZMod q) * (v : ZMod q)^2 = 1) :
    charBit q v = target c q := by
  have hgt : 2 < q := by have := (Fact.out : q.Prime).two_le; omega
  letI : Fact (2 < q) := ⟨hgt⟩
  have he : (c : ZMod q)^(q/4) * (legendreSym q v : ZMod q) = 1 := by
    rw [legendreSym.eq_pow, show q / 2 = 2 * (q / 4) by omega, pow_mul,
      ← mul_pow, h, one_pow]
  have hn : jacobiSym v q ≠ 0 := by
    intro hz
    rw [jacobiSym.legendreSym.to_jacobiSym, hz, Int.cast_zero, mul_zero] at he
    exact zero_ne_one he
  rw [jacobiSym.legendreSym.to_jacobiSym] at he
  rcases (jacobiSym.trichotomy v q).resolve_left hn with hp | hm
  · rw [hp, Int.cast_one, mul_one] at he
    simp [charBit, target, hp, he, Ne.symm (CharP.neg_one_ne_one (ZMod q) q)]
  · rw [hm, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at he
    have ht : (c : ZMod q)^(q/4) = -1 := by rw [← he, neg_neg]
    simp [charBit, target, hm, ht]

/-- One vector of exponent parities works at every selected modulus. -/
theorem simultaneous_rows (S T : Finset ℕ) (c v : ℤ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hq : ∀ q ∈ T, q.Prime ∧ q % 4 = 1)
    (hd : ∀ q ∈ T, ∀ p ∈ S, q ≠ p)
    (hv : v = ∏ p ∈ S, (p : ℤ) ^ e p)
    (hc : ∀ q ∈ T, (c : ZMod q) * (v : ZMod q)^2 = 1) :
    ∀ q ∈ T, (∑ p ∈ S, charBit q (p : ℤ) * (e p : F2)) = target c q := by
  intro q h
  letI : Fact q.Prime := ⟨(hq q h).1⟩
  have he := fun p (hmem : p ∈ S) =>
    charBit_pow q p (prime_char_ne_zero (hp p hmem) (hd q h p hmem)) (e p)
  rw [← fourth_power_row q (hq q h).2 c v (hc q h), hv,
    (charBit_prod q S (fun p => (p : ℤ)^e p) (fun p hmem => (he p hmem).1)).2]
  exact Finset.sum_congr rfl (fun p hmem => (he p hmem).2.symm)

/-- A subset of rows adding to zero on every column but one on the
right-hand side is a certificate of infeasibility over F₂. -/
theorem no_solution_of_row_sum (S T : Finset ℕ) (c : ℤ)
    (hp : ∀ p ∈ S, p.Prime) (hq : ∀ q ∈ T, q.Prime ∧ q % 4 = 1)
    (hd : ∀ q ∈ T, ∀ p ∈ S, q ≠ p)
    (hzero : ∀ p ∈ S, (∑ q ∈ T, charBit q (p : ℤ)) = 0)
    (hone : (∑ q ∈ T, target c q) = 1)
    (v : ℤ) (e : ℕ → ℕ) (hv : v = ∏ p ∈ S, (p : ℤ)^e p)
    (hc : ∀ q ∈ T, (c : ZMod q) * (v : ZMod q)^2 = 1) : False := by
  have hr := simultaneous_rows S T c v e hp hq hd hv hc
  have bad : (1 : F2) = 0 := by
    calc
      1 = ∑ q ∈ T, target c q := hone.symm
      _ = ∑ q ∈ T, ∑ p ∈ S, charBit q (p : ℤ) * (e p : F2) :=
        Finset.sum_congr rfl (fun q h => (hr q h).symm)
      _ = ∑ p ∈ S, ∑ q ∈ T, charBit q (p : ℤ) * (e p : F2) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun p h => by rw [← Finset.sum_mul, hzero p h, zero_mul]
  exact one_ne_zero bad

#print axioms fourth_power_row
#print axioms simultaneous_rows
#print axioms no_solution_of_row_sum

/-- Use the actual factorization. The support may contain extra primes
with zero exponent, so the caller can supply the whole assigned side. -/
theorem supported_product (S : Finset ℕ) (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ S) :
    (v : ℤ) = ∏ p ∈ S, (p : ℤ) ^ v.factorization p := by
  have h : v = ∏ p ∈ S, p ^ v.factorization p := by
    calc
      v = ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
        (Nat.prod_factorization_pow_eq_self hv).symm
      _ = _ := Finset.prod_subset hs (by
        intro p _ hn
        have hz : v.factorization p = 0 := Finsupp.notMem_support_iff.mp hn
        rw [hz, pow_zero])
  exact_mod_cast h

private theorem cast_row {c v : ℤ} {q : ℕ} (hd : (q : ℤ) ∣ c * v^2 - 1) :
    (c : ZMod q) * (v : ZMod q)^2 = 1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- The actual split a u² + 1 = b v² yields both linear systems.
A and B are allowed prime supports for u and v. TA and TB are selected
opposite-side test primes, which need not exhaust the support. -/
theorem split_character_constraints (a b : ℤ) (u v : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hsplit : a * (u : ℤ)^2 + 1 = b * (v : ℤ)^2)
    (A B TA TB : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hsu : u.primeFactors ⊆ A) (hsv : v.primeFactors ⊆ B)
    (ha : ∀ q ∈ TA, q.Prime ∧ q % 4 = 1 ∧ (q : ℤ) ∣ a * (u : ℤ)^2)
    (hb : ∀ q ∈ TB, q.Prime ∧ q % 4 = 1 ∧ (q : ℤ) ∣ b * (v : ℤ)^2)
    (hda : ∀ q ∈ TA, ∀ p ∈ B, q ≠ p)
    (hdb : ∀ q ∈ TB, ∀ p ∈ A, q ≠ p) :
    (∀ q ∈ TA, (∑ p ∈ B, charBit q (p : ℤ) * (v.factorization p : F2)) = target b q) ∧
    (∀ q ∈ TB, (∑ p ∈ A, charBit q (p : ℤ) * (u.factorization p : F2)) = target (-a) q) := by
  constructor
  · refine simultaneous_rows B TA b v v.factorization hB
      (fun q h => ⟨(ha q h).1, (ha q h).2.1⟩) hda (supported_product B v hv hsv) ?_
    intro q h
    apply cast_row
    rw [← hsplit, add_sub_cancel_right]
    exact (ha q h).2.2
  · refine simultaneous_rows A TB (-a) u u.factorization hA
      (fun q h => ⟨(hb q h).1, (hb q h).2.1⟩) hdb (supported_product A u hu hsu) ?_
    intro q h
    apply cast_row
    rw [show -a * (u : ℤ)^2 - 1 = -(b * (v : ℤ)^2) by rw [← hsplit]; ring]
    exact dvd_neg.mpr (hb q h).2.2

#print axioms supported_product
#print axioms split_character_constraints

section Example

private def evalJ (a : ℤ) (q : ℕ) : ℤ :=
  if q.Prime then
    if (a : ZMod q) = 0 then 0
    else if (a : ZMod q) ^ (q / 2) = 1 then 1 else -1
  else jacobiSym a q

private theorem evalJ_spec (a : ℤ) (q : ℕ) : jacobiSym a q = evalJ a q := by
  unfold evalJ
  split
  next hp =>
    letI : Fact q.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    by_cases h : (a : ZMod q) = 0
    · rw [if_pos h, (legendreSym.eq_zero_iff q a).mpr h]
    rw [if_neg h]
    split
    next hs =>
      exact (legendreSym.eq_one_iff q h).mpr ((ZMod.euler_criterion q h).mpr hs)
    next hs =>
      exact (legendreSym.eq_neg_one_iff q).mpr (fun sq => hs ((ZMod.euler_criterion q h).mp sq))
  next => rfl

/-- The assignment for D = 754963433070 with successor supported on
{2,11,13,17,41} and squarefree successor part 15334 fails at 5 and 37.
This theorem concerns this support, independently of the census. -/
theorem no_successor_15334 (v : ℤ) (e : ℕ → ℕ)
    (hv : v = ∏ p ∈ ({2,11,13,17,41} : Finset ℕ), (p : ℤ)^e p)
    (h5 : (5 : ℤ) ∣ 15334 * v^2 - 1)
    (h37 : (37 : ℤ) ∣ 15334 * v^2 - 1) : False := by
  refine no_solution_of_row_sum {2,11,13,17,41} {5,37} 15334 ?_ ?_ ?_ ?_ ?_ v e hv ?_
  · decide
  · decide
  · decide
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · decide +kernel
  · intro q hq
    have h : (q : ℤ) ∣ 15334 * v^2 - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h5
      · exact h37
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz ⊢
    exact sub_eq_zero.mp hz

#print axioms no_successor_15334
theorem no_supported_successor_15334 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2,11,13,17,41} : Finset ℕ))
    (h5 : (5 : ℤ) ∣ 15334 * (v : ℤ)^2 - 1)
    (h37 : (37 : ℤ) ∣ 15334 * (v : ℤ)^2 - 1) : False :=
  no_successor_15334 v v.factorization (supported_product _ v hv hs) h5 h37

#print axioms no_supported_successor_15334
end Example

end Simultaneous
end PrimeComplete.Track2
