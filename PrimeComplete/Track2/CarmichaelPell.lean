module

public import PrimeComplete.Track2.PrimitiveDivisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section

/-!
# Prime-power matching and valuation lifting for Pell-Lucas sequences

The prime-index theorem lifts to every prime power by taking powers of the
base Pell solution. This needs no ordinary Carmichael existence hypothesis.
-/

namespace PrimeComplete.Track2

open Finset
variable {D : ℤ}

theorem positive_pell_power (f : Pell.Solution₁ D) (hx : 1 < f.x)
    (hy : 0 < f.y) (k : ℕ) (hk : 0 < k) :
    1 < (f^k).x ∧ 0 < (f^k).y := by
  have hxp := Pell.Solution₁.x_pow_pos (by omega : 0 < f.x) k
  have hyp : 0 < (f^k).y := by
    cases k with
    | zero => omega
    | succ k => exact Pell.Solution₁.y_pow_succ_pos (by omega : 0 < f.x) hy k
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hx
  have he := (f^k).prop
  have hpos := mul_pos hD (sq_pos_of_pos hyp)
  refine ⟨?_, hyp⟩
  by_contra! h
  nlinarith [mul_nonneg hxp.le (show 0 ≤ 1-(f^k).x by omega)]

/-- Apply the prime-index result to f^(p^k). The new prime has rank
dividing p^(k+1) but not p^k, hence exactly p^(k+1). -/
theorem unramified_primitive_at_prime_power (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (p k : ℕ) (hp : p.Prime) :
    ∃ q, IndexBounds.UnramifiedPrimitive f (p^(k+1)) q := by
  have hpk : 0 < p^k := pow_pos hp.pos _
  obtain ⟨hxp, _⟩ := positive_pell_power f hx hy (p^k) hpk
  have hop := IndexBounds.pell_x_pow_odd f ho (p^k)
  obtain ⟨q, _, hq, hq2, hD, hd, he⟩ :=
    unramified_primitive_at_prime_index (f^(p^k)) hxp hop p hp
  letI : Fact q.Prime := ⟨hq⟩
  rw [← pow_mul, ← pow_succ] at hd
  have hnot : ¬ ((q : ℤ) ∣ (f^(p^k)).y) := by
    simpa using he 1 (by decide) hp.one_lt
  have hr := (pell_y_dvd_iff_rank_dvd q hq2 f _).mp hd
  have hnr : ¬ pellRank f q ∣ p^k := by
    intro h
    exact hnot ((pell_y_dvd_iff_rank_dvd q hq2 f _).mpr h)
  obtain ⟨j, hj, hjr⟩ := (Nat.dvd_prime_pow hp).mp hr
  have hj' : j = k+1 := by
    by_contra! h
    apply hnr
    rw [hjr]
    exact pow_dvd_pow p (by omega)
  have hre : pellRank f q = p^(k+1) := by simpa [hj'] using hjr
  refine ⟨q, pow_pos hp.pos _, hq, hq2, hD, hd, ?_⟩
  intro e hpos hlt hdiv
  have h := (pell_y_dvd_iff_rank_dvd q hq2 f e).mp hdiv
  rw [hre] at h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos h)

/-- Finite demands can be any selected divisors, provided each has an
unramified primitive witness. The injection is certified by exact ranks. -/
theorem selected_divisor_capacity_matching (f : Pell.Solution₁ D)
    (n : ℕ) (S Q : Finset ℕ) (hS : ∀ d ∈ S, d ∣ n)
    (hsmooth : IndexBounds.OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ S, ∃ q, IndexBounds.UnramifiedPrimitive f d q) :
    ∃ g : ↥S → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 := by
  classical
  have h : ∀ d : ↥S, ∃ q : ℕ, q ∈ Q ∧ IndexBounds.UnramifiedPrimitive f d.1 q := by
    intro d
    obtain ⟨q, hq⟩ := hprimitive d.1 d.2
    refine ⟨q, ?_, hq⟩
    exact hsmooth q hq.2.1 hq.2.2.1 hq.2.2.2.1
      (hq.2.2.2.2.1.trans (IndexBounds.pell_y_dvd_of_dvd f (hS d.1 d.2)))
  choose q hQ hprim using h
  let g : ↥S → ↥Q := fun d => ⟨q d, hQ d⟩
  refine ⟨g, ?_, fun d => primitive_rank_dvd_half_order f (hprim d)⟩
  intro d e he
  have hqe : q d = q e := congrArg Subtype.val he
  apply Subtype.ext
  rw [← pell_rank_eq_of_primitive f (hprim d), ← pell_rank_eq_of_primitive f (hprim e), hqe]

/-- All prime-power divisors are admissible demands, without Carmichael. -/
def primePowerDemands (n : ℕ) : Finset ℕ := n.divisors.filter IsPrimePow

theorem prime_power_capacity_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hsmooth : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    ∃ g : ↥(primePowerDemands n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 := by
  refine selected_divisor_capacity_matching f n (primePowerDemands n) Q ?_ hsmooth ?_
  · intro d hd
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  · intro d hd
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff d).mp (Finset.mem_filter.mp hd).2
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
    exact unramified_primitive_at_prime_power f hx hy ho p j hp

theorem no_smooth_of_no_prime_power_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hno : ¬ ∃ g : ↥(primePowerDemands n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2) :
    ¬ IndexBounds.OddExternalSmooth D (f^n).y Q := by
  intro hs
  exact hno (prime_power_capacity_matching f hx hy ho n Q hs)

theorem prime_power_count_bound (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    (primePowerDemands n).card ≤ Q.card := by
  obtain ⟨g, hg, _⟩ := prime_power_capacity_matching f hx hy ho n Q hs
  simpa using Fintype.card_le_of_injective g hg

/-- Injection of each prime and each of its exponents into the demand
set. In particular the sum of the exponents is bounded by Q.card. -/
theorem omega_le_prime_power_demands (n : ℕ) :
    ArithmeticFunction.cardFactors n ≤ (primePowerDemands n).card := by
  classical
  let A := Σ p : ↥n.primeFactors, Fin (n.factorization p.1)
  let g : A → ↥(primePowerDemands n) := fun z =>
    ⟨z.1.1^(z.2.1+1), by
      have hp := Nat.prime_of_mem_primeFactors z.1.2
      have hn : n ≠ 0 := (Nat.mem_primeFactors.mp z.1.2).2.2
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨(hp.pow_dvd_iff_le_factorization hn).mpr
        (by have := z.2.2; omega), hn⟩, ?_⟩
      exact (isPrimePow_nat_iff _).mpr ⟨z.1.1, z.2.1+1, hp, by omega, rfl⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨p,k⟩ ⟨q,l⟩ h
    have he : p.1^(k.1+1) = q.1^(l.1+1) := congrArg Subtype.val h
    have hp := Nat.prime_of_mem_primeFactors p.2
    have hq := Nat.prime_of_mem_primeFactors q.2
    have hpq : p.1 = q.1 := Nat.prime_eq_prime_of_dvd_pow hp hq (by
      rw [← he, pow_succ]
      exact dvd_mul_left _ _)
    have hpeq : p = q := Subtype.ext hpq
    subst q
    have hkl : k.1+1 = l.1+1 := Nat.pow_right_injective hp.one_lt he
    have hfin : k = l := Fin.ext (by omega)
    subst l
    rfl
  have hc := Fintype.card_le_of_injective g hg
  simpa [A, Fintype.card_sigma, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, Finset.sum_attach] using hc

theorem omega_index_bound (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    ArithmeticFunction.cardFactors n ≤ Q.card :=
  (omega_le_prime_power_demands n).trans (prime_power_count_bound f hx hy ho n Q hs)

#print axioms unramified_primitive_at_prime_power
#print axioms selected_divisor_capacity_matching
#print axioms prime_power_capacity_matching
#print axioms no_smooth_of_no_prime_power_matching
#print axioms prime_power_count_bound
#print axioms omega_le_prime_power_demands
#print axioms omega_index_bound

/-! ## Valuation lifting at an already occurring prime -/

/-- Normalized Lucas multiplication identity, without quotients. -/
theorem normalizedU_mul_index (f : Pell.Solution₁ D) (m k : ℕ) :
    normalizedU f (m*k) =
      normalizedU f m * normalizedU (normalizedPell f ^ m) k := by
  have h := (normalized_pell_coordinates (normalizedPell f ^ m) k).2
  rw [← pow_mul] at h
  exact h

/-- When a prime already divides U_m, its square divides the
discriminant factor of the normalized base at m. -/
theorem square_dvd_discriminant_of_normalized_dvd (f : Pell.Solution₁ D)
    (q m : ℕ) (h : (q : ℤ) ∣ normalizedU f m) :
    ((q*q : ℕ) : ℤ) ∣ (normalizedPell f ^ m).x^2-1 := by
  have he := (normalizedPell f ^ m).prop
  obtain ⟨a, ha⟩ := h
  change (normalizedPell f ^ m).x^2 - (f.x^2-1)* (normalizedU f m)^2 = 1 at he
  refine ⟨(f.x^2-1)*a^2, ?_⟩
  push_cast
  rw [ha] at he
  linear_combination he

/-- If q² divides the discriminant, U_q has one factor of q, for
every prime q including 2 and 3. This is stronger than the generic
ramified-prime lemma because it assumes a square divides the discriminant. -/
theorem normalized_prime_single_of_square_discriminant (f : Pell.Solution₁ D)
    (q : ℕ) [Fact q.Prime] (hΔ : ((q*q : ℕ) : ℤ) ∣ f.x^2-1) :
    (q : ℤ) ∣ normalizedU f q ∧ ¬ (((q*q : ℕ) : ℤ) ∣ normalizedU f q) := by
  have hΔq : (q : ℤ) ∣ f.x^2-1 := by
    apply dvd_trans _ hΔ
    push_cast
    exact dvd_mul_right _ _
  refine ⟨(normalized_ramified_dvd_iff f q hΔq q).mpr (dvd_refl _), ?_⟩
  intro hbad
  have he := (normalized_ramified_coordinates f (q*q) hΔ q).2
  have hy0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbad
  rw [hy0, mul_zero] at he
  have hzero : (((q : ℤ)*f.x^q : ℤ) : ZMod (q*q)) = 0 := by
    push_cast
    exact he.symm
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  obtain ⟨b, hb⟩ := hdvd
  have hc : f.x^q = (q : ℤ)*b := by
    apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast (Fact.out : q.Prime).ne_zero)
    push_cast at hb
    linear_combination hb
  have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show (q : ℤ) ∣ f.x^q from ⟨b,hc⟩)
  push_cast at hx0
  have hxne : (f.x : ZMod q) ≠ 0 := by
    intro hx
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hΔq
    push_cast at hz
    rw [hx] at hz
    norm_num at hz
  exact (pow_ne_zero _ hxne) hx0

/-- Multiplicative valuation of nonzero integers. -/
theorem padicValInt_mul_of_ne_zero (q : ℕ) [Fact q.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt q (a*b) = padicValInt q a + padicValInt q b := by
  unfold padicValInt
  rw [Int.natAbs_mul, padicValNat.mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]

theorem padicValInt_eq_one_of_single (q : ℕ) [Fact q.Prime] {a : ℤ}
    (ha : a ≠ 0) (hd : (q : ℤ) ∣ a) (hs : ¬ (((q*q : ℕ) : ℤ) ∣ a)) :
    padicValInt q a = 1 := by
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have h1 : q ∣ a.natAbs := Int.ofNat_dvd_left.mp hd
  have h2 : ¬ q^2 ∣ a.natAbs := by
    intro h
    apply hs
    apply Int.ofNat_dvd_left.mpr
    simpa [pow_two] using h
  have hlow : 1 ≤ padicValNat q a.natAbs :=
    one_le_padicValNat_of_dvd hn h1
  have hhigh : ¬ 2 ≤ padicValNat q a.natAbs := by
    intro h
    exact h2 ((padicValNat_dvd_iff_le hn).mpr h)
  unfold padicValInt
  omega

/-- One LTE step at a prime already occurring in the normalized Lucas
sequence. Since the new discriminant has a square factor, this proof
works also at 2 and 3. -/
theorem normalized_lte_prime_step (f : Pell.Solution₁ D) (hx : 1 < f.x)
    (q : ℕ) [Fact q.Prime] (m : ℕ) (hm : 0 < m)
    (hd : (q : ℤ) ∣ normalizedU f m) :
    padicValInt q (normalizedU f (m*q)) = padicValInt q (normalizedU f m)+1 := by
  let a := normalizedPell f ^ m
  have hxa : 1 < a.x := (positive_pell_power (normalizedPell f) hx (by change 0 < (1 : ℤ); decide) m hm).1
  have hΔ := square_dvd_discriminant_of_normalized_dvd f q m hd
  obtain ⟨h1,h2⟩ := normalized_prime_single_of_square_discriminant a q hΔ
  have hUm : normalizedU f m ≠ 0 := by
    have h := (normalizedU_growth f hx m).1
    omega
  have hUq : normalizedU a q ≠ 0 := by
    have h := (normalizedU_growth a hxa q).1
    have := (Fact.out : q.Prime).pos
    omega
  rw [normalizedU_mul_index, padicValInt_mul_of_ne_zero q hUm hUq,
    padicValInt_eq_one_of_single q hUq h1 h2]

/-- Multiplying the index by a number coprime to an already occurring
prime leaves its valuation unchanged. -/
theorem normalized_lte_coprime_step (f : Pell.Solution₁ D) (hx : 1 < f.x)
    (q : ℕ) [Fact q.Prime] (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hd : (q : ℤ) ∣ normalizedU f m) (hc : ¬ q ∣ k) :
    padicValInt q (normalizedU f (m*k)) = padicValInt q (normalizedU f m) := by
  let a := normalizedPell f ^ m
  have hxa : 1 < a.x := (positive_pell_power (normalizedPell f) hx (by change 0 < (1 : ℤ); decide) m hm).1
  have hΔ2 := square_dvd_discriminant_of_normalized_dvd f q m hd
  have hΔq : (q : ℤ) ∣ a.x^2-1 := by
    apply dvd_trans _ hΔ2
    push_cast
    exact dvd_mul_right _ _
  have hnew : ¬ (q : ℤ) ∣ normalizedU a k := fun h =>
    hc ((normalized_ramified_dvd_iff a q hΔq k).mp h)
  have hUm : normalizedU f m ≠ 0 := by
    have h := (normalizedU_growth f hx m).1
    omega
  have hUk : normalizedU a k ≠ 0 := by
    have h := (normalizedU_growth a hxa k).1
    omega
  rw [normalizedU_mul_index, padicValInt_mul_of_ne_zero q hUm hUk]
  rw [padicValInt.eq_zero_of_not_dvd hnew, add_zero]

#print axioms normalizedU_mul_index
#print axioms square_dvd_discriminant_of_normalized_dvd
#print axioms normalized_prime_single_of_square_discriminant
#print axioms normalized_lte_prime_step
#print axioms normalized_lte_coprime_step

/-! ## Further unconditional mixed-index demands -/

/-- If p already divides d, a primitive prime at index d for the powered
base f^p has rank exactly d*p for the original base f. Thus existence
at a seed index extends along its existing prime support. -/
theorem unramified_primitive_mul_prime (f : Pell.Solution₁ D)
    (d p q : ℕ) (hp : p.Prime) (hpd : p ∣ d)
    (h : IndexBounds.UnramifiedPrimitive (f^p) d q) :
    IndexBounds.UnramifiedPrimitive f (d*p) q := by
  have hbase := pell_rank_eq_of_primitive (f^p) h
  obtain ⟨hdpos, hq, hq2, hD, hdiv, he⟩ := h
  letI : Fact q.Prime := ⟨hq⟩
  have hdp : (q : ℤ) ∣ (f^(d*p)).y := by
    rw [Nat.mul_comm d p, pow_mul]
    exact hdiv
  have hr := (pell_y_dvd_iff_rank_dvd q hq2 f _).mp hdp
  have hdR : d ∣ pellRank f q := by
    have hh : (q : ℤ) ∣ ((f^p)^(pellRank f q)).y := by
      rw [← pow_mul]
      exact (pell_y_dvd_iff_rank_dvd q hq2 f _).mpr ⟨p, by ring⟩
    have hh' := (pell_y_dvd_iff_rank_dvd q hq2 (f^p) _).mp hh
    rwa [hbase] at hh'
  obtain ⟨c, hc⟩ := hdR
  obtain ⟨t, ht⟩ := hr
  have hcp : c ∣ p := by
    refine ⟨t, ?_⟩
    apply mul_left_cancel₀ (Nat.ne_of_gt hdpos)
    calc
      d*p = pellRank f q*t := ht
      _ = d*(c*t) := by rw [hc, Nat.mul_assoc]
  have hR : pellRank f q = d*p := by
    rcases (Nat.dvd_prime hp).mp hcp with h1 | h2
    · obtain ⟨k, hk⟩ := hpd
      have hkpos : 0 < k := by
        by_contra! h
        have hz : k = 0 := by omega
        simp [hz] at hk
        omega
      have hkl : k < d := by
        have hmul := Nat.mul_le_mul_right k hp.two_le
        omega
      have hbad : (q : ℤ) ∣ ((f^p)^k).y := by
        rw [← pow_mul, ← hk]
        apply (pell_y_dvd_iff_rank_dvd q hq2 f d).mpr
        rw [hc, h1, mul_one]
      exact False.elim (he k hkpos hkl hbad)
    · simpa [h2] using hc
  refine ⟨Nat.mul_pos hdpos hp.pos, hq, hq2, hD, hdp, ?_⟩
  intro e hepos helt hed
  have hh := (pell_y_dvd_iff_rank_dvd q hq2 f e).mp hed
  rw [hR] at hh
  exact (not_le_of_gt helt) (Nat.le_of_dvd hepos hh)

/-- The explicit primitive witness at 6 extends to every 2^a*3^b
with a,b positive. No general primitive-divisor existence is used. -/
theorem unramified_primitive_at_two_three_powers (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (a b : ℕ) :
    ∃ q, IndexBounds.UnramifiedPrimitive f (2^(a+1)*3^(b+1)) q := by
  induction a generalizing f with
  | zero =>
    induction b generalizing f with
    | zero => simpa using unramified_primitive_six f hx
    | succ b ih =>
      obtain ⟨hxp, hyp⟩ := positive_pell_power f hx hy 3 (by decide)
      obtain ⟨q, hq⟩ := ih (f^3) hxp hyp
      have hd : 3 ∣ 2^(0+1)*3^(b+1) := by
        rw [pow_succ (3 : ℕ) b]
        exact ⟨2^(0+1)*3^b, by ring⟩
      have h := unramified_primitive_mul_prime f _ 3 q (by decide) hd hq
      refine ⟨q, ?_⟩
      rw [show 2^(0+1)*3^(b+1+1) = (2^(0+1)*3^(b+1))*3 by
        rw [pow_succ (3 : ℕ) (b+1)]; ring]
      exact h
  | succ a ih =>
    obtain ⟨hxp, hyp⟩ := positive_pell_power f hx hy 2 (by decide)
    obtain ⟨q, hq⟩ := ih (f^2) hxp hyp
    have hd : 2 ∣ 2^(a+1)*3^(b+1) := by
      rw [pow_succ (2 : ℕ) a]
      exact ⟨2^a*3^(b+1), by ring⟩
    have h := unramified_primitive_mul_prime f _ 2 q Nat.prime_two hd hq
    refine ⟨q, ?_⟩
    rw [show 2^(a+1+1)*3^(b+1) = (2^(a+1)*3^(b+1))*2 by
      rw [pow_succ (2 : ℕ) (a+1)]; ring]
    exact h

/-- Unconditional demand set: all prime powers and the entire positive
2-by-3 exponent grid present in n. The existential is finite, bounded by
the two valuations of n. -/
def extendedDemands (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => IsPrimePow d ∨
    ∃ a : Fin (n.factorization 2), ∃ b : Fin (n.factorization 3),
      d = 2^(a.val+1)*3^(b.val+1)

theorem extended_capacity_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    ∃ g : ↥(extendedDemands n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 := by
  refine selected_divisor_capacity_matching f n (extendedDemands n) Q ?_ hs ?_
  · intro d hd
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  · intro d hd
    rcases (Finset.mem_filter.mp hd).2 with hpow | ⟨a,b,he⟩
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hpow
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
      exact unramified_primitive_at_prime_power f hx hy ho p j hp
    · rw [he]
      exact unramified_primitive_at_two_three_powers f hx hy a.val b.val

theorem no_smooth_of_no_extended_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (Q : Finset ℕ)
    (hno : ¬ ∃ g : ↥(extendedDemands n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2) :
    ¬ IndexBounds.OddExternalSmooth D (f^n).y Q :=
  fun hs => hno (extended_capacity_matching f hx hy ho n Q hs)

#print axioms unramified_primitive_mul_prime
#print axioms unramified_primitive_at_two_three_powers
#print axioms extended_capacity_matching
#print axioms no_smooth_of_no_extended_matching



/-! ## Full valuation formula from the two local steps -/

/-- LTE for every positive multiplier, once q has appeared. The proof
uses strong induction on the multiplier, removing one factor q at a time. -/
theorem normalized_lte (f : Pell.Solution₁ D) (hx : 1 < f.x)
    (q : ℕ) [Fact q.Prime] (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hd : (q : ℤ) ∣ normalizedU f m) :
    padicValInt q (normalizedU f (m*k)) =
      padicValInt q (normalizedU f m) + padicValNat q k := by
  have hp : q.Prime := Fact.out
  have hself : padicValNat q q = 1 := padicValNat_self
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hqk : q ∣ k
    · obtain ⟨l, hl⟩ := hqk
      have hlpos : 0 < l := by
        by_contra! h
        have hz : l = 0 := by omega
        simp [hz] at hl
        omega
      have hlt : l < k := by
        have hmul := Nat.mul_le_mul_right l hp.two_le
        omega
      have hml : (q : ℤ) ∣ normalizedU f (m*l) := by
        rw [normalizedU_mul_index]
        exact dvd_mul_of_dvd_left hd _
      have hstep := normalized_lte_prime_step f hx q (m*l) (Nat.mul_pos hm hlpos) hml
      rw [show m*k = (m*l)*q by rw [hl]; ring, hstep, ih l hlt hlpos]
      rw [hl, padicValNat.mul hp.ne_zero (Nat.ne_of_gt hlpos), hself]
      omega
    · have hz : padicValNat q k = 0 := by
        change padicValInt q (k : ℤ) = 0
        exact padicValInt.eq_zero_of_not_dvd (fun h => hqk (Int.ofNat_dvd_left.mp h))
      rw [normalized_lte_coprime_step f hx q m k hm hk hd hqk, hz, add_zero]

/-- First positive occurrence for the normalized sequence. At ramified
primes it is q itself; elsewhere the Pell square-unit rank applies. -/
noncomputable def normalizedRank (f : Pell.Solution₁ D) (q : ℕ) : ℕ :=
  if (q : ℤ) ∣ f.x^2-1 then q else pellRank (normalizedPell f) q

theorem normalizedU_dvd_iff_rank (f : Pell.Solution₁ D) (ho : Odd f.x)
    (q : ℕ) [Fact q.Prime] (n : ℕ) :
    (q : ℤ) ∣ normalizedU f n ↔ normalizedRank f q ∣ n := by
  unfold normalizedRank
  split_ifs with hΔ
  · exact normalized_ramified_dvd_iff f q hΔ n
  · have hq2 : q ≠ 2 := by
      intro h
      subst q
      exact hΔ (two_dvd_normalized_discriminant f ho)
    exact pell_y_dvd_iff_rank_dvd q hq2 (normalizedPell f) n

/-- The valuation vanishes away from multiples of the rank. At multiples
of a positive rank it is its initial valuation plus the valuation of the
multiplier. This also covers 2 and ramified primes. -/
theorem normalized_valuation_formula (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (q : ℕ) [Fact q.Prime]
    (n : ℕ) (hn : 0 < n) :
    padicValInt q (normalizedU f n) =
      if normalizedRank f q ∣ n then
        padicValInt q (normalizedU f (normalizedRank f q)) +
          padicValNat q (n / normalizedRank f q)
      else 0 := by
  let r := normalizedRank f q
  change padicValInt q (normalizedU f n) = if r ∣ n then
    padicValInt q (normalizedU f r) + padicValNat q (n/r) else 0
  split_ifs with h
  · have hr : 0 < r := by
      by_contra! hnon
      have hzero : r = 0 := by omega
      simp [hzero] at h
      omega
    have hdiv : r*(n/r) = n := by
      obtain ⟨k, hk⟩ := h
      rw [hk, Nat.mul_div_cancel_left k hr]
    have hk : 0 < n/r := Nat.pos_of_ne_zero (fun he => by
      rw [he, mul_zero] at hdiv
      exact (Nat.ne_of_gt hn) hdiv.symm)
    have hd : (q : ℤ) ∣ normalizedU f r :=
      (normalizedU_dvd_iff_rank f ho q r).mpr (dvd_refl _)
    have ht := normalized_lte f hx q r (n/r) hr hk hd
    rwa [hdiv] at ht
  · exact padicValInt.eq_zero_of_not_dvd (fun hd =>
      h ((normalizedU_dvd_iff_rank f ho q n).mp hd))

#print axioms normalized_lte
#print axioms normalizedU_dvd_iff_rank
#print axioms normalized_valuation_formula



/-- Repeated prime factors need no new primitive-divisor argument.
It is enough to establish the theorem uniformly over odd positive Pell
bases for squarefree indices. This is a reduction, not an assumption
that squarefree primitive existence has already been proved. -/
theorem unramified_primitive_of_squarefree_seeds
    (hseed : ∀ (f : Pell.Solution₁ D), 1 < f.x → 0 < f.y → Odd f.x →
      ∀ d : ℕ, 1 < d → (∀ p : ℕ, p.Prime → ¬ p*p ∣ d) →
        ∃ q, IndexBounds.UnramifiedPrimitive f d q)
    (f : Pell.Solution₁ D) (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (hn : 1 < n) :
    ∃ q, IndexBounds.UnramifiedPrimitive f n q := by
  classical
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n
    · exact hseed f hx hy ho n hn hsq
    · push Not at hsq
      obtain ⟨p, hp, k, hk⟩ := hsq
      let d := p*k
      have hnd : n = d*p := by dsimp [d]; rw [hk]; ring
      have hpd : p ∣ d := ⟨k, rfl⟩
      have hdpos : 0 < d := by
        by_contra! hh
        have hz : d = 0 := by omega
        simp [hz] at hnd
        omega
      have hdgt : 1 < d := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hdpos hpd)
      have hlt : d < n := by
        have hmul := Nat.mul_le_mul_left d hp.two_le
        omega
      obtain ⟨hxp,hyp⟩ := positive_pell_power f hx hy p hp.pos
      have hop := IndexBounds.pell_x_pow_odd f ho p
      obtain ⟨q,hq⟩ := ih d hlt (f^p) hxp hyp hop hdgt
      rw [hnd]
      exact ⟨q, unramified_primitive_mul_prime f d p q hp hpd hq⟩

#print axioms unramified_primitive_of_squarefree_seeds


/-! ## Möbius inversion on squarefree indices

For squarefree n, there can be at most one occurrence of q in n/r.
This makes the Möbius transform especially simple: the two possible
contributions are the initial valuation at n=r and a single factor at
n=r*q. No cyclotomic integrality or analytic bound is assumed here.
-/

/-- The squarefree Möbius weight for a sequence with rank r and initial
valuation a. On squarefree indices no higher q-power multiplier occurs. -/
def squarefreeRankWeight (r q a n : ℕ) : ℤ :=
  (if n = r then (a : ℤ) else 0) +
    (if n = r*q then 1 else 0)

theorem squarefree_rank_weight_sum (r q a n : ℕ) [Fact q.Prime]
    (hn : 0 < n) (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) :
    (∑ d ∈ n.divisors, squarefreeRankWeight r q a d) =
      if r ∣ n then (a : ℤ) + (padicValNat q (n/r) : ℤ) else 0 := by
  classical
  have hp : q.Prime := Fact.out
  have hsum : (∑ d ∈ n.divisors, squarefreeRankWeight r q a d) =
      (if r ∣ n then (a : ℤ) else 0) + (if r*q ∣ n then 1 else 0) := by
    simp [squarefreeRankWeight, Finset.sum_add_distrib, Nat.mem_divisors, hn.ne']
  rw [hsum]
  by_cases h : r ∣ n
  · rw [if_pos h, if_pos h]
    obtain ⟨k,hk⟩ := h
    have hr : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro he
      simp [he] at hk
      omega
    have hkpos : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro he
      simp [he] at hk
      omega
    have hquot : n/r = k := by rw [hk, Nat.mul_div_cancel_left k hr]
    have he : r*q ∣ n ↔ q ∣ k := by
      rw [hk]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left hr, Nat.mul_dvd_mul_left r⟩
    rw [hquot]
    by_cases hqk : q ∣ k
    · rw [if_pos (he.mpr hqk)]
      have hsqk : ¬ q^2 ∣ k := by
        intro hbad
        apply hsq q hp
        rw [pow_two] at hbad
        exact hbad.trans ⟨r, by rw [hk]; ring⟩
      have hl := one_le_padicValNat_of_dvd hkpos.ne' hqk
      have hh : ¬ 2 ≤ padicValNat q k := by
        intro hb
        exact hsqk ((padicValNat_dvd_iff_le hkpos.ne').mpr hb)
      have hv : padicValNat q k = 1 := by omega
      simp [hv]
    · rw [if_neg (fun hh => hqk (he.mp hh)), padicValNat.eq_zero_of_not_dvd hqk]
      simp
  · have hnq : ¬ r*q ∣ n := fun hq => h ((dvd_mul_right r q).trans hq)
    simp [h, hnq]

/-- The q-adic exponent of the formal Möbius product; the antidiagonal
avoids integer division in the summation indices. -/
def normalizedMoebiusValuation (f : Pell.Solution₁ D) (q n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal,
    ArithmeticFunction.moebius x.1 * (padicValInt q (normalizedU f x.2) : ℤ)

/-- Möbius inversion of the verified valuation formula, restricted to the
downward-closed collection of squarefree indices. -/
theorem normalized_moebius_valuation_squarefree (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (q : ℕ) [Fact q.Prime]
    (n : ℕ) (hn : 0 < n) (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) :
    normalizedMoebiusValuation f q n =
      squarefreeRankWeight (normalizedRank f q) q
        (padicValInt q (normalizedU f (normalizedRank f q))) n := by
  let r := normalizedRank f q
  let a := padicValInt q (normalizedU f r)
  let S : Set ℕ := {m | ∀ p : ℕ, p.Prime → ¬ p*p ∣ m}
  have hdown : ∀ i j : ℕ, i ∣ j → j ∈ S → i ∈ S := by
    intro i j hij hj p hp hd
    exact hj p hp (hd.trans hij)
  have hsum : ∀ m > 0, m ∈ S →
      (∑ d ∈ m.divisors, squarefreeRankWeight r q a d) =
        (padicValInt q (normalizedU f m) : ℤ) := by
    intro m hm hms
    rw [squarefree_rank_weight_sum r q a m hm hms,
      normalized_valuation_formula f hx ho q m hm]
    change (if r ∣ m then (a : ℤ) + (padicValNat q (m/r) : ℤ) else 0) =
      ((if r ∣ m then a + padicValNat q (m/r) else 0 : ℕ) : ℤ)
    split_ifs <;> simp
  have ht := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on S hdown).mp hsum n hn hsq
  exact ht

/-- A normalized prime with rank equal to a positive composite index is
automatically unramified and gives a primitive prime of the actual Pell
sequence. Ramification would force the index to equal the prime. -/
theorem unramified_primitive_of_normalized_rank_composite (f : Pell.Solution₁ D)
    (ho : Odd f.x) (q : ℕ) [Fact q.Prime] (n : ℕ) (hn : 0 < n)
    (hnp : ¬ n.Prime) (hr : normalizedRank f q = n) :
    IndexBounds.UnramifiedPrimitive f n q := by
  have hΔ : ¬ ((q : ℤ) ∣ f.x^2-1) := by
    intro hd
    have hh : normalizedRank f q = q := by simp [normalizedRank, hd]
    exact hnp (by rw [← hr, hh]; exact Fact.out)
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    exact hΔ (two_dvd_normalized_discriminant f ho)
  have hd : (q : ℤ) ∣ normalizedU f n :=
    (normalizedU_dvd_iff_rank f ho q n).mpr (hr.symm ▸ dvd_refl n)
  refine unramified_primitive_of_normalized f n q hn Fact.out hq2 hΔ hd ?_
  intro e he hel hqe
  have hdiv := (normalizedU_dvd_iff_rank f ho q e).mp hqe
  rw [hr] at hdiv
  exact (not_le_of_gt hel) (Nat.le_of_dvd he hdiv)

/-- In the absence of a primitive at a squarefree composite index,
the Möbius valuation is zero or one; one requires q to divide n.
This is the local upper-bound ingredient of the Carmichael squeeze. -/
theorem normalized_moebius_valuation_nonprimitive (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (q : ℕ) [Fact q.Prime]
    (n : ℕ) (hn : 0 < n) (hnp : ¬ n.Prime)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n)
    (hno : ¬ ∃ p, IndexBounds.UnramifiedPrimitive f n p) :
    0 ≤ normalizedMoebiusValuation f q n ∧
      normalizedMoebiusValuation f q n ≤ (if q ∣ n then 1 else 0) := by
  have hr : normalizedRank f q ≠ n := by
    intro he
    exact hno ⟨q, unramified_primitive_of_normalized_rank_composite f ho q n hn hnp he⟩
  rw [normalized_moebius_valuation_squarefree f hx ho q n hn hsq,
    squarefreeRankWeight, if_neg (Ne.symm hr), zero_add]
  by_cases he : n = normalizedRank f q*q
  · have hqn : q ∣ n := ⟨normalizedRank f q, by rw [he]; ring⟩
    simp [he]
  · by_cases hh : q ∣ n <;> simp [he, hh]

#print axioms squarefree_rank_weight_sum
#print axioms normalized_moebius_valuation_squarefree
#print axioms unramified_primitive_of_normalized_rank_composite
#print axioms normalized_moebius_valuation_nonprimitive



/-! ## Integer numerator and denominator of the Möbius product -/

noncomputable def normalizedMoebiusNumerator (f : Pell.Solution₁ D) (n : ℕ) : ℕ :=
  ∏ x ∈ n.divisorsAntidiagonal,
    if ArithmeticFunction.moebius x.1 = 1 then (normalizedU f x.2).natAbs else 1

noncomputable def normalizedMoebiusDenominator (f : Pell.Solution₁ D) (n : ℕ) : ℕ :=
  ∏ x ∈ n.divisorsAntidiagonal,
    if ArithmeticFunction.moebius x.1 = -1 then (normalizedU f x.2).natAbs else 1

private theorem normalizedU_natAbs_ne_zero_of_antidiagonal (f : Pell.Solution₁ D)
    (hx : 1 < f.x) {n : ℕ} {x : ℕ × ℕ} (ha : x ∈ n.divisorsAntidiagonal) :
    (normalizedU f x.2).natAbs ≠ 0 := by
  apply Int.natAbs_ne_zero.mpr
  have hp := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
  have hg := (normalizedU_growth f hx x.2).1
  omega

private theorem normalized_moebius_factors_ne_zero (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (n : ℕ) (c : ℤ) :
    ∀ x ∈ n.divisorsAntidiagonal,
      (if ArithmeticFunction.moebius x.1 = c then (normalizedU f x.2).natAbs else 1) ≠ 0 := by
  intro x hxmem
  split_ifs
  · exact normalizedU_natAbs_ne_zero_of_antidiagonal f hx hxmem
  · decide

theorem normalized_moebius_products_ne_zero (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (n : ℕ) :
    normalizedMoebiusNumerator f n ≠ 0 ∧ normalizedMoebiusDenominator f n ≠ 0 := by
  constructor
  · exact Finset.prod_ne_zero_iff.mpr (normalized_moebius_factors_ne_zero f hx n 1)
  · exact Finset.prod_ne_zero_iff.mpr (normalized_moebius_factors_ne_zero f hx n (-1))

/-- Difference of the two integer factorization exponents equals the
Möbius valuation. This avoids assuming that a cyclotomic quotient is
already integral. -/
theorem normalized_moebius_factorization_difference (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (q : ℕ) (hq : q.Prime) (n : ℕ) :
    ((normalizedMoebiusNumerator f n).factorization q : ℤ) -
      ((normalizedMoebiusDenominator f n).factorization q : ℤ) =
        normalizedMoebiusValuation f q n := by
  unfold normalizedMoebiusNumerator normalizedMoebiusDenominator normalizedMoebiusValuation
  rw [Nat.factorization_prod_apply (normalized_moebius_factors_ne_zero f hx n 1),
      Nat.factorization_prod_apply (normalized_moebius_factors_ne_zero f hx n (-1))]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hxmem
  rcases ArithmeticFunction.moebius_eq_or x.1 with h | h | h <;>
    simp [h, Nat.factorization_def _ hq, padicValInt]

/-- Upper half of the squarefree Carmichael squeeze. Without a primitive
prime at n, the numerator divides n times the denominator. No integrality
of the Möbius quotient needs to be established in advance. -/
theorem normalized_moebius_upper_of_no_primitive (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) (hn : 0 < n) (hnp : ¬ n.Prime)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n)
    (hno : ¬ ∃ p, IndexBounds.UnramifiedPrimitive f n p) :
    normalizedMoebiusNumerator f n ∣ n * normalizedMoebiusDenominator f n := by
  obtain ⟨hN,hD⟩ := normalized_moebius_products_ne_zero f hx n
  apply (Nat.factorization_prime_le_iff_dvd hN (mul_ne_zero hn.ne' hD)).mp
  intro q hq
  letI : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_mul hn.ne' hD, Finsupp.add_apply]
  have hv := normalized_moebius_factorization_difference f hx q hq n
  have hlocal := (normalized_moebius_valuation_nonprimitive f hx ho q n hn hnp hsq hno).2
  have hcap : (if q ∣ n then 1 else 0 : ℤ) ≤ (n.factorization q : ℤ) := by
    by_cases h : q ∣ n
    · have hh := hq.factorization_pos_of_dvd hn.ne' h
      simp only [if_pos h]
      exact_mod_cast hh
    · simp [h]
  omega

#print axioms normalized_moebius_products_ne_zero
#print axioms normalized_moebius_factorization_difference
#print axioms normalized_moebius_upper_of_no_primitive



/-! ## Binet identity and the real cyclotomic factor -/

noncomputable def pellAlpha (f : Pell.Solution₁ D) : ℝ :=
  (f.x : ℝ) + Real.sqrt ((f.x : ℝ)^2-1)

noncomputable def pellBeta (f : Pell.Solution₁ D) : ℝ :=
  (f.x : ℝ) - Real.sqrt ((f.x : ℝ)^2-1)

theorem odd_pell_roots (f : Pell.Solution₁ D) (hx : 1 < f.x) (ho : Odd f.x) :
    5 < pellAlpha f ∧ pellAlpha f * pellBeta f = 1 ∧
      pellAlpha f + pellBeta f = 2*(f.x : ℝ) := by
  have hx3i : 3 ≤ f.x := by
    obtain ⟨k,hk⟩ := ho
    omega
  have hx3 : (3 : ℝ) ≤ (f.x : ℝ) := by exact_mod_cast hx3i
  have hxb : 9 ≤ (f.x : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (f.x : ℝ)-3 by linarith)
      (show 0 ≤ (f.x : ℝ)+3 by linarith)]
  have hnon : 0 ≤ (f.x : ℝ)^2-1 := by linarith
  have hs := Real.sq_sqrt hnon
  have hsg : 2 < Real.sqrt ((f.x : ℝ)^2-1) := by
    by_contra! h
    have hs0 := Real.sqrt_nonneg ((f.x : ℝ)^2-1)
    nlinarith [mul_nonneg (show 0 ≤ 2-Real.sqrt ((f.x : ℝ)^2-1) by linarith)
      (show 0 ≤ 2+Real.sqrt ((f.x : ℝ)^2-1) by linarith)]
  unfold pellAlpha pellBeta
  exact ⟨by linarith, by nlinarith [hs], by ring⟩

/-- Binet identity obtained directly from the verified normalized Lucas
recurrence, without division or a choice of a square root in the proof. -/
theorem normalized_binet_mul (f : Pell.Solution₁ D) (a b : ℝ)
    (hab : a*b = 1) (hs : a+b = 2*(f.x : ℝ)) (n : ℕ) :
    (normalizedU f n : ℝ)*(a-b) = a^n-b^n := by
  have hrec (k : ℕ) : a^(k+2)-b^(k+2) =
      2*(f.x : ℝ)*(a^(k+1)-b^(k+1))-(a^k-b^k) := by
    rw [← hs, pow_succ a (k+1), pow_succ b (k+1), pow_succ a k, pow_succ b k]
    linear_combination (b^k-a^k)*hab
  have hu (k : ℕ) : (normalizedU f (k+2) : ℝ) =
      2*(f.x : ℝ)*(normalizedU f (k+1) : ℝ)-(normalizedU f k : ℝ) := by
    exact_mod_cast normalizedU_recurrence f k
  have hboth (k : ℕ) :
      (normalizedU f k : ℝ)*(a-b)=a^k-b^k ∧
        (normalizedU f (k+1) : ℝ)*(a-b)=a^(k+1)-b^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (normalizedU f (k+2) : ℝ)*(a-b)=a^(k+2)-b^(k+2)
      rw [hu]
      calc
        (2*(f.x : ℝ)*(normalizedU f (k+1) : ℝ)-(normalizedU f k : ℝ))*(a-b) =
            2*(f.x : ℝ)*((normalizedU f (k+1) : ℝ)*(a-b)) -
              (normalizedU f k : ℝ)*(a-b) := by ring
        _ = a^(k+2)-b^(k+2) := by rw [ih.1, ih.2, ← hrec]
  exact (hboth n).1

theorem normalized_binet_alpha (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) :
    (normalizedU f n : ℝ)*((pellAlpha f^2-1)/pellAlpha f) =
      (pellAlpha f^(2*n)-1)/pellAlpha f^n := by
  obtain ⟨ha,hab,hs⟩ := odd_pell_roots f hx ho
  have ha0 : 0 < pellAlpha f := by linarith
  have hb : pellBeta f = (pellAlpha f)⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt ha0)
    rw [hab, mul_inv_cancel₀ (ne_of_gt ha0)]
  have hh := normalized_binet_mul f (pellAlpha f) (pellBeta f) hab hs n
  rw [hb] at hh
  have h1 : pellAlpha f-(pellAlpha f)⁻¹ = (pellAlpha f^2-1)/pellAlpha f := by
    field_simp [ne_of_gt ha0] <;> ring
  have h2 : pellAlpha f^n-((pellAlpha f)⁻¹)^n =
      (pellAlpha f^(2*n)-1)/pellAlpha f^n := by
    rw [inv_pow, Nat.mul_comm 2 n, pow_mul, pow_two]
    field_simp [pow_ne_zero n (ne_of_gt ha0)] <;> ring
  rwa [h1,h2] at hh

/-- The d=1 factor is normalized to one, as U_1=1. For d>1 this is
the usual real cyclotomic factor divided by alpha^phi(d). -/
noncomputable def realCycloFactor (a : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then 1 else (Polynomial.cyclotomic d ℝ).eval (a^2)/a^d.totient

theorem realCycloFactor_pos (a : ℝ) (ha : 1 < a) (d : ℕ) (hd : 0 < d) :
    0 < realCycloFactor a d := by
  unfold realCycloFactor
  split_ifs with h
  · norm_num
  · have hd2 : 2 ≤ d := by omega
    have ha2 : 1 < a^2 := by nlinarith [sq_nonneg (a-1)]
    have hb := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hd2 ha2
    exact div_pos ((pow_pos (show 0 < a^2-1 by linarith) _).trans hb)
      (pow_pos (by linarith) _)

theorem normalized_cyclo_divisor_product (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) (hn : 0 < n) :
    (∏ d ∈ n.divisors, realCycloFactor (pellAlpha f) d) = (normalizedU f n : ℝ) := by
  let a := pellAlpha f
  have ha : 5 < a := (odd_pell_roots f hx ho).1
  have ha0 : 0 < a := by linarith
  let c (d : ℕ) : ℝ := (Polynomial.cyclotomic d ℝ).eval (a^2)/a^d.totient
  have hc1 : c 1 = (a^2-1)/a := by simp [c, Polynomial.cyclotomic_one]
  have hc1pos : 0 < c 1 := by
    rw [hc1]
    exact div_pos (by nlinarith [sq_nonneg (a-1)]) ha0
  have hpoly : (∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℝ).eval (a^2)) =
      a^(2*n)-1 := by
    rw [← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℝ]
    simp [pow_mul]
  have hprod : (∏ d ∈ n.divisors, c d) = (a^(2*n)-1)/a^n := by
    simp only [c, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, hpoly]
  have hadj : (∏ d ∈ n.divisors, if d = 1 then c 1 else 1) = c 1 := by
    simp [Nat.mem_divisors, hn.ne']
  have hfactor : (∏ d ∈ n.divisors, realCycloFactor a d)*c 1 =
      ∏ d ∈ n.divisors, c d := by
    rw [← hadj, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro d hd
    by_cases he : d = 1 <;> simp [realCycloFactor, c, he]
  change (∏ d ∈ n.divisors, realCycloFactor a d) = _
  apply mul_right_cancel₀ (ne_of_gt hc1pos)
  calc
    (∏ d ∈ n.divisors, realCycloFactor a d)*c 1 = ∏ d ∈ n.divisors, c d := hfactor
    _ = (a^(2*n)-1)/a^n := hprod
    _ = (normalizedU f n : ℝ)*c 1 := by
      rw [hc1]
      exact (normalized_binet_alpha f hx ho n).symm

/-- The ratio of positive integer products equals the real cyclotomic
factor. Möbius inversion is applied over the reals, never assuming
integrality of this quotient. -/
theorem normalized_moebius_ratio_eq_cyclo (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) (hn : 0 < n) :
    (normalizedMoebiusNumerator f n : ℝ)/(normalizedMoebiusDenominator f n : ℝ) =
      realCycloFactor (pellAlpha f) n := by
  have ha : 1 < pellAlpha f := by have := (odd_pell_roots f hx ho).1; linarith
  have hU (d : ℕ) (hd : 0 < d) : (normalizedU f d : ℝ) ≠ 0 := by
    have hg := (normalizedU_growth f hx d).1
    have hpos : 0 < normalizedU f d := by omega
    exact ne_of_gt (by exact_mod_cast hpos)
  have hh := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
      (f := realCycloFactor (pellAlpha f)) (g := fun d => (normalizedU f d : ℝ))
      (fun d hd => ne_of_gt (realCycloFactor_pos _ ha d hd)) hU).mp
      (fun d hd => normalized_cyclo_divisor_product f hx ho d hd) n hn
  rw [← hh]
  unfold normalizedMoebiusNumerator normalizedMoebiusDenominator
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro x hxmem
  have hg := (normalizedU_growth f hx x.2).1
  have hU0 : 0 ≤ normalizedU f x.2 := by omega
  have hcast : ((normalizedU f x.2).natAbs : ℝ) = (normalizedU f x.2 : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ))
      (Int.natAbs_of_nonneg hU0)
  rcases ArithmeticFunction.moebius_eq_or x.1 with h | h | h <;>
    simp [h,hcast,one_div]

#print axioms odd_pell_roots
#print axioms normalized_binet_mul
#print axioms normalized_binet_alpha
#print axioms normalized_cyclo_divisor_product
#print axioms normalized_moebius_ratio_eq_cyclo



/-! ## Elementary size comparison and completion of the squeeze -/

private theorem squarefree_odd_le_totient_sq (n : ℕ) (hn : 0 < n)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) (hodd : ¬ 2 ∣ n) :
    n ≤ n.totient^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simp
    · obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h1
      have hkp : k ∣ n := ⟨p, by rw [hk]; ring⟩
      have hkpos : 0 < k := Nat.pos_of_ne_zero (fun he => by
        simp [he] at hk
        omega)
      have hlt : k < n := by
        have hmul := Nat.mul_le_mul_right k hp.two_le
        omega
      have hsqk : ∀ q : ℕ, q.Prime → ¬ q*q ∣ k :=
        fun q hq hd => hsq q hq (hd.trans hkp)
      have hkodd : ¬ 2 ∣ k := fun hd => hodd (hd.trans hkp)
      have hnot : ¬ p ∣ k := by
        rintro ⟨v,hv⟩
        exact hsq p hp ⟨v, by rw [hk,hv]; ring⟩
      have hp3 : 3 ≤ p := by
        by_contra! hh
        have hp2 : p = 2 := by have := hp.two_le; omega
        exact hodd (hp2 ▸ (show p ∣ n from ⟨k,hk⟩))
      have hp_le : p ≤ (p-1)^2 := by
        have hh := Nat.mul_le_mul_right (p-1) (show 2 ≤ p-1 by omega)
        rw [pow_two]
        omega
      have hk_le := ih k hlt hkpos hsqk hkodd
      have hphi : n.totient = (p-1)*k.totient := by
        rw [hk, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
      calc
        n = p*k := hk
        _ ≤ p*k.totient^2 := Nat.mul_le_mul_left p hk_le
        _ ≤ (p-1)^2*k.totient^2 := Nat.mul_le_mul_right _ hp_le
        _ = n.totient^2 := by rw [hphi, mul_pow]

/-- For a positive squarefree integer the totient is at least sqrt(n/2).
The odd case costs no factor of two. -/
theorem squarefree_le_twice_totient_sq (n : ℕ) (hn : 0 < n)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) : n ≤ 2*n.totient^2 := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨k,hk⟩ := h2
    have hkn : k ∣ n := ⟨2, by rw [hk]; ring⟩
    have hkpos : 0 < k := by omega
    have hsqk : ∀ p : ℕ, p.Prime → ¬ p*p ∣ k :=
      fun p hp hd => hsq p hp (hd.trans hkn)
    have hkodd : ¬ 2 ∣ k := by
      rintro ⟨a,ha⟩
      exact hsq 2 Nat.prime_two ⟨a, by rw [hk,ha]; ring⟩
    have hphi : n.totient = k.totient := by
      rw [hk, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hkodd]
      simp
    rw [hphi,hk]
    exact Nat.mul_le_mul_left 2 (squarefree_odd_le_totient_sq k hkpos hsqk hkodd)
  · have h := squarefree_odd_le_totient_sq n hn hsq h2
    omega

theorem twice_sq_lt_four_pow (k : ℕ) (hk : 0 < k) : 2*k^2 < 4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      decide
    · have hh := ih (Nat.pos_of_ne_zero h)
      have he : (k+1)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) 2
      rw [mul_pow] at he
      norm_num at he
      rw [pow_succ (4 : ℕ) k]
      omega

/-- The Mathlib real cyclotomic lower bound makes the Binet quotient
strictly larger than n at every squarefree index n>1. -/
theorem normalized_moebius_lower_squarefree (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) (hn : 1 < n)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) :
    (n : ℝ) < (normalizedMoebiusNumerator f n : ℝ)/(normalizedMoebiusDenominator f n : ℝ) := by
  have hn0 : 0 < n := by omega
  rw [normalized_moebius_ratio_eq_cyclo f hx ho n hn0,
    realCycloFactor, if_neg (by omega : n ≠ 1)]
  let a := pellAlpha f
  have ha : 5 < a := (odd_pell_roots f hx ho).1
  have ha0 : 0 < a := by linarith
  have ha2 : 1 < a^2 := by nlinarith [sq_nonneg (a-1)]
  have hbase : 4*a ≤ a^2-1 := by nlinarith [sq_nonneg (a-5)]
  have hpow : (4*a)^n.totient ≤ (a^2-1)^n.totient :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hcyclo := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval
    (n := n) (q := a^2) (by omega) ha2
  have hlower : (4 : ℝ)^n.totient < (Polynomial.cyclotomic n ℝ).eval (a^2)/a^n.totient := by
    apply (lt_div_iff₀ (pow_pos ha0 _)).mpr
    rw [← mul_pow]
    exact hpow.trans_lt hcyclo
  have hN := squarefree_le_twice_totient_sq n hn0 hsq
  have ht := twice_sq_lt_four_pow n.totient (Nat.totient_pos.mpr hn0)
  have hlt : n < 4^n.totient := hN.trans_lt ht
  exact (show (n : ℝ) < (4 : ℝ)^n.totient by exact_mod_cast hlt).trans hlower

/-- All squarefree seeds, including the composite ones, have an
unramified primitive divisor. The contradiction compares the verified
integer divisibility upper bound with the real cyclotomic lower bound. -/
theorem unramified_primitive_at_squarefree_index (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (ho : Odd f.x) (n : ℕ) (hn : 1 < n)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p*p ∣ n) :
    ∃ q, IndexBounds.UnramifiedPrimitive f n q := by
  by_cases hp : n.Prime
  · exact unramified_primitive_at_prime_index f hx ho n hp
  · by_contra hno
    have hd := normalized_moebius_upper_of_no_primitive f hx ho n (by omega) hp hsq hno
    obtain ⟨_,hD⟩ := normalized_moebius_products_ne_zero f hx n
    have hDpos : 0 < normalizedMoebiusDenominator f n := Nat.pos_of_ne_zero hD
    have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < n) hDpos) hd
    have hleR : (normalizedMoebiusNumerator f n : ℝ) ≤
        (n : ℝ)*(normalizedMoebiusDenominator f n : ℝ) := by exact_mod_cast hle
    have hden : 0 < (normalizedMoebiusDenominator f n : ℝ) := by exact_mod_cast hDpos
    exact (not_lt_of_ge ((div_le_iff₀ hden).mpr hleR))
      (normalized_moebius_lower_squarefree f hx ho n hn hsq)

/-- Specialized unconditional Carmichael theorem for positive Pell units
with odd first coordinate. No primitive-existence assumption remains. -/
theorem unramified_primitive_every_index (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n : ℕ) (hn : 1 < n) :
    ∃ q, IndexBounds.UnramifiedPrimitive f n q :=
  unramified_primitive_of_squarefree_seeds
    (fun g hgx _ hgo d hd hsq => unramified_primitive_at_squarefree_index g hgx hgo d hd hsq)
    f hx hy ho n hn

/-- Full divisor matching, now without an external primitive-divisor
hypothesis. The only support hypothesis is smoothness, not coverage. -/
theorem unconditional_divisor_capacity_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n : ℕ)
    (Q : Finset ℕ) (hs : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 := by
  apply divisor_capacity_matching_of_primitive f n Q hs
  intro d hd
  have hmem := Finset.mem_erase.mp hd
  have hpos := Nat.pos_of_mem_divisors hmem.2
  exact unramified_primitive_every_index f hx hy ho d (by omega)

theorem unconditional_divisor_count_bound (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n : ℕ) (hn : n ≠ 0)
    (Q : Finset ℕ) (hs : IndexBounds.OddExternalSmooth D (f^n).y Q) :
    n.divisors.card-1 ≤ Q.card := by
  apply IndexBounds.divisor_count_of_primitive f n hn Q hs
  intro d hd
  have hmem := Finset.mem_erase.mp hd
  have hpos := Nat.pos_of_mem_divisors hmem.2
  exact unramified_primitive_every_index f hx hy ho d (by omega)

/-- The Lehmer-type index bound for every smooth positive Pell power
with n>1, using the verified specialized primitive-divisor theorem. -/
theorem lehmer_index_bound (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n : ℕ) (hn : 1 < n)
    (P : ℕ) (Q : Finset ℕ) (hs : IndexBounds.OddExternalSmooth D (f^n).y Q)
    (hQ : ∀ q ∈ Q, q ≤ P) :
    n ≤ (P+1)/2 := by
  obtain ⟨q,hq⟩ := unramified_primitive_every_index f hx hy ho n hn
  have hqmem := hs q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
  have hqle := hQ q hqmem
  have hqge := hq.2.1.two_le
  have hqne : q ≠ 2 := hq.2.2.1
  have hq3 : 3 ≤ q := by omega
  have hcap : 0 < normOneOrder D q / 2 ∧ normOneOrder D q ≤ q+1 := by
    unfold normOneOrder
    rcases jacobiSym.trichotomy D q with h | h | h <;> rw [h] <;> omega
  have hle := Nat.le_of_dvd hcap.1 (primitive_rank_dvd_half_order f hq)
  omega

#print axioms squarefree_le_twice_totient_sq
#print axioms twice_sq_lt_four_pow
#print axioms normalized_moebius_lower_squarefree
#print axioms unramified_primitive_at_squarefree_index
#print axioms unramified_primitive_every_index
#print axioms unconditional_divisor_capacity_matching
#print axioms unconditional_divisor_count_bound
#print axioms lehmer_index_bound


end PrimeComplete.Track2
