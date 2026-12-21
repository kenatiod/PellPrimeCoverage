module

public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic

@[expose] public section

/-!
# Track 2: Pell index bounds and finite matching

The doubling bound is unconditional for positive Pell solutions with odd x,
given the smooth-support hypothesis. The primitive-divisor matching interface
does NOT assert Carmichael's theorem: the required primitive witnesses and
local order bound are explicit hypotheses. No global axioms are introduced.
-/

namespace PrimeComplete.Track2.IndexBounds

open Finset

/-- Every odd prime of Y outside the squarefree parameter D lies in Q.
This is weaker than prime-completeness: it is the needed smoothness input. -/
def OddExternalSmooth (D Y : ℤ) (Q : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
    (q : ℤ) ∣ Y → q ∈ Q

theorem oddExternalSmooth_of_prime_support {D Y : ℤ} {P : Finset ℕ}
    (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ Y → q ∈ P) :
    OddExternalSmooth D Y (P.filter fun q => q ≠ 2 ∧ ¬ ((q : ℤ) ∣ D)) := by
  intro q hp h2 hD hy
  exact Finset.mem_filter.mpr ⟨h q hp hy, h2, hD⟩

variable {D : ℤ}

def doubleX (a : Pell.Solution₁ D) (j : ℕ) : ℤ := (a ^ (2^j : ℕ)).x
def doubleY (a : Pell.Solution₁ D) (j : ℕ) : ℤ := (a ^ (2^j : ℕ)).y

theorem doubleX_succ (a : Pell.Solution₁ D) (j : ℕ) :
    doubleX a (j+1) = 2 * (doubleX a j)^2 - 1 := by
  unfold doubleX
  rw [pow_succ (2 : ℕ), pow_mul, pow_two, Pell.Solution₁.x_mul]
  have h := (a ^ (2^j : ℕ)).prop
  nlinarith

theorem doubleY_succ (a : Pell.Solution₁ D) (j : ℕ) :
    doubleY a (j+1) = 2 * doubleX a j * doubleY a j := by
  unfold doubleX doubleY
  rw [pow_succ (2 : ℕ), pow_mul, pow_two, Pell.Solution₁.y_mul]
  ring

private theorem doubleX_gt_one (a : Pell.Solution₁ D) (hx : 1 < a.x) (j : ℕ) :
    1 < doubleX a j := by
  induction j with
  | zero => simpa [doubleX] using hx
  | succ j ih =>
    rw [doubleX_succ]
    nlinarith [sq_nonneg (doubleX a j - 1)]

private theorem doubleX_odd (a : Pell.Solution₁ D) (hx : Odd a.x) (j : ℕ) :
    Odd (doubleX a j) := by
  cases j with
  | zero => simpa [doubleX] using hx
  | succ j =>
    rw [doubleX_succ]
    exact ⟨(doubleX a j)^2 - 1, by ring⟩

private theorem doubleX_dvd_doubleY (a : Pell.Solution₁ D) {i s : ℕ} (his : i < s) :
    doubleX a i ∣ doubleY a s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [doubleY_succ]
    by_cases h : i = s
    · subst i
      exact ⟨2 * doubleY a s, by ring⟩
    · obtain ⟨c, hc⟩ := ih (by omega)
      rw [hc]
      exact ⟨2 * doubleX a s * c, by ring⟩

private theorem doubleX_mod_succ (a : Pell.Solution₁ D) (q j : ℕ) :
    (doubleX a (j+1) : ZMod q) = 2 * (doubleX a j : ZMod q)^2 - 1 := by
  rw [doubleX_succ]
  push_cast
  rfl

/-- A prime dividing one doubling factor cannot divide any later factor. -/
theorem doubleX_later_not_dvd (a : Pell.Solution₁ D) {q i j : ℕ}
    (hq : q.Prime) (hij : i < j) (hi : (q : ℤ) ∣ doubleX a i) :
    ¬ (q : ℤ) ∣ doubleX a j := by
  letI : Fact q.Prime := ⟨hq⟩
  have hi0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (doubleX a i) q).mpr hi
  have hpm : ∀ l : ℕ, i < l →
      (doubleX a l : ZMod q) = 1 ∨ (doubleX a l : ZMod q) = -1 := by
    intro l
    induction l with
    | zero => omega
    | succ l ih =>
      intro hil
      by_cases he : i = l
      · subst l
        right
        rw [doubleX_mod_succ, hi0]
        simp
      · have hl : i < l := by omega
        left
        rw [doubleX_mod_succ]
        rcases ih hl with h | h <;> rw [h] <;> ring
  intro hj
  have hj0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (doubleX a j) q).mpr hj
  rcases hpm j hij with h | h
  · exact one_ne_zero (h.symm.trans hj0)
  · exact neg_ne_zero.mpr one_ne_zero (h.symm.trans hj0)

private theorem external_prime_of_doubleX (a : Pell.Solution₁ D)
    (hx : 1 < a.x) (ho : Odd a.x) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ ((q : ℤ) ∣ D) ∧ (q : ℤ) ∣ doubleX a j := by
  have hgt := doubleX_gt_one a hx j
  have hto : ((doubleX a j).toNat : ℤ) = doubleX a j :=
    Int.toNat_of_nonneg (by omega)
  have hne : (doubleX a j).toNat ≠ 1 := by
    intro h
    rw [h] at hto
    norm_num at hto
    omega
  obtain ⟨q, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have hd' : (q : ℤ) ∣ doubleX a j := by
    obtain ⟨c, hc⟩ := hd
    refine ⟨(c : ℤ), ?_⟩
    calc
      doubleX a j = ((doubleX a j).toNat : ℤ) := hto.symm
      _ = (q : ℤ) * (c : ℤ) := by exact_mod_cast hc
  refine ⟨q, hp, ?_, ?_, hd'⟩
  · intro hq
    subst q
    obtain ⟨c, hc⟩ := hd'
    obtain ⟨e, he⟩ := doubleX_odd a ho j
    omega
  · intro hD
    letI : Fact q.Prime := ⟨hp⟩
    have hD0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D q).mpr hD
    have hx0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (doubleX a j) q).mpr hd'
    have h := congrArg (fun z : ℤ => (z : ZMod q)) (a ^ (2^j : ℕ)).prop
    push_cast at h
    change (doubleX a j : ZMod q)^2 - (D : ZMod q) *
      (doubleY a j : ZMod q)^2 = 1 at h
    simp [hD0, hx0] at h

/-- The elementary doubling proof gives an actual injection of the s
doubling layers into the allowed odd complement primes. -/
theorem doubling_prime_assignment (a : Pell.Solution₁ D)
    (hx : 1 < a.x) (ho : Odd a.x) (s : ℕ) (Q : Finset ℕ)
    (hsmooth : OddExternalSmooth D (doubleY a s) Q) :
    ∃ f : Fin s → ↥Q, Function.Injective f ∧
      ∀ j, (f j).1.Prime ∧ (f j).1 ≠ 2 ∧ ¬ (((f j).1 : ℤ) ∣ D) ∧
        ((f j).1 : ℤ) ∣ doubleX a j.1 := by
  classical
  have h : ∀ j : Fin s, ∃ q : ℕ, q ∈ Q ∧ q.Prime ∧ q ≠ 2 ∧
      ¬ ((q : ℤ) ∣ D) ∧ (q : ℤ) ∣ doubleX a j.1 := by
    intro j
    obtain ⟨q, hp, h2, hD, hd⟩ := external_prime_of_doubleX a hx ho j.1
    exact ⟨q, hsmooth q hp h2 hD (hd.trans (doubleX_dvd_doubleY a j.2)),
      hp, h2, hD, hd⟩
  choose q hQ hp h2 hD hd using h
  let f : Fin s → ↥Q := fun j => ⟨q j, hQ j⟩
  refine ⟨f, ?_, fun j => ⟨hp j, h2 j, hD j, hd j⟩⟩
  intro i j he
  have heq : q i = q j := congrArg Subtype.val he
  apply Fin.ext
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact False.elim (doubleX_later_not_dvd a (hp i) h (hd i) (by simpa [heq] using hd j))
  · exact h
  · exact False.elim (doubleX_later_not_dvd a (hp j) h (hd j) (by simpa [← heq] using hd i))

theorem doubling_bound (a : Pell.Solution₁ D)
    (hx : 1 < a.x) (ho : Odd a.x) (s : ℕ) (Q : Finset ℕ)
    (hsmooth : OddExternalSmooth D (doubleY a s) Q) : s ≤ Q.card := by
  obtain ⟨f, hf, _⟩ := doubling_prime_assignment a hx ho s Q hsmooth
  simpa using Fintype.card_le_of_injective f hf

/-- Odd first coordinate propagates to all Pell powers. -/
theorem pell_x_pow_odd (f : Pell.Solution₁ D) (ho : Odd f.x) (n : ℕ) :
    Odd (f^n).x := by
  have hx : (f.x : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := ho
    rw [hk]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [htwo]
  have hdy : (D : ZMod 2) * (f.y : ZMod 2) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) f.prop
    push_cast at h
    have hs : ∀ u : ZMod 2, u^2 = u := by decide
    rw [hs, hs, hx, sub_eq_self] at h
    exact h
  have hpow : ( (f^n).x : ZMod 2) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Pell.Solution₁.x_mul]
      push_cast
      rw [ih, hx]
      calc
        1 * 1 + (D : ZMod 2) * (((f^n).y : ZMod 2) * (f.y : ZMod 2)) =
          1 + ((D : ZMod 2) * (f.y : ZMod 2)) * ((f^n).y : ZMod 2) := by ring
        _ = 1 := by rw [hdy, zero_mul, add_zero]
  have hc : (((f^n).x - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hpow, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((f^n).x - 1) 2).mp hc
  exact ⟨k, by omega⟩

/-- General index form: every power 2^s dividing n requires s distinct
odd complement primes, even if the rest of n is not known. -/
theorem two_power_index_bound (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n s : ℕ)
    (hn : 0 < n) (hpow : 2^s ∣ n) (Q : Finset ℕ)
    (hsmooth : OddExternalSmooth D (f^n).y Q) : s ≤ Q.card := by
  obtain ⟨k, hk⟩ := hpow
  have hkpos : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  let a := f^k
  have hxp : 0 < a.x := Pell.Solution₁.x_pow_pos (by omega : 0 < f.x) k
  have hyp : 0 < a.y := by
    cases k with
    | zero => omega
    | succ k => exact Pell.Solution₁.y_pow_succ_pos (by omega : 0 < f.x) hy k
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hx
  have hxa : 1 < a.x := by
    have hp := a.prop
    have hpos := mul_pos hD (sq_pos_of_pos hyp)
    by_contra! hn
    nlinarith [mul_nonneg hxp.le (show 0 ≤ 1-a.x by omega)]
  have hoa : Odd a.x := pell_x_pow_odd f ho k
  have he : doubleY a s = (f^n).y := by
    unfold doubleY a
    rw [← pow_mul, Nat.mul_comm k, ← hk]
  exact doubling_bound a hxa hoa s Q (he.symm ▸ hsmooth)

/-- A forced index divisor larger than the complement budget excludes the
entire branch at that (arbitrary positive) index. -/
theorem no_smooth_index_of_forced_two_power (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n s : ℕ)
    (hn : 0 < n) (Q : Finset ℕ) (hbig : Q.card < s)
    (hpow : 2^s ∣ n) : ¬ OddExternalSmooth D (f^n).y Q := by
  intro hsmooth
  exact (not_le_of_gt hbig) (two_power_index_bound f hx hy ho n s hn hpow Q hsmooth)

/-- The branch-wide count squeeze uses two different inputs: coverage
of the required complement prime q₀ forces the lower index divisor,
whereas smoothness provides the upper bound. It excludes every
prime-complete candidate when q₀ is an odd required prime outside D.
It does not assert that smooth candidates missing q₀ are excluded. -/
theorem no_prime_complete_of_forced_two_power (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (s : ℕ)
    (Q : Finset ℕ) (q₀ : ℕ) (hbig : Q.card < s)
    (hforced : ∀ n : ℕ, 0 < n → (q₀ : ℤ) ∣ (f^n).y → 2^s ∣ n) :
    ¬ ∃ n : ℕ, 0 < n ∧ (q₀ : ℤ) ∣ (f^n).y ∧
      OddExternalSmooth D (f^n).y Q := by
  rintro ⟨n, hn, hq₀, hs⟩
  exact no_smooth_index_of_forced_two_power f hx hy ho n s hn Q hbig
    (hforced n hn hq₀) hs

/-- Cyclic-group component of the local lower index constraint. A nonsquare
power of a generator has an odd exponent. The finite-field realization
of the character test must supply the hypotheses separately. -/
theorem forced_two_power_of_nonsquare {G : Type*} [Group G]
    (g e : G) (k t n : ℕ) (he : e = g^k)
    (hns : ∀ z : G, e ≠ z*z) (hord : 2^(t+1) ∣ orderOf g)
    (hp : e^(2*n) = 1) : 2^t ∣ n := by
  have hk : ¬ 2 ∣ k := by
    rintro ⟨r, hr⟩
    apply hns (g^r)
    rw [he, hr, Nat.mul_comm 2 r, pow_mul, pow_two]
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hk).pow_left (t+1)
  have h : orderOf g ∣ k*(2*n) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, ← he, hp]
  have h2 : 2^(t+1) ∣ 2*n := hc.dvd_of_dvd_mul_left (hord.trans h)
  rw [pow_succ] at h2
  obtain ⟨c, hc'⟩ := h2
  refine ⟨c, ?_⟩
  have heq : 2*n = 2*(2^t*c) := by
    calc
      2*n = (2^t*2)*c := hc'
      _ = 2*(2^t*c) := by ring
  omega

/-- Abstract form of the capacity refinement: the assignment is derived
from actual Pell factors, and the local order implication is an explicit
input, not an axiom. -/
theorem doubling_capacity_assignment (a : Pell.Solution₁ D)
    (hx : 1 < a.x) (ho : Odd a.x) (s : ℕ) (Q : Finset ℕ)
    (hsmooth : OddExternalSmooth D (doubleY a s) Q)
    (capacity : ℕ → ℕ)
    (hlocal : ∀ j q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
      (q : ℤ) ∣ doubleX a j → j+1 ≤ capacity q) :
    ∃ f : Fin s → ↥Q, Function.Injective f ∧ ∀ j, j.1+1 ≤ capacity (f j).1 := by
  obtain ⟨f, hf, h⟩ := doubling_prime_assignment a hx ho s Q hsmooth
  refine ⟨f, hf, ?_⟩
  intro j
  obtain ⟨hp, h2, hD, hd⟩ := h j
  exact hlocal j.1 (f j).1 hp h2 hD hd

/-- Branch-wide capacity squeeze. Coverage of q₀ supplies the lower
index constraint; smoothness supplies the injective assignment of
doubling factors. This elementary implication uses no primitive-divisor
theorem. It excludes prime-complete candidates, not every smooth pair. -/
theorem no_prime_complete_of_no_doubling_matching (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (s : ℕ)
    (Q : Finset ℕ) (q₀ : ℕ) (capacity : ℕ → ℕ)
    (hforced : ∀ n : ℕ, 0 < n → (q₀ : ℤ) ∣ (f^n).y → 2^s ∣ n)
    (hlocal : ∀ k : ℕ, 0 < k → ∀ j q : ℕ,
      q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
      (q : ℤ) ∣ doubleX (f^k) j → j+1 ≤ capacity q)
    (hno : ¬ ∃ g : Fin s → ↥Q, Function.Injective g ∧
      ∀ j, j.1+1 ≤ capacity (g j).1) :
    ¬ ∃ n : ℕ, 0 < n ∧ (q₀ : ℤ) ∣ (f^n).y ∧
      OddExternalSmooth D (f^n).y Q := by
  rintro ⟨n, hn, hq₀, hs⟩
  obtain ⟨k, hk⟩ := hforced n hn hq₀
  have hkpos : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  let a := f^k
  have hxp : 0 < a.x := Pell.Solution₁.x_pow_pos (by omega : 0 < f.x) k
  have hyp : 0 < a.y := by
    cases k with
    | zero => omega
    | succ k => exact Pell.Solution₁.y_pow_succ_pos (by omega : 0 < f.x) hy k
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hx
  have hxa : 1 < a.x := by
    have hp := a.prop
    have hpos := mul_pos hD (sq_pos_of_pos hyp)
    by_contra! hn
    nlinarith [mul_nonneg hxp.le (show 0 ≤ 1-a.x by omega)]
  have hoa : Odd a.x := pell_x_pow_odd f ho k
  have he : doubleY a s = (f^n).y := by
    unfold doubleY a
    rw [← pow_mul, Nat.mul_comm k, ← hk]
  exact hno (doubling_capacity_assignment a hxa hoa s Q (he.symm ▸ hs)
    capacity (hlocal k hkpos))

/-- Primitive in the *actual Pell y-sequence*, including exclusion of
ramified primes and of 2. This is precisely the witness supplied by the
unramified form of Carmichael's theorem. -/
def UnramifiedPrimitive (f : Pell.Solution₁ D) (d q : ℕ) : Prop :=
  0 < d ∧ q.Prime ∧ q ≠ 2 ∧ ¬ ((q : ℤ) ∣ D) ∧
    ((q : ℤ) ∣ (f^d).y) ∧
    ∀ e : ℕ, 0 < e → e < d → ¬ ((q : ℤ) ∣ (f^e).y)

/-- Pell y-coordinates are a divisibility sequence, elementary proof. -/
theorem pell_y_dvd_of_dvd (f : Pell.Solution₁ D) {d n : ℕ} (h : d ∣ n) :
    (f^d).y ∣ (f^n).y := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- Nontrivial divisors of n, the demand side of the matching. -/
def nontrivialDivisors (n : ℕ) : Finset ℕ := n.divisors.erase 1

private theorem nontrivialDivisors_pos {n d : ℕ} (hd : d ∈ nontrivialDivisors n) :
    1 < d := by
  have h := Finset.mem_erase.mp hd
  have hpos := Nat.pos_of_mem_divisors h.2
  omega

/-- The exact primitive-divisor assignment implied by smoothness.
Carmichael's unramified witness existence is a hypothesis, explicitly. -/
theorem divisor_prime_assignment (f : Pell.Solution₁ D) (n : ℕ) (Q : Finset ℕ)
    (hsmooth : OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ nontrivialDivisors n, ∃ q, UnramifiedPrimitive f d q) :
    ∃ g : ↥(nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, UnramifiedPrimitive f d.1 (g d).1 := by
  classical
  have h : ∀ d : ↥(nontrivialDivisors n), ∃ q : ℕ, q ∈ Q ∧ UnramifiedPrimitive f d.1 q := by
    intro d
    obtain ⟨q, hq⟩ := hprimitive d.1 d.2
    obtain ⟨hdpos, hp, h2, hD, hd, he⟩ := hq
    have hdn := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp d.2).2
    exact ⟨q, hsmooth q hp h2 hD (hd.trans (pell_y_dvd_of_dvd f hdn)), hdpos, hp, h2, hD, hd, he⟩
  choose q hQ hprim using h
  let g : ↥(nontrivialDivisors n) → ↥Q := fun d => ⟨q d, hQ d⟩
  refine ⟨g, ?_, fun d => hprim d⟩
  intro d e he
  have heq : q d = q e := congrArg Subtype.val he
  apply Subtype.ext
  rcases lt_trichotomy d.1 e.1 with hlt | h | hlt
  · exact False.elim ((hprim e).2.2.2.2.2 d.1 (by have := nontrivialDivisors_pos d.2; omega)
      hlt (by simpa [heq] using (hprim d).2.2.2.2.1))
  · exact h
  · exact False.elim ((hprim d).2.2.2.2.2 e.1 (by have := nontrivialDivisors_pos e.2; omega)
      hlt (by simpa [← heq] using (hprim e).2.2.2.2.1))

/-- The divisor-count theorem, with the external primitive existence
assumption visible in the statement. -/
theorem divisor_count_of_primitive (f : Pell.Solution₁ D) (n : ℕ) (hn : n ≠ 0)
    (Q : Finset ℕ) (hsmooth : OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ nontrivialDivisors n, ∃ q, UnramifiedPrimitive f d q) :
    n.divisors.card - 1 ≤ Q.card := by
  obtain ⟨g, hg, _⟩ := divisor_prime_assignment f n Q hsmooth hprimitive
  have hc : (nontrivialDivisors n).card ≤ Q.card := by
    simpa using Fintype.card_le_of_injective g hg
  simpa [nontrivialDivisors, Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hn)] using hc

/-- Full divisor-to-prime matching. Both the primitive-divisor input and
Lehmer's local order input are explicit. This is a verified implication,
not a new formal proof of those classical theorems. -/
theorem divisor_capacity_matching (f : Pell.Solution₁ D) (n : ℕ)
    (Q : Finset ℕ) (hsmooth : OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ nontrivialDivisors n, ∃ q, UnramifiedPrimitive f d q)
    (M : ℕ → ℕ)
    (horder : ∀ d q, UnramifiedPrimitive f d q → d ∣ M q) :
    ∃ g : ↥(nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ M (g d).1 := by
  obtain ⟨g, hg, h⟩ := divisor_prime_assignment f n Q hsmooth hprimitive
  exact ⟨g, hg, fun d => horder d.1 (g d).1 (h d)⟩

/-- If the finite graph has no matching, there is no smooth pair at n
under the two stated classical inputs. -/
theorem no_smooth_of_no_divisor_matching (f : Pell.Solution₁ D) (n : ℕ)
    (Q : Finset ℕ) (M : ℕ → ℕ)
    (hprimitive : ∀ d ∈ nontrivialDivisors n, ∃ q, UnramifiedPrimitive f d q)
    (horder : ∀ d q, UnramifiedPrimitive f d q → d ∣ M q)
    (hno : ¬ ∃ g : ↥(nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ M (g d).1) : ¬ OddExternalSmooth D (f^n).y Q := by
  intro hsmooth
  exact hno (divisor_capacity_matching f n Q hsmooth hprimitive M horder)

#print axioms two_power_index_bound
#print axioms no_smooth_index_of_forced_two_power
#print axioms no_prime_complete_of_forced_two_power
#print axioms forced_two_power_of_nonsquare
#print axioms doubling_capacity_assignment
#print axioms no_prime_complete_of_no_doubling_matching
#print axioms divisor_count_of_primitive
#print axioms no_smooth_of_no_divisor_matching

/-- A compact Hall obstruction for the nested doubling-capacity graph.
Layers k,...,s-1 can use only primes of capacity at least k+1. If their
number exceeds the number of eligible primes, no assignment exists. -/
theorem no_doubling_matching_of_capacity_shortage (s k : ℕ)
    (Q : Finset ℕ) (capacity : ℕ → ℕ)
    (hshort : (Q.filter (fun q => k+1 ≤ capacity q)).card < s-k) :
    ¬ ∃ g : Fin s → ↥Q, Function.Injective g ∧
      ∀ j, j.1+1 ≤ capacity (g j).1 := by
  rintro ⟨g, hg, hcap⟩
  let i : Fin (s-k) → Fin s := fun j => ⟨k+j.1, by have := j.2; omega⟩
  have hi : Function.Injective i := by
    intro j l he
    apply Fin.ext
    have he' := congrArg Fin.val he
    change k+j.1 = k+l.1 at he'
    omega
  let h : Fin (s-k) → ↥(Q.filter (fun q => k+1 ≤ capacity q)) :=
    fun j => ⟨(g (i j)).1, Finset.mem_filter.mpr
      ⟨(g (i j)).2, le_trans (by change k+1 ≤ k+j.1+1; omega) (hcap (i j))⟩⟩
  have hinj : Function.Injective h := by
    intro j l he
    apply hi
    apply hg
    apply Subtype.ext
    exact congrArg (fun z : ↥(Q.filter (fun q => k+1 ≤ capacity q)) => z.1) he
  have hc : s-k ≤ (Q.filter (fun q => k+1 ≤ capacity q)).card := by
    simpa using Fintype.card_le_of_injective h hinj
  omega

#print axioms no_doubling_matching_of_capacity_shortage

end PrimeComplete.Track2.IndexBounds
