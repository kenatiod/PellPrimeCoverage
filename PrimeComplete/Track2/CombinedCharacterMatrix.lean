module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Pell
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Combined quadratic-character matrix for Track 2

A full-support split of a squarefree Pell parameter yields a vector in the
kernel of a matrix over ZMod 2. Rows use odd primes both outside and inside
the squarefree parameter. An injective matrix forces the square successor,
which occurs only at even Pell indices.

This is a necessary condition for a pair, not a tail theorem.
-/

namespace PrimeComplete.Track2

open scoped BigOperators Matrix
open Finset

abbrev F2 := ZMod 2

/-- Additive Legendre symbol at prime q. At symbol zero the value is
also zero; all uses of multiplicativity below establish nonvanishing. -/
def charBit (q : ℕ) (t : ℤ) : F2 :=
  if jacobiSym t q = -1 then 1 else 0

def splitBit (z : Bool) : F2 := if z then 1 else 0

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

private theorem neg_one_char_ne_zero (q : ℕ) [Fact q.Prime] :
    jacobiSym (-1) q ≠ 0 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  intro hz
  have h := (legendreSym.eq_zero_iff q (-1)).mp hz
  simp at h

private theorem charBit_of_mul_sq_eq_one {q : ℕ} [Fact q.Prime] {a u : ℤ}
    (h : (a : ZMod q) * (u : ZMod q)^2 = 1) : charBit q a = 0 := by
  have ha : (a : ZMod q) ≠ 0 := by
    intro hz
    simp [hz] at h
  have hs : legendreSym q a = 1 :=
    legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero' ha
      (x := 1) (y := (u : ZMod q)) (by simp) (by simp [h])
  simp [charBit, ← jacobiSym.legendreSym.to_jacobiSym, hs]

private theorem charBit_neg_of_ne_zero {q : ℕ} [Fact q.Prime] {a : ℤ}
    (ha : jacobiSym a q ≠ 0) :
    charBit q (-a) = charBit q (-1) + charBit q a := by
  rw [show -a = (-1)*a by ring]
  exact charBit_mul (neg_one_char_ne_zero q) ha

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product over the set of primes whose assigned side is b. The false
side is the squarefree part of m, and the true side that of m+1. -/
def splitProd (s : Finset ι) (p : ι → ℕ) (z : ι → Bool) (b : Bool) : ℤ :=
  ∏ i ∈ s, if z i = b then (p i : ℤ) else 1

def primeProd (s : Finset ι) (p : ι → ℕ) : ℤ :=
  ∏ i ∈ s, (p i : ℤ)

private theorem splitProd_mul (s : Finset ι) (p : ι → ℕ) (z : ι → Bool) :
    splitProd s p z false * splitProd s p z true = primeProd s p := by
  unfold splitProd primeProd
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : z i <;> simp [h]

private theorem splitProd_erase (p : ι → ℕ) (z : ι → Bool) (b : Bool) (i : ι) :
    splitProd univ p z b =
      splitProd (univ.erase i) p z b * (if z i = b then (p i : ℤ) else 1) := by
  unfold splitProd
  exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

private theorem splitProd_char_ne_zero (q : ℕ) (s : Finset ι)
    (p : ι → ℕ) (z : ι → Bool) (b : Bool)
    (h : ∀ i ∈ s, jacobiSym (p i : ℤ) q ≠ 0) :
    jacobiSym (splitProd s p z b) q ≠ 0 := by
  unfold splitProd
  apply (charBit_prod q s _ ?_).1
  intro i hi
  by_cases hz : z i = b <;> simp [hz, h i hi]

private theorem splitProd_true_bit (q : ℕ) (s : Finset ι)
    (p : ι → ℕ) (z : ι → Bool)
    (h : ∀ i ∈ s, jacobiSym (p i : ℤ) q ≠ 0) :
    charBit q (splitProd s p z true) =
      ∑ i ∈ s, charBit q (p i : ℤ) * splitBit (z i) := by
  unfold splitProd
  rw [(charBit_prod q s _ (by
    intro i hi
    by_cases hz : z i = true <;> simp [hz, h i hi])).2]
  apply Finset.sum_congr rfl
  intro i _
  cases hz : z i <;> simp [hz, splitBit, charBit]

private theorem splitProd_bit_sum (q : ℕ) (s : Finset ι)
    (p : ι → ℕ) (z : ι → Bool)
    (h : ∀ i ∈ s, jacobiSym (p i : ℤ) q ≠ 0) :
    charBit q (splitProd s p z false) + charBit q (splitProd s p z true) =
      ∑ i ∈ s, charBit q (p i : ℤ) := by
  rw [← charBit_mul (splitProd_char_ne_zero q s p z false h)
    (splitProd_char_ne_zero q s p z true h), splitProd_mul]
  exact (charBit_prod q s (fun i => (p i : ℤ)) h).2

private theorem mod_eqs {q : ℕ} [Fact q.Prime] {a b u v : ℤ}
    (h : a * u^2 + 1 = b * v^2) :
    (a : ZMod q) * (u : ZMod q)^2 + 1 = (b : ZMod q) * (v : ZMod q)^2 := by
  have hc := congrArg (fun t : ℤ => (t : ZMod q)) h
  push_cast at hc
  exact hc

private theorem left_zero_bit {q : ℕ} [Fact q.Prime] {a b u v : ℤ}
    (h : a*u^2 + 1 = b*v^2)
    (hz : (a : ZMod q) * (u : ZMod q)^2 = 0) :
    charBit q b = 0 := by
  have he := mod_eqs (q := q) h
  rw [hz, zero_add] at he
  exact charBit_of_mul_sq_eq_one he.symm

private theorem right_zero_bit {q : ℕ} [Fact q.Prime] {a b u v : ℤ}
    (h : a*u^2 + 1 = b*v^2)
    (hz : (b : ZMod q) * (v : ZMod q)^2 = 0) :
    charBit q (-a) = 0 := by
  have he := mod_eqs (q := q) h
  rw [hz] at he
  apply charBit_of_mul_sq_eq_one (u := u)
  push_cast
  linear_combination -he

/-- The external row: only q with (-D/q) = +1 contributes. -/
theorem external_row (p : ι → ℕ) (z : ι → Bool) (q : ℕ)
    (hq : q.Prime) (hp : ∀ i, (p i).Prime) (hd : ∀ i, q ≠ p i)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    (hcover : (q : ℤ) ∣ (splitProd univ p z false * u^2) *
      (splitProd univ p z true * v^2))
    (hrow : charBit q (-primeProd univ p) = 0) :
    (∑ i, charBit q (p i : ℤ) * splitBit (z i)) = 0 := by
  letI : Fact q.Prime := ⟨hq⟩
  let a := splitProd univ p z false
  let b := splitProd univ p z true
  have hn : ∀ i ∈ (univ : Finset ι), jacobiSym (p i : ℤ) q ≠ 0 :=
    fun i _ => prime_char_ne_zero (hp i) (hd i)
  have hna : jacobiSym a q ≠ 0 := splitProd_char_ne_zero q univ p z false hn
  have hnb : jacobiSym b q ≠ 0 := splitProd_char_ne_zero q univ p z true hn
  have hnneg : jacobiSym (-a) q ≠ 0 := by
    rw [show -a = (-1)*a by ring, jacobiSym.mul_left]
    exact mul_ne_zero (neg_one_char_ne_zero q) hna
  have he : (-a)*b = -primeProd univ p := by
    change (-splitProd univ p z false)*splitProd univ p z true = _
    rw [neg_mul, splitProd_mul]
  have hs : charBit q (-a) + charBit q b = 0 := by
    rw [← charBit_mul hnneg hnb, he, hrow]
  have hz : ((a : ZMod q)*(u : ZMod q)^2) *
      ((b : ZMod q)*(v : ZMod q)^2) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (a*u^2*(b*v^2)) q).mpr hcover
    push_cast at h0
    exact h0
  rw [← splitProd_true_bit q univ p z hn]
  rcases mul_eq_zero.mp hz with hl | hr
  · exact left_zero_bit h hl
  · have h0 := right_zero_bit h hr
    rw [h0, zero_add] at hs
    exact hs

/-- The diagonal of the internal row for p_i. -/
def internalDiag (p : ι → ℕ) (i : ι) : F2 :=
  charBit (p i) (-1) + ∑ j ∈ univ.erase i, charBit (p i) (p j : ℤ)

/-- The internal row, derived from the alternative p_i|a or p_i|b. -/
theorem internal_row (p : ι → ℕ) (z : ι → Bool) (i : ι)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2) :
    (∑ j ∈ univ.erase i, charBit (p i) (p j : ℤ) * splitBit (z j)) +
      internalDiag p i * splitBit (z i) = 0 := by
  let q := p i
  letI : Fact q.Prime := ⟨hp i⟩
  let s := (univ : Finset ι).erase i
  let a := splitProd s p z false
  let b := splitProd s p z true
  have hn : ∀ j ∈ s, jacobiSym (p j : ℤ) q ≠ 0 := by
    intro j hj
    exact prime_char_ne_zero (hp j) (fun he =>
      (Finset.mem_erase.mp hj).1 (hinj he.symm))
  have hs := splitProd_bit_sum q s p z hn
  have hb := splitProd_true_bit q s p z hn
  have hna := splitProd_char_ne_zero q s p z false hn
  have hq0 : ((q : ℤ) : ZMod q) = 0 := by simp
  have haAll := splitProd_erase p z false i
  have hbAll := splitProd_erase p z true i
  change splitProd univ p z false =
    a * (if z i = false then (q : ℤ) else 1) at haAll
  change splitProd univ p z true =
    b * (if z i = true then (q : ℤ) else 1) at hbAll
  change (∑ j ∈ s, charBit q (p j : ℤ) * splitBit (z j)) +
    (charBit q (-1) + ∑ j ∈ s, charBit q (p j : ℤ)) * splitBit (z i) = 0
  rw [← hb]
  cases hzi : z i with
  | false =>
    have ha0 : splitProd univ p z false = a * (q : ℤ) := by
      simpa [hzi] using haAll
    have hb0 : splitProd univ p z true = b := by
      simpa [hzi] using hbAll
    have hz : (splitProd univ p z false : ZMod q) * (u : ZMod q)^2 = 0 := by
      rw [ha0, Int.cast_mul, hq0]
      simp
    have hc := left_zero_bit h hz
    rw [hb0] at hc
    simp [splitBit]
    exact hc
  | true =>
    have hb0 : splitProd univ p z true = b * (q : ℤ) := by
      simpa [hzi] using hbAll
    have ha0 : splitProd univ p z false = a := by
      simpa [hzi] using haAll
    have hz : (splitProd univ p z true : ZMod q) * (v : ZMod q)^2 = 0 := by
      rw [hb0, Int.cast_mul, hq0]
      simp
    have hc := right_zero_bit h hz
    rw [ha0, charBit_neg_of_ne_zero hna] at hc
    rw [← hs]
    simp only [splitBit, hzi, if_true, mul_one]
    calc
      charBit q b + (charBit q (-1) + (charBit q a + charBit q b)) =
          (charBit q (-1) + charBit q a) + (charBit q b + charBit q b) := by ring
      _ = 0 := by rw [hc, self_add_f2, add_zero]

/-- External rows (including unused zero rows). -/
def externalEntry (p : ι → ℕ) (q : ℕ) (j : ι) : F2 :=
  if q = 2 ∨ charBit q (-primeProd univ p) ≠ 0 then 0
  else charBit q (p j : ℤ)

/-- Internal rows at odd primes of D; the row at 2 is zero. -/
def internalEntry (p : ι → ℕ) (i j : ι) : F2 :=
  if p i = 2 then 0 else
    if j = i then internalDiag p i else charBit (p i) (p j : ℤ)

/-- Combined matrix: rows indexed by Q and by the prime columns of D. -/
def combinedMatrix (p : ι → ℕ) (Q : Finset ℕ) :
    Matrix (↥Q ⊕ ι) ι F2 :=
  fun row j => match row with
    | Sum.inl q => externalEntry p q.1 j
    | Sum.inr i => internalEntry p i j

/-- Every full-support split lies in the kernel. -/
theorem combinedMatrix_mulVec_eq_zero (p : ι → ℕ) (Q : Finset ℕ)
    (z : ι → Bool) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hQ : ∀ q ∈ Q, q.Prime)
    (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    (hcover : ∀ q ∈ Q, (q : ℤ) ∣
      (splitProd univ p z false * u^2) * (splitProd univ p z true * v^2)) :
    (combinedMatrix p Q) *ᵥ (fun i => splitBit (z i)) = 0 := by
  funext row
  change (∑ j, combinedMatrix p Q row j * splitBit (z j)) = 0
  cases row with
  | inl q =>
    change (∑ j, externalEntry p q.1 j * splitBit (z j)) = 0
    by_cases he : q.1 = 2 ∨ charBit q.1 (-primeProd univ p) ≠ 0
    · simp [externalEntry, he]
    · simp only [externalEntry, if_neg he]
      exact external_row p z q.1 (hQ _ q.2) hp (hdisj _ q.2) h
        (hcover _ q.2) (by by_contra hn; exact he (Or.inr hn))
  | inr i =>
    change (∑ j, internalEntry p i j * splitBit (z j)) = 0
    by_cases he : p i = 2
    · simp [internalEntry, he]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hs : (∑ j ∈ univ.erase i, internalEntry p i j * splitBit (z j)) =
          ∑ j ∈ univ.erase i, charBit (p i) (p j : ℤ) * splitBit (z j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [internalEntry, he, (Finset.mem_erase.mp hj).1]
      rw [hs]
      simpa [internalEntry, he] using internal_row p z i hp hinj h

/-- Full column rank is expressed as a trivial kernel, avoiding any choice
of elimination algorithm. Full column rank forces b=1. -/
theorem true_split_eq_one_of_trivial_kernel (p : ι → ℕ) (Q : Finset ℕ)
    (z : ι → Bool) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hQ : ∀ q ∈ Q, q.Prime)
    (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2, (combinedMatrix p Q) *ᵥ w = 0 → w = 0)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    (hcover : ∀ q ∈ Q, (q : ℤ) ∣
      (splitProd univ p z false * u^2) * (splitProd univ p z true * v^2)) :
    splitProd univ p z true = 1 := by
  have hw := hker _ (combinedMatrix_mulVec_eq_zero p Q z hp hinj hQ hdisj h hcover)
  have hz : ∀ i, z i = false := by
    intro i
    have hi := congrFun hw i
    cases he : z i
    · rfl
    · simp [splitBit, he] at hi
  simp [splitProd, hz]

/-- A positive square-successor split is an even power of the fundamental
Pell unit. The identity for the second coordinate is the standard
x = 2m+1, y = 2uv correspondence. -/
theorem even_index_of_true_split_eq_one (p : ι → ℕ) (z : ι → Bool)
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hb : splitProd univ p z true = 1)
    (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (n : ℕ) (hy : (f ^ n).y = 2*u*v) : Even n := by
  have ha : splitProd univ p z false = primeProd univ p := by
    simpa [hb] using splitProd_mul univ p z
  have he : v^2 - primeProd univ p * u^2 = 1 := by
    rw [ha, hb, one_mul] at h
    linarith
  let g : Pell.Solution₁ (primeProd univ p) := Pell.Solution₁.mk v u he
  obtain ⟨k, hk⟩ := hf.eq_pow_of_nonneg (show 0 < g.x from hv)
    (show 0 ≤ g.y from hu.le)
  have hy2 : (f ^ n).y = (g ^ 2).y := by
    rw [hy, pow_two, Pell.Solution₁.y_mul]
    change 2*u*v = v*u + u*v
    ring
  rw [hk, ← pow_mul] at hy2
  have hyz : (f ^ (n : ℤ)).y = (f ^ ((k*2 : ℕ) : ℤ)).y := by
    simpa only [zpow_natCast] using hy2
  have hnk := hf.y_strictMono.injective hyz
  refine ⟨k, ?_⟩
  exact_mod_cast (show (n : ℤ) = (k : ℤ) + (k : ℤ) by push_cast at hnk; omega)

/-- The combined matrix criterion: no full-support split at an odd index
when the matrix has trivial kernel. No smoothness hypothesis is used. -/
theorem even_index_of_trivial_kernel (p : ι → ℕ) (Q : Finset ℕ)
    (z : ι → Bool) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hQ : ∀ q ∈ Q, q.Prime)
    (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2, (combinedMatrix p Q) *ᵥ w = 0 → w = 0)
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    (hcover : ∀ q ∈ Q, (q : ℤ) ∣
      (splitProd univ p z false * u^2) * (splitProd univ p z true * v^2))
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (n : ℕ) (hy : (f ^ n).y = 2*u*v) : Even n :=
  even_index_of_true_split_eq_one p z hu hv
    (true_split_eq_one_of_trivial_kernel p Q z hp hinj hQ hdisj hker h hcover)
    h hf n hy


/-- The internal rows vanish on every genuine squarefree split, independent
of which complement primes occur in the pair. -/
theorem internalEntry_sum_eq_zero (p : ι → ℕ) (z : ι → Bool) (i : ι)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2) :
    (∑ j, internalEntry p i j * splitBit (z j)) = 0 := by
  by_cases he : p i = 2
  · simp [internalEntry, he]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hs : (∑ j ∈ univ.erase i, internalEntry p i j * splitBit (z j)) =
        ∑ j ∈ univ.erase i, charBit (p i) (p j : ℤ) * splitBit (z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [internalEntry, he, (Finset.mem_erase.mp hj).1]
    rw [hs]
    simpa [internalEntry, he] using internal_row p z i hp hinj h

private theorem jacobi_eq_one_of_charBit_zero {q : ℕ} {a : ℤ}
    (hn : jacobiSym a q ≠ 0) (hz : charBit q a = 0) :
    jacobiSym a q = 1 := by
  rcases (jacobiSym.trichotomy a q).resolve_left hn with h | h
  · exact h
  · simp [charBit, h] at hz

/-- A nontrivial genuine split cannot vanish on every row of a matrix with
trivial kernel. The internal rows already vanish, so the failed row
identifies an odd external prime with the two required character signs.
No coverage or smoothness is needed in order to extract this witness. -/
theorem exists_obstructing_prime_of_trivial_kernel
    (p : ι → ℕ) (Q : Finset ℕ) (z : ι → Bool)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2, (combinedMatrix p Q) *ᵥ w = 0 → w = 0)
    {u v : ℤ} (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    (hb : splitProd univ p z true ≠ 1) :
    ∃ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ (∀ i, q ≠ p i) ∧
      jacobiSym (-primeProd univ p) q = 1 ∧
      jacobiSym (splitProd univ p z true) q = -1 ∧
      jacobiSym (-splitProd univ p z false) q = -1 := by
  classical
  have hwne : (combinedMatrix p Q) *ᵥ (fun i => splitBit (z i)) ≠ 0 := by
    intro hw
    have hz0 := hker _ hw
    have hz : ∀ i, z i = false := by
      intro i
      have hi := congrFun hz0 i
      cases he : z i
      · rfl
      · simp [splitBit, he] at hi
    exact hb (by simp [splitProd, hz])
  have hex : ∃ row : ↥Q ⊕ ι,
      (∑ j, combinedMatrix p Q row j * splitBit (z j)) ≠ 0 := by
    by_contra! hzero
    apply hwne
    funext row
    change (∑ j, combinedMatrix p Q row j * splitBit (z j)) = 0
    exact hzero row
  obtain ⟨row, hr⟩ := hex
  cases row with
  | inr i =>
    change (∑ j, internalEntry p i j * splitBit (z j)) ≠ 0 at hr
    exact False.elim (hr (internalEntry_sum_eq_zero p z i hp hinj h))
  | inl q =>
    change (∑ j, externalEntry p q.1 j * splitBit (z j)) ≠ 0 at hr
    have he : ¬ (q.1 = 2 ∨ charBit q.1 (-primeProd univ p) ≠ 0) := by
      intro hzero
      apply hr
      simp [externalEntry, hzero]
    have hq2 : q.1 ≠ 2 := fun hh => he (Or.inl hh)
    have hbit : charBit q.1 (-primeProd univ p) = 0 := by
      by_contra hh
      exact he (Or.inr hh)
    letI : Fact q.1.Prime := ⟨hQ q.1 q.2⟩
    have hn : ∀ i ∈ (univ : Finset ι), jacobiSym (p i : ℤ) q.1 ≠ 0 :=
      fun i _ => prime_char_ne_zero (hp i) (hdisj q.1 q.2 i)
    have hD : jacobiSym (primeProd univ p) q.1 ≠ 0 :=
      (charBit_prod q.1 univ (fun i => (p i : ℤ)) hn).1
    have hnegD : jacobiSym (-primeProd univ p) q.1 ≠ 0 := by
      rw [show -primeProd univ p = (-1)*primeProd univ p by ring,
        jacobiSym.mul_left]
      exact mul_ne_zero (neg_one_char_ne_zero q.1) hD
    have hD1 := jacobi_eq_one_of_charBit_zero hnegD hbit
    simp only [externalEntry, if_neg he] at hr
    rw [← splitProd_true_bit q.1 univ p z hn] at hr
    have hbJ : jacobiSym (splitProd univ p z true) q.1 = -1 := by
      by_contra hj
      exact hr (by simp [charBit, hj])
    have hmul : (-splitProd univ p z false) * splitProd univ p z true =
        -primeProd univ p := by rw [neg_mul, splitProd_mul]
    have hprod : jacobiSym (-splitProd univ p z false) q.1 *
        jacobiSym (splitProd univ p z true) q.1 = 1 := by
      rw [← jacobiSym.mul_left, hmul, hD1]
    rw [hbJ] at hprod
    refine ⟨q.1, q.2, hQ q.1 q.2, hq2, hdisj q.1 q.2, hD1, hbJ, ?_⟩
    linarith

/-- Finite-field norm-one group order for an odd prime outside D,
expressed using the integer Jacobi symbol, then converted to Nat. -/
def normOneOrder (D : ℤ) (q : ℕ) : ℕ :=
  ((q : ℤ) - jacobiSym D q).toNat

/-- Rows capable of forcing an index divisible by 2^s. Other unusable
external rows (at 2 or with the wrong sign) are still zero by definition
of combinedMatrix. Here s = t+1 in H^(t) of the memo. -/
def highTwoAdicComplement (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ) : Finset ℕ :=
  Q.filter fun q => 2^(s+1) ∣ normOneOrder (primeProd univ p) q

theorem mem_highTwoAdicComplement (p : ι → ℕ) (Q : Finset ℕ) (s q : ℕ) :
    q ∈ highTwoAdicComplement p Q s ↔
      q ∈ Q ∧ 2^(s+1) ∣ normOneOrder (primeProd univ p) q := by
  simp [highTwoAdicComplement]

/-- The first bridge for H^(t): a genuine fundamental split and a trivial
kernel of the filtered matrix yield a concrete obstructing complement
prime, with both nonsquare signs and the required group-order divisor.
The positive squarefree split is supplied explicitly; no assertion about
smoothness of the fundamental solution is needed. -/
theorem exists_obstructing_prime_of_fundamental_split
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ) (z : ι → Bool)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (hy : f.y = 2*u*v) :
    ∃ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ (∀ i, q ≠ p i) ∧
      2^(s+1) ∣ normOneOrder (primeProd univ p) q ∧
      jacobiSym (-primeProd univ p) q = 1 ∧
      jacobiSym (splitProd univ p z true) q = -1 ∧
      jacobiSym (-splitProd univ p z false) q = -1 := by
  have hb : splitProd univ p z true ≠ 1 := by
    intro hb
    have he := even_index_of_true_split_eq_one p z hu hv hb h hf 1
      (by simpa using hy)
    exact (by decide : ¬ Even (1 : ℕ)) he
  obtain ⟨q, hq, hqp, hq2, hd, hD, hB, hA⟩ :=
    exists_obstructing_prime_of_trivial_kernel p (highTwoAdicComplement p Q s) z
      hp hinj (fun q hq => hQ q ((mem_highTwoAdicComplement p Q s q).mp hq).1)
      (fun q hq => hdisj q ((mem_highTwoAdicComplement p Q s q).mp hq).1) hker h hb
  obtain ⟨hqQ, horder⟩ := (mem_highTwoAdicComplement p Q s q).mp hq
  exact ⟨q, hqQ, hqp, hq2, hd, horder, hD, hB, hA⟩

/-- The split and nonsplit quadratic algebra are treated uniformly. -/
abbrev ModQuad (D : ℤ) (q : ℕ) :=
  QuadraticAlgebra (ZMod q) (D : ZMod q) 0

private instance modQuadCharP (D : ℤ) (q : ℕ) : CharP (ModQuad D q) q where
  cast_eq_zero_iff n := by
    change (⟨(n : ZMod q), 0⟩ : ModQuad D q) = ⟨0, 0⟩ ↔ q ∣ n
    simp [QuadraticAlgebra.ext_iff, ZMod.natCast_eq_zero_iff]

private theorem quad_scalar_cancel {D : ℤ} {q : ℕ} [Fact q.Prime]
    {c : ZMod q} (hc : c ≠ 0) {x y : ModQuad D q}
    (h : algebraMap (ZMod q) (ModQuad D q) c * x =
      algebraMap (ZMod q) (ModQuad D q) c * y) : x = y := by
  apply QuadraticAlgebra.ext
  · apply mul_left_cancel₀ hc
    simpa using congrArg (fun z : ModQuad D q => z.re) h
  · apply mul_left_cancel₀ hc
    simpa using congrArg (fun z : ModQuad D q => z.im) h

/-- Frobenius on the quadratic algebra, including when D is a square
modulo q. No field or cyclic-group assumption on the algebra is made. -/
theorem modQuad_frobenius (D : ℤ) (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (z : ModQuad D q) :
    z ^ q = ⟨z.re, (legendreSym q D : ZMod q) * z.im⟩ := by
  let C := algebraMap (ZMod q) (ModQuad D q)
  let T : ModQuad D q := ⟨0, 1⟩
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hq : q = 2*(q/2)+1 := by omega
  have hT2 : T^2 = C (D : ZMod q) := by
    apply QuadraticAlgebra.ext <;> simp [T, C, pow_two]
  have hTq : T^q = C (legendreSym q D : ZMod q) * T := by
    calc
      T^q = T^(2*(q/2)+1) := congrArg (fun n : ℕ => T^n) hq
      _ = (T^2)^(q/2)*T := by rw [pow_succ, pow_mul]
      _ = _ := by rw [hT2, ← map_pow, ← legendreSym.eq_pow]
  have hz : z = C z.re + C z.im * T := by
    apply QuadraticAlgebra.ext <;> simp [C, T]
  calc
    z^q = (C z.re + C z.im * T)^q := congrArg (fun x : ModQuad D q => x^q) hz
    _ = C z.re ^ q + (C z.im * T)^q := add_pow_char _ _ q
    _ = C z.re + C z.im * (C (legendreSym q D : ZMod q) * T) := by
      rw [mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, hTq]
    _ = _ := by apply QuadraticAlgebra.ext <;> simp [C, T] <;> ring

/-- The reduced Pell unit directly from its squarefree split. -/
def reducedSplitUnit (q : ℕ) (a b u v : ℤ) : ModQuad (a*b) q :=
  ⟨((b*v^2+a*u^2 : ℤ) : ZMod q), ((2*u*v : ℤ) : ZMod q)⟩

/-- Denominator-free half-order identity. Only the nonsquare sign of b
is needed, not the extra character condition on -D used by the external
matrix rows. The split equation supplies the norm of the square root. -/
theorem reducedSplitUnit_half_order (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) {a b u v : ℤ}
    (h : a*u^2+1 = b*v^2) (hD : jacobiSym (a*b) q ≠ 0)
    (hb : jacobiSym b q = -1) :
    (reducedSplitUnit q a b u v)^(normOneOrder (a*b) q / 2) = -1 := by
  let C := algebraMap (ZMod q) (ModQuad (a*b) q)
  let e := reducedSplitUnit q a b u v
  let w : ModQuad (a*b) q := ⟨((b*v : ℤ) : ZMod q), (u : ZMod q)⟩
  let k := q/2
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hq : q = 2*k+1 := by dsimp [k]; omega
  have hqpos := (Fact.out : q.Prime).pos
  have hbL : legendreSym q b = -1 := by rwa [jacobiSym.legendreSym.to_jacobiSym]
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro hz
    have h0 := (legendreSym.eq_zero_iff q b).mpr hz
    rw [hbL] at h0
    norm_num at h0
  have hbpow : (b : ZMod q)^k = -1 := by
    simpa [k, hbL] using (legendreSym.eq_pow q b).symm
  have hs : (b : ZMod q)*(v : ZMod q)^2 - (a : ZMod q)*(u : ZMod q)^2 = 1 := by
    have he := mod_eqs (q := q) h
    linear_combination -he
  have hw2 : w^2 = C (b : ZMod q) * e := by
    apply QuadraticAlgebra.ext <;> simp [w, e, reducedSplitUnit, C, pow_two] <;> ring
  have hwn : w * star w = C (b : ZMod q) := by
    apply QuadraticAlgebra.ext
    · simp [w, C]
      linear_combination (b : ZMod q) * hs
    · simp [w, C] <;> ring
  have hcalc (j : ℕ) : w^(2*j) = C ((b : ZMod q)^j) * e^j := by
    rw [pow_mul, hw2, mul_pow, map_pow]
  have hDL : legendreSym q (a*b) ≠ 0 := by
    rwa [jacobiSym.legendreSym.to_jacobiSym]
  rcases (jacobiSym.trichotomy (a*b) q).resolve_left hD with hχ | hχ
  · have hχL : legendreSym q (a*b) = 1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder (a*b) q / 2 = k := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : w^q = w := by
      rw [modQuad_frobenius (a*b) q hq2 w, hχL]
      simp [w]
    have hmul : w^(q-1) * (w * star w) = w^q * star w := by
      rw [← mul_assoc, ← pow_succ, show q-1+1=q by omega]
    rw [hwn, hF, hwn] at hmul
    have hwp : w^(q-1) = 1 := by
      apply quad_scalar_cancel hb0
      simpa [C, mul_comm] using hmul
    have hwp' : w^(2*k) = 1 := by
      rw [show 2*k=q-1 by omega, hwp]
    rw [hcalc, hbpow, map_neg, map_one, neg_mul, one_mul] at hwp'
    change e^(normOneOrder (a*b) q / 2) = -1
    rw [hN]
    exact neg_eq_iff_eq_neg.mp hwp'
  · have hχL : legendreSym q (a*b) = -1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder (a*b) q / 2 = k+1 := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : w^q = star w := by
      rw [modQuad_frobenius (a*b) q hq2 w, hχL]
      simp [w]
    have hwp : w^(2*(k+1)) = C (b : ZMod q) := by
      rw [show 2*(k+1)=q+1 by omega, pow_succ, hF]
      exact (mul_comm (star w) w).trans hwn
    have hbpow' : (b : ZMod q)^(k+1) = -(b : ZMod q) := by
      rw [pow_succ, hbpow, neg_one_mul]
    rw [hcalc, hbpow', map_neg, neg_mul] at hwp
    have he : -(e^(k+1)) = 1 := by
      apply quad_scalar_cancel hb0
      change C (b : ZMod q) * -(e^(k+1)) = C (b : ZMod q) * 1
      rw [mul_neg, mul_one]
      exact hwp
    change e^(normOneOrder (a*b) q / 2) = -1
    rw [hN]
    exact neg_eq_iff_eq_neg.mp he

/-- Reduce both Pell coordinates modulo q as a multiplicative map. -/
def reducePell (D : ℤ) (q : ℕ) : Pell.Solution₁ D →* ModQuad D q where
  toFun f := ⟨(f.x : ZMod q), (f.y : ZMod q)⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' f g := by
    apply QuadraticAlgebra.ext <;> simp <;> ring

/-- A Pell power with y divisible by q reduces to a scalar whose square
is one. This does not use cyclicity or even primality of q. -/
theorem reducePell_pow_two_of_dvd_y {D : ℤ} {q : ℕ}
    (f : Pell.Solution₁ D) (n : ℕ) (hy : (q : ℤ) ∣ (f^n).y) :
    (reducePell D q f)^(2*n) = 1 := by
  rw [mul_comm 2 n, pow_mul, ← map_pow]
  have hz : ((f^n).y : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy
  have hP := congrArg (fun z : ℤ => (z : ZMod q)) (f^n).prop
  push_cast at hP
  apply QuadraticAlgebra.ext
  · simpa [reducePell, pow_two, hz, QuadraticAlgebra.re_one] using hP
  · simp [reducePell, pow_two, hz, QuadraticAlgebra.im_one]

/-- The full 2-part of a period is retained if the half-period is not
the identity. This argument uses only the order of one monoid element. -/
theorem two_power_dvd_of_half_order {M : Type*} [Monoid M] (e : M)
    (k s n : ℕ) (hhalf : e^k ≠ 1) (hfull : e^(2*k) = 1)
    (hbig : 2^(s+1) ∣ 2*k) (hn : e^(2*n) = 1) : 2^s ∣ n := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hodd : ¬ 2 ∣ c := by
    rintro ⟨l, hl⟩
    apply hhalf
    have hkl : k = orderOf e*l := by
      rw [hl] at hc
      have h' : 2*k = 2*(orderOf e*l) := by
        calc
          2*k = orderOf e*(2*l) := hc
          _ = 2*(orderOf e*l) := by ring
      omega
    rw [hkl, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left (s+1)
  have hdiv : 2^(s+1) ∣ orderOf e :=
    hcop.dvd_of_dvd_mul_left (by rw [mul_comm, ← hc]; exact hbig)
  have h2 : 2^(s+1) ∣ 2*n := hdiv.trans (orderOf_dvd_of_pow_eq_one hn)
  rw [pow_succ] at h2
  obtain ⟨l, hl⟩ := h2
  refine ⟨l, ?_⟩
  have heq : 2*n = 2*(2^s*l) := by
    calc
      2*n = (2^s*2)*l := hl
      _ = 2*(2^s*l) := by ring
  omega

/-- The actual Pell-index lower bound from the denominator-free identity.
Only b is required to be a nonsquare. The sign at -D is used by the
character matrix to locate the prime, but not by this theorem. -/
theorem forced_two_power_of_pell_split (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) {D a b u v : ℤ} (hab : a*b = D)
    (ha : 0 ≤ a) (hbpos : 0 ≤ b)
    (h : a*u^2+1 = b*v^2)
    (hD : jacobiSym D q ≠ 0) (hb : jacobiSym b q = -1)
    (f : Pell.Solution₁ D) (hx : 0 < f.x) (hy : f.y = 2*u*v)
    (s n : ℕ) (hbig : 2^(s+1) ∣ normOneOrder D q)
    (hdvd : (q : ℤ) ∣ (f^n).y) : 2^s ∣ n := by
  subst D
  have hsub : (b*v^2-a*u^2)^2 = 1 := by
    rw [show b*v^2-a*u^2 = 1 by linarith]
    norm_num
  have hx2 : f.x^2 = (b*v^2+a*u^2)^2 := by
    calc
      f.x^2 = 1+(a*b)*f.y^2 := f.prop_x
      _ = 1+4*(a*u^2)*(b*v^2) := by rw [hy]; ring
      _ = _ := by linear_combination -hsub
  have hxval : f.x = b*v^2+a*u^2 :=
    (sq_eq_sq₀ hx.le (by positivity)).mp hx2
  have he : reducePell (a*b) q f = reducedSplitUnit q a b u v := by
    apply QuadraticAlgebra.ext
    · change (f.x : ZMod q) = ((b*v^2+a*u^2 : ℤ) : ZMod q)
      rw [hxval]
    · change (f.y : ZMod q) = ((2*u*v : ℤ) : ZMod q)
      rw [hy]
  let e := reducePell (a*b) q f
  let k := normOneOrder (a*b) q / 2
  have hhalf : e^k = -1 := by
    change (reducePell (a*b) q f)^_ = -1
    rw [he]
    exact reducedSplitUnit_half_order q hq2 h hD hb
  have hqodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  letI : Fact (2 < q) := ⟨hqgt⟩
  have hne : e^k ≠ 1 := by
    rw [hhalf]
    exact CharP.neg_one_ne_one (ModQuad (a*b) q) q
  have hfull : e^(2*k) = 1 := by rw [mul_comm 2 k, pow_mul, hhalf]; norm_num
  have hNk : normOneOrder (a*b) q = 2*k := by
    dsimp [k]
    unfold normOneOrder
    rcases (jacobiSym.trichotomy (a*b) q).resolve_left hD with hχ | hχ <;>
      rw [hχ] <;> omega
  apply two_power_dvd_of_half_order e k s n hne hfull
  · rwa [← hNk]
  · exact reducePell_pow_two_of_dvd_y f n hdvd

#print axioms reducePell_pow_two_of_dvd_y
#print axioms forced_two_power_of_pell_split

/-- Combine both lower-index bridges. When the filtered character matrix
has trivial kernel, a concrete required complement prime forces every
index at which it occurs to be divisible by 2^s. The fundamental split
remains an explicit input. -/
theorem exists_forced_prime_of_fundamental_split
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ) (z : ι → Bool)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (h : splitProd univ p z false * u^2 + 1 =
      splitProd univ p z true * v^2)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (hy : f.y = 2*u*v) :
    ∃ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ (∀ i, q ≠ p i) ∧
      ∀ n : ℕ, (q : ℤ) ∣ (f^n).y → 2^s ∣ n := by
  obtain ⟨q, hqQ, hqp, hq2, hd, hN, hnegD, hb, hA⟩ :=
    exists_obstructing_prime_of_fundamental_split p Q s z hp hinj hQ hdisj hker
      hu hv h hf hy
  letI : Fact q.Prime := ⟨hqp⟩
  have hD : jacobiSym (primeProd univ p) q ≠ 0 :=
    (charBit_prod q univ (fun i => (p i : ℤ))
      (fun i _ => prime_char_ne_zero (hp i) (hd i))).1
  have hnonneg (side : Bool) : 0 ≤ splitProd univ p z side := by
    unfold splitProd
    apply Finset.prod_nonneg
    intro i _
    split <;> positivity
  refine ⟨q, hqQ, hqp, hq2, hd, ?_⟩
  intro n hn
  exact forced_two_power_of_pell_split q hq2 (splitProd_mul univ p z)
    (hnonneg false) (hnonneg true) h hD hb f hf.x_pos hy s n hN hn

/-- An odd x-coordinate and a parameter not divisible by four force
the y-coordinate to be even, irrespective of fundamentality. -/
theorem even_y_of_odd_x_of_not_four_dvd {D : ℤ}
    (f : Pell.Solution₁ D) (hD : ¬ (4 : ℤ) ∣ D) (hx : Odd f.x) : Even f.y := by
  by_contra hy
  obtain ⟨k, hk⟩ := hx
  have hyodd := Int.not_even_iff.mp hy
  let l := f.y / 2
  have hl : f.y = 2*l+1 := by dsimp [l]; omega
  have h := f.prop
  rw [hk, hl] at h
  apply hD
  refine ⟨k^2+k-D*(l^2+l), ?_⟩
  linear_combination -h

/-- Positive squarefree parts are uniquely determined by parity of
prime valuations in a square-times-squarefree representation. -/
private theorem squarefree_part_unique {a b u v : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u^2*a = v^2*b) : a = b := by
  apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
  intro p
  have hvp := congrArg (fun n : ℕ => n.factorization p) h
  rw [Nat.factorization_mul (pow_ne_zero _ hu) ha.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hv) hb.ne_zero] at hvp
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    nsmul_eq_mul] at hvp
  have ha1 := ha.natFactorization_le_one p
  have hb1 := hb.natFactorization_le_one p
  omega

/-- Positive Pell solution with odd first coordinate: the two consecutive
integers have positive squarefree parts whose product is the parameter.
The y-coordinate equals twice the product of their square roots. -/
theorem positive_pell_squarefree_split {D : ℤ} {d : ℕ}
    (hD : D = (d : ℤ)) (hsf : Squarefree d)
    (f : Pell.Solution₁ D) (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) :
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
      Squarefree a ∧ Squarefree b ∧ a*b = d ∧
      a*u^2+1 = b*v^2 ∧ f.y = 2*(u : ℤ)*(v : ℤ) := by
  subst D
  have h4 : ¬ (4 : ℤ) ∣ (d : ℤ) := by
    intro hd
    have hd' : (4 : ℕ) ∣ d := by exact_mod_cast hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two) (by simpa using hd')
  have hye := even_y_of_odd_x_of_not_four_dvd f h4 ho
  obtain ⟨j, hj⟩ := ho
  obtain ⟨k, hk⟩ := hye
  let m := j.toNat
  let t := k.toNat
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hxm : f.x = 2*(m : ℤ)+1 := by
    dsimp [m]
    omega
  have hyt : f.y = 2*(t : ℤ) := by dsimp [t]; omega
  have hP := f.prop
  rw [hxm, hyt] at hP
  have hmul : m*(m+1) = d*t^2 := by
    have hi : (m : ℤ)*((m : ℤ)+1) = (d : ℤ)*(t : ℤ)^2 := by
      nlinarith only [hP]
    exact_mod_cast hi
  obtain ⟨a, u, ha, hu, hmu, haf⟩ := Nat.sq_mul_squarefree_of_pos hm
  obtain ⟨b, v, hb, hv, hmv, hbf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.succ_pos m)
  change v^2*b = m+1 at hmv
  have had : a ∣ m := ⟨u^2, by rw [← hmu, mul_comm]⟩
  have hbd : b ∣ m+1 := ⟨v^2, by rw [← hmv, mul_comm]⟩
  have hcop : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have h1 : p ∣ 1 := by
      simpa using Nat.dvd_sub (hpb.trans hbd) (hpa.trans had)
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have habf : Squarefree (a*b) := (Nat.squarefree_mul hcop).mpr ⟨haf, hbf⟩
  have hprod : (u*v)^2*(a*b) = t^2*d := by
    calc
      (u*v)^2*(a*b) = (u^2*a)*(v^2*b) := by ring
      _ = m*(m+1) := by rw [hmu, hmv]
      _ = t^2*d := by rw [hmul, mul_comm d]
  have hab : a*b = d :=
    squarefree_part_unique habf hsf (mul_ne_zero hu.ne' hv.ne') ht.ne' hprod
  have hsq : (u*v)^2 = t^2 := by
    apply mul_right_cancel₀ hsf.ne_zero
    simpa [hab] using hprod
  have hsqI : ((u : ℤ)*(v : ℤ))^2 = (t : ℤ)^2 := by exact_mod_cast hsq
  have huv : (u : ℤ)*(v : ℤ) = (t : ℤ) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsqI
  refine ⟨a, b, u, v, ha, hb, hu, hv, haf, hbf, hab, ?_, ?_⟩
  · rw [mul_comm a, hmu, mul_comm b, hmv]
  · rw [hyt, ← huv]
    ring

/-- A finite product of distinct primes is squarefree. -/
private theorem primeProdNat_squarefree (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (S : Finset ι) : Squarefree (∏ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    apply (Nat.squarefree_mul ?_).mpr ⟨(hp i).squarefree, ih⟩
    rw [(hp i).coprime_iff_not_dvd]
    intro hd
    obtain ⟨j, hj, hdj⟩ := ((hp i).prime.dvd_finsetProd_iff _).mp hd
    have hij : i = j := hinj (((hp j).dvd_iff_eq (hp i).ne_one).mp hdj).symm
    exact hi (hij.symm ▸ hj)

/-- Recover the Boolean squarefree-part split for every positive odd-x
Pell solution over a product of distinct primes, with no input split. -/
theorem exists_positive_pell_split (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (f : Pell.Solution₁ (primeProd univ p)) (hx : 1 < f.x) (hy : 0 < f.y)
    (ho : Odd f.x) :
    ∃ (z : ι → Bool) (u v : ℤ), 0 < u ∧ 0 < v ∧
      splitProd univ p z false * u^2 + 1 = splitProd univ p z true * v^2 ∧
      f.y = 2*u*v := by
  classical
  let d := ∏ i ∈ (univ : Finset ι), p i
  have hd : primeProd univ p = (d : ℤ) := by simp [primeProd, d]
  have hsf : Squarefree d := primeProdNat_squarefree p hp hinj univ
  obtain ⟨a, b, u, v, ha, hb, hu, hv, haf, hbf, hab, hsplit, hyuv⟩ :=
    positive_pell_squarefree_split hd hsf f hx hy ho
  let z : ι → Bool := fun i => decide (p i ∣ b)
  let T := (univ : Finset ι).filter fun i => p i ∣ b
  have hT : T.image p = b.primeFactors := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (Nat.mem_primeFactors_of_ne_zero hb.ne').mpr ⟨hp i, (Finset.mem_filter.mp hi).2⟩
    · intro hq
      obtain ⟨hqp, hqb⟩ := (Nat.mem_primeFactors_of_ne_zero hb.ne').mp hq
      have hqd : q ∣ d := hqb.trans ⟨a, by rw [← hab, mul_comm]⟩
      obtain ⟨i, hi, hqi⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqd
      have hqeq := ((hp i).dvd_iff_eq hqp.ne_one).mp hqi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hqeq.symm ▸ hqb⟩, hqeq⟩
  have htrue : splitProd univ p z true = (b : ℤ) := by
    calc
      splitProd univ p z true = ∏ i ∈ T, (p i : ℤ) := by
        symm
        change (∏ i ∈ univ.filter (fun i => p i ∣ b), (p i : ℤ)) = _
        rw [Finset.prod_filter]
        simp [splitProd, z]
      _ = ∏ q ∈ T.image p, (q : ℤ) := (Finset.prod_image hinj.injOn).symm
      _ = ∏ q ∈ b.primeFactors, (q : ℤ) := by rw [hT]
      _ = (b : ℤ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hbf]
  have hfalse : splitProd univ p z false = (a : ℤ) := by
    apply mul_right_cancel₀ (show (b : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    have he := splitProd_mul univ p z
    rw [htrue, hd, ← hab, Nat.cast_mul] at he
    exact he
  refine ⟨z, (u : ℤ), (v : ℤ), by exact_mod_cast hu, by exact_mod_cast hv, ?_, hyuv⟩
  rw [hfalse, htrue]
  exact_mod_cast hsplit

/-- The filtered matrix yields a required prime with a forced index
divisor using only a fundamental solution with odd first coordinate. -/
theorem exists_forced_prime_of_odd_fundamental
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) :
    ∃ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ (∀ i, q ≠ p i) ∧
      ∀ n : ℕ, (q : ℤ) ∣ (f^n).y → 2^s ∣ n := by
  obtain ⟨z, u, v, hu, hv, h, hy⟩ :=
    exists_positive_pell_split p hp hinj f hf.1 hf.2.1 ho
  exact exists_forced_prime_of_fundamental_split p Q s z hp hinj hQ hdisj hker hu hv h hf hy

#print axioms even_y_of_odd_x_of_not_four_dvd
#print axioms positive_pell_squarefree_split
#print axioms exists_positive_pell_split
#print axioms exists_forced_prime_of_odd_fundamental

#print axioms exists_forced_prime_of_fundamental_split

#print axioms modQuad_frobenius
#print axioms reducedSplitUnit_half_order

#print axioms exists_obstructing_prime_of_trivial_kernel
#print axioms exists_obstructing_prime_of_fundamental_split

#print axioms even_index_of_trivial_kernel

/-- A reduced Pell unit raised to q - (D/q) is one. This holds
in the split and nonsplit quadratic algebras without using cyclicity. -/
theorem reducePell_pow_normOneOrder {D : ℤ} (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (hD : jacobiSym D q ≠ 0) (a : Pell.Solution₁ D) :
    (reducePell D q a)^(normOneOrder D q) = 1 := by
  let e := reducePell D q a
  have hP := congrArg (fun z : ℤ => (z : ZMod q)) a.prop
  push_cast at hP
  have hnorm : e * star e = 1 := by
    apply QuadraticAlgebra.ext
    · simp [e, reducePell, QuadraticAlgebra.re_one] <;> linear_combination hP
    · simp [e, reducePell, QuadraticAlgebra.im_one] <;> ring
  have hqpos := (Fact.out : q.Prime).pos
  change e^(normOneOrder D q) = 1
  rcases (jacobiSym.trichotomy D q).resolve_left hD with hχ | hχ
  · have hχL : legendreSym q D = 1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder D q = q-1 := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : e^q = e := by
      rw [modQuad_frobenius D q hq2 e, hχL]
      simp [e, reducePell]
    have hmul : e^(q-1) * (e * star e) = e^q * star e := by
      rw [← mul_assoc, ← pow_succ, show q-1+1=q by omega]
    rw [hnorm, hF, hnorm, mul_one] at hmul
    rwa [hN]
  · have hχL : legendreSym q D = -1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder D q = q+1 := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : e^q = star e := by
      rw [modQuad_frobenius D q hq2 e, hχL]
      simp [e, reducePell]
    rw [hN, pow_succ, hF, mul_comm]
    exact hnorm

/-- A Pell power with x divisible by q instead reduces to an element
whose square is minus one. -/
theorem reducePell_pow_two_of_dvd_x {D : ℤ} {q : ℕ}
    (a : Pell.Solution₁ D) (n : ℕ) (hx : (q : ℤ) ∣ (a^n).x) :
    (reducePell D q a)^(2*n) = -1 := by
  rw [mul_comm 2 n, pow_mul, ← map_pow]
  have hz : ((a^n).x : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  have hP := congrArg (fun z : ℤ => (z : ZMod q)) (a^n).prop
  push_cast at hP
  rw [hz] at hP
  apply QuadraticAlgebra.ext
  · simp [reducePell, pow_two, hz, QuadraticAlgebra.re_one] <;>
      linear_combination -hP
  · simp [reducePell, pow_two, hz, QuadraticAlgebra.im_one]

/-- Every period contains the full prescribed two-power when a doubled
half-period is one but its half is not. -/
theorem two_power_dvd_period_of_half_order {M : Type*} [Monoid M] (e : M)
    (k t N : ℕ) (hhalf : e^k ≠ 1) (hfull : e^(2*k) = 1)
    (hbig : 2^t ∣ 2*k) (hN : e^N = 1) : 2^t ∣ N := by
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hodd : ¬ 2 ∣ c := by
    rintro ⟨l, hl⟩
    apply hhalf
    have hkl : k = orderOf e*l := by
      rw [hl] at hc
      have h' : 2*k = 2*(orderOf e*l) := by
        calc
          2*k = orderOf e*(2*l) := hc
          _ = 2*(orderOf e*l) := by ring
      omega
    rw [hkl, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left t
  have hdiv : 2^t ∣ orderOf e :=
    hcop.dvd_of_dvd_mul_left (by rw [mul_comm, ← hc]; exact hbig)
  exact hdiv.trans (orderOf_dvd_of_pow_eq_one hN)

/-- Capacity of q for a doubling layer, equal to v₂((q-(D/q))/2)
for odd unramified primes. The subtraction is truncated on Naturals. -/
def doublingCapacity (D : ℤ) (q : ℕ) : ℕ :=
  (normOneOrder D q).factorization 2 - 1

/-- A prime dividing the j-th doubling factor has a period divisible
by 2^(j+2). This is the actual finite-field capacity implication. -/
theorem two_power_dvd_normOneOrder_of_dvd_doubleX {D : ℤ}
    (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hD : ¬ ((q : ℤ) ∣ D))
    (a : Pell.Solution₁ D) (j : ℕ) (hx : (q : ℤ) ∣ (a^(2^j : ℕ)).x) :
    2^(j+2) ∣ normOneOrder D q := by
  have hDJ : jacobiSym D q ≠ 0 := by
    intro hz
    have hL : legendreSym q D = 0 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp
      ((legendreSym.eq_zero_iff q D).mp hL))
  let e := reducePell D q a
  let k := (2 : ℕ)^(j+1)
  have hneg : e^k = -1 := by
    have hk : k = 2*2^j := by dsimp [k]; rw [pow_succ, mul_comm]
    rw [hk]
    exact reducePell_pow_two_of_dvd_x a (2^j) hx
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  letI : Fact (2 < q) := ⟨hqgt⟩
  have hhalf : e^k ≠ 1 := by
    rw [hneg]
    exact CharP.neg_one_ne_one (ModQuad D q) q
  have hfull : e^(2*k) = 1 := by rw [mul_comm 2 k, pow_mul, hneg]; norm_num
  have heq : (2 : ℕ)^(j+2) = 2*k := by
    dsimp [k]
    rw [show j+2=(j+1)+1 by omega, pow_succ, mul_comm]
  apply two_power_dvd_period_of_half_order e k (j+2) (normOneOrder D q) hhalf hfull
  · rw [heq] <;> exact dvd_refl _
  · exact reducePell_pow_normOneOrder q hq2 hDJ a

/-- The layer number j+1 cannot exceed the prime's two-adic capacity. -/
theorem doubling_capacity_of_dvd_doubleX {D : ℤ} (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (hD : ¬ ((q : ℤ) ∣ D))
    (a : Pell.Solution₁ D) (j : ℕ) (hx : (q : ℤ) ∣ (a^(2^j : ℕ)).x) :
    j+1 ≤ doublingCapacity D q := by
  have hDJ : jacobiSym D q ≠ 0 := by
    intro hz
    have hL : legendreSym q D = 0 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp
      ((legendreSym.eq_zero_iff q D).mp hL))
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  have hNne : normOneOrder D q ≠ 0 := by
    unfold normOneOrder
    rcases (jacobiSym.trichotomy D q).resolve_left hDJ with hχ | hχ <;>
      rw [hχ] <;> omega
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hNne).mp
    (two_power_dvd_normOneOrder_of_dvd_doubleX q hq2 hD a j hx)
  unfold doublingCapacity
  omega

#print axioms reducePell_pow_normOneOrder
#print axioms reducePell_pow_two_of_dvd_x
#print axioms two_power_dvd_period_of_half_order
#print axioms two_power_dvd_normOneOrder_of_dvd_doubleX
#print axioms doubling_capacity_of_dvd_doubleX


/-- The residue half of the split-unit half-order identity. Together
with `reducedSplitUnit_half_order` this determines both signs. -/
theorem reducedSplitUnit_half_order_residue (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) {a b u v : ℤ}
    (h : a*u^2+1 = b*v^2) (hD : jacobiSym (a*b) q ≠ 0)
    (hb : jacobiSym b q = 1) :
    (reducedSplitUnit q a b u v)^(normOneOrder (a*b) q / 2) = 1 := by
  let C := algebraMap (ZMod q) (ModQuad (a*b) q)
  let e := reducedSplitUnit q a b u v
  let w : ModQuad (a*b) q := ⟨((b*v : ℤ) : ZMod q), (u : ZMod q)⟩
  let k := q/2
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hq : q = 2*k+1 := by dsimp [k]; omega
  have hqpos := (Fact.out : q.Prime).pos
  have hbL : legendreSym q b = 1 := by rwa [jacobiSym.legendreSym.to_jacobiSym]
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro hz
    have h0 := (legendreSym.eq_zero_iff q b).mpr hz
    rw [hbL] at h0
    norm_num at h0
  have hbpow : (b : ZMod q)^k = 1 := by
    simpa [k, hbL] using (legendreSym.eq_pow q b).symm
  have hs : (b : ZMod q)*(v : ZMod q)^2 - (a : ZMod q)*(u : ZMod q)^2 = 1 := by
    have he := mod_eqs (q := q) h
    linear_combination -he
  have hw2 : w^2 = C (b : ZMod q) * e := by
    apply QuadraticAlgebra.ext <;> simp [w, e, reducedSplitUnit, C, pow_two] <;> ring
  have hwn : w * star w = C (b : ZMod q) := by
    apply QuadraticAlgebra.ext
    · simp [w, C]
      linear_combination (b : ZMod q) * hs
    · simp [w, C] <;> ring
  have hcalc (j : ℕ) : w^(2*j) = C ((b : ZMod q)^j) * e^j := by
    rw [pow_mul, hw2, mul_pow, map_pow]
  have hDL : legendreSym q (a*b) ≠ 0 := by
    rwa [jacobiSym.legendreSym.to_jacobiSym]
  rcases (jacobiSym.trichotomy (a*b) q).resolve_left hD with hχ | hχ
  · have hχL : legendreSym q (a*b) = 1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder (a*b) q / 2 = k := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : w^q = w := by
      rw [modQuad_frobenius (a*b) q hq2 w, hχL]
      simp [w]
    have hmul : w^(q-1) * (w * star w) = w^q * star w := by
      rw [← mul_assoc, ← pow_succ, show q-1+1=q by omega]
    rw [hwn, hF, hwn] at hmul
    have hwp : w^(q-1) = 1 := by
      apply quad_scalar_cancel hb0
      simpa [C, mul_comm] using hmul
    have hwp' : w^(2*k) = 1 := by
      rw [show 2*k=q-1 by omega, hwp]
    rw [hcalc, hbpow, map_one, one_mul] at hwp'
    change e^(normOneOrder (a*b) q / 2) = 1
    rw [hN]
    exact hwp'
  · have hχL : legendreSym q (a*b) = -1 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hN : normOneOrder (a*b) q / 2 = k+1 := by
      unfold normOneOrder
      rw [hχ]
      omega
    have hF : w^q = star w := by
      rw [modQuad_frobenius (a*b) q hq2 w, hχL]
      simp [w]
    have hwp : w^(2*(k+1)) = C (b : ZMod q) := by
      rw [show 2*(k+1)=q+1 by omega, pow_succ, hF]
      exact (mul_comm (star w) w).trans hwn
    have hbpow' : (b : ZMod q)^(k+1) = (b : ZMod q) := by
      rw [pow_succ, hbpow, one_mul]
    rw [hcalc, hbpow'] at hwp
    have he : e^(k+1) = 1 := by
      apply quad_scalar_cancel hb0
      change C (b : ZMod q) * e^(k+1) = C (b : ZMod q) * 1
      rw [mul_one]
      exact hwp
    change e^(normOneOrder (a*b) q / 2) = 1
    rw [hN]
    exact he


/-- For an actual positive Pell split, a zero character bit is exactly
the condition that the half norm-one period reduces to one. -/
theorem pell_split_half_order_eq_one_iff (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) {D a b u v : ℤ} (hab : a*b = D)
    (ha : 0 ≤ a) (hbpos : 0 ≤ b)
    (h : a*u^2+1 = b*v^2) (hD : jacobiSym D q ≠ 0)
    (hb0 : jacobiSym b q ≠ 0)
    (f : Pell.Solution₁ D) (hx : 0 < f.x) (hy : f.y = 2*u*v) :
    (reducePell D q f)^(normOneOrder D q / 2) = 1 ↔ charBit q b = 0 := by
  subst D
  have hsub : (b*v^2-a*u^2)^2 = 1 := by
    rw [show b*v^2-a*u^2 = 1 by linarith]
    norm_num
  have hx2 : f.x^2 = (b*v^2+a*u^2)^2 := by
    calc
      f.x^2 = 1+(a*b)*f.y^2 := f.prop_x
      _ = 1+4*(a*u^2)*(b*v^2) := by rw [hy]; ring
      _ = _ := by linear_combination -hsub
  have hxval : f.x = b*v^2+a*u^2 :=
    (sq_eq_sq₀ hx.le (by positivity)).mp hx2
  have he : reducePell (a*b) q f = reducedSplitUnit q a b u v := by
    apply QuadraticAlgebra.ext
    · change (f.x : ZMod q) = ((b*v^2+a*u^2 : ℤ) : ZMod q)
      rw [hxval]
    · change (f.y : ZMod q) = ((2*u*v : ℤ) : ZMod q)
      rw [hy]
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  letI : Fact (2 < q) := ⟨hqgt⟩
  rcases (jacobiSym.trichotomy b q).resolve_left hb0 with hb | hb
  · rw [he, reducedSplitUnit_half_order_residue q hq2 h hD hb]
    simp [charBit, hb]
  · rw [he, reducedSplitUnit_half_order q hq2 h hD hb]
    simp [charBit, hb, CharP.neg_one_ne_one (ModQuad (a*b) q) q]

/-- A genuine odd fundamental determines a nonzero vector in the internal
kernel, whose external character values determine the half-period sign.
The same vector simultaneously gives all coverage-driven two-power
conditions; no fundamental-unit computation is needed to enumerate its
possible signatures. -/
theorem fundamental_split_signature_data
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f) (ho : Odd f.x) :
    ∃ w : ι → F2, w ≠ 0 ∧
      (∀ i, (∑ j, internalEntry p i j * w j) = 0) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → (∀ i, q ≠ p i) →
        ((reducePell (primeProd univ p) q f)^(normOneOrder (primeProd univ p) q / 2) = 1 ↔
          (∑ j, charBit q (p j : ℤ) * w j) = 0) ∧
        (∀ s n : ℕ, 2^(s+1) ∣ normOneOrder (primeProd univ p) q →
          (∑ j, charBit q (p j : ℤ) * w j) ≠ 0 →
          (q : ℤ) ∣ (f^n).y → 2^s ∣ n) := by
  obtain ⟨z,u,v,hu,hv,h,hy⟩ := exists_positive_pell_split p hp hinj f hf.1 hf.2.1 ho
  have hbne : splitProd univ p z true ≠ 1 := by
    intro hb
    have he := even_index_of_true_split_eq_one p z hu hv hb h hf 1
      (by simpa using hy)
    exact (by decide : ¬ Even (1 : ℕ)) he
  refine ⟨fun i => splitBit (z i), ?_,
    fun i => internalEntry_sum_eq_zero p z i hp hinj h, ?_⟩
  · intro hw
    have hz : ∀ i, z i = false := by
      intro i
      have hi := congrFun hw i
      cases he : z i
      · rfl
      · simp [splitBit, he] at hi
    exact hbne (by simp [splitProd, hz])
  · intro q hqp hq2 hd
    letI : Fact q.Prime := ⟨hqp⟩
    have hc : ∀ i ∈ (univ : Finset ι), jacobiSym (p i : ℤ) q ≠ 0 :=
      fun i _ => prime_char_ne_zero (hp i) (hd i)
    have hD : jacobiSym (primeProd univ p) q ≠ 0 :=
      (charBit_prod q univ (fun i => (p i : ℤ)) hc).1
    have hb0 := splitProd_char_ne_zero q univ p z true hc
    have hB := splitProd_true_bit q univ p z hc
    have hnonneg (side : Bool) : 0 ≤ splitProd univ p z side := by
      unfold splitProd
      apply Finset.prod_nonneg
      intro i _
      split <;> positivity
    refine ⟨?_, ?_⟩
    · rw [← hB]
      exact pell_split_half_order_eq_one_iff q hq2 (splitProd_mul univ p z)
        (hnonneg false) (hnonneg true) h hD hb0 f hf.x_pos hy
    · intro s n hs hsig hdiv
      have hb : jacobiSym (splitProd univ p z true) q = -1 := by
        rcases (jacobiSym.trichotomy (splitProd univ p z true) q).resolve_left hb0 with hb | hb
        · exfalso
          apply hsig
          rw [← hB]
          simp [charBit, hb]
        · exact hb
      exact forced_two_power_of_pell_split q hq2 (splitProd_mul univ p z)
        (hnonneg false) (hnonneg true) h hD hb f hf.x_pos hy s n hs hdiv

#print axioms reducedSplitUnit_half_order_residue
#print axioms pell_split_half_order_eq_one_iff
#print axioms fundamental_split_signature_data

end PrimeComplete.Track2
