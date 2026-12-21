module

public import PrimeComplete.Track2.LehmerNormalization

@[expose] public section

/-! # Order 13 narrow complement certificates
Generated arithmetic data; every left inverse, prime fact and Hall
shortage is checked by ordinary Lean decision procedures. -/

namespace PrimeComplete.Track2.Order13

open Finset
open scoped Matrix BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

/-! Evaluate the prime cases by Euler's criterion. Keep the original
symbol for composite moduli, so the rewrite is unconditional. -/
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

private theorem short_of_powers (D : ℤ) (Q : Finset ℕ) (k s : ℕ)
    (h : (Q.filter fun q => 2^(k+2) ∣ normOneOrder D q).card < s-k) :
    (Q.filter fun q => k+1 ≤ doublingCapacity D q).card < s-k := by
  refine lt_of_le_of_lt (Finset.card_le_card ?_) h
  intro q hq
  obtain ⟨hmem,hc⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  by_cases hz : normOneOrder D q = 0
  · rw [hz]; exact dvd_zero _
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr
  unfold doublingCapacity at hc
  omega

private theorem matrix_ok {m : ℕ} {κ : Type} [Fintype κ]
    (B : Matrix (Fin m) κ F2) (A : Matrix κ (Fin m) F2)
    (h : ∀ i j, (∑ k, B i k * A k j) = (if i = j then (1 : F2) else 0)) :
    ∀ i j, (B * A) i j = (1 : Matrix (Fin m) (Fin m) F2) i j := by
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h i j

private theorem kernel_of_left_inverse {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι F2) (B : Matrix ι κ F2)
    (h : ∀ i j, (B * A) i j = (1 : Matrix ι ι F2) i j)
    (w : ι → F2) (hw : A *ᵥ w = 0) : w = 0 := by
  have he : B * A = 1 := by
    ext i j
    exact h i j
  have hmul := congrArg (fun v => B *ᵥ v) hw
  rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact hmul

private theorem certify_old {m : ℕ} (p : Fin m → ℕ) (Q : Finset ℕ)
    (s k : ℕ)
    (H : Finset ℕ) (B : Matrix (Fin m) (↥H ⊕ Fin m) F2)
    (hH : highTwoAdicComplement p Q s = H)
    (hp : ∀ i, (p i).Prime)
    (hinj : ∀ i j, p i = p j → i = j)
    (hQ : ∀ q : ↥Q, q.1.Prime)
    (hdisj : ∀ q : ↥Q, ∀ i, q.1 ≠ p i)
    (hleft : ∀ i j, (B * combinedMatrix p H) i j =
      (1 : Matrix (Fin m) (Fin m) F2) i j)
    (hpar : primeProd univ p % 4 ≠ 3)
    (hshort : (Q.filter fun q => k+1 ≤ doublingCapacity (primeProd univ p) q).card < s-k)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  subst H
  exact no_prime_complete_branch_of_capacity_shortage_mod_four p Q s k hp
    (fun {i j} h => hinj i j h) (fun q hq => hQ ⟨q,hq⟩)
    (fun q hq i => hdisj ⟨q,hq⟩ i)
    (kernel_of_left_inverse _ B hleft) hf hpar hshort

theorem no_branch_5766465705 :
    ∀ {f : Pell.Solution₁ (5766465705 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({23, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 5766465705 (f^n).y {23, 31, 37} := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,29,41]
  let Q : Finset ℕ := {23, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,0,1,0,0,1,0,1,0],![0,0,1,1,1,0,1,0,0],![1,0,0,1,0,1,1,0,0],![1,1,0,0,0,1,0,0,0],![0,1,0,1,0,0,0,1,0],![1,1,0,0,1,0,1,1,0],![1,1,1,0,1,1,0,0,0],![0,0,0,0,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,0,0,0,0,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 5766465705 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_5766465705

theorem no_branch_12057155565 :
    ∀ {f : Pell.Solution₁ (12057155565 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 12057155565 (f^n).y {11, 31, 37} := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,23,29,41]
  let Q : Finset ℕ := {11, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,1,1,0,0],![1,0,0,1,1,0,0,1,0],![1,1,0,1,0,0,1,0,0],![0,1,1,0,1,0,1,0,0],![0,1,1,0,0,1,0,0,0],![0,0,0,1,0,1,1,0,0],![0,0,1,1,1,0,1,1,0],![0,0,0,0,1,0,1,1,0],![0,1,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,0,1,1,1,1,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 12057155565 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_12057155565

theorem no_branch_12598876290 :
    ∀ {f : Pell.Solution₁ (12598876290 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 12598876290 (f^n).y {19, 31, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,23,29,37]
  let Q : Finset ℕ := {19, 31, 41}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,1,0,1,1],![0,1,1,1,1,1,0,0,0,0],![0,1,1,1,1,0,1,0,0,1],![0,0,0,1,1,0,0,1,1,0],![0,1,0,1,1,1,0,1,1,0],![0,1,1,0,0,0,0,1,1,1],![0,1,1,0,1,1,1,0,0,0],![0,1,1,0,1,0,1,1,1,0],![0,0,0,1,0,1,0,0,1,0],![0,1,0,1,0,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,0,0,0,1,1,1,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 12598876290 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_12598876290

theorem no_branch_14714429730 :
    ∀ {f : Pell.Solution₁ (14714429730 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({23, 29, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 14714429730 (f^n).y {23, 29, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,37,41]
  let Q : Finset ℕ := {23, 29, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,1,0,0,0],![0,0,0,0,1,0,1,0,1,0],![0,1,0,0,0,0,0,1,0,0],![0,1,1,1,0,0,1,1,1,0],![0,0,1,0,0,1,0,1,1,0],![0,1,1,0,0,0,1,0,0,0],![0,0,1,0,0,1,1,0,0,1],![0,0,0,1,1,0,0,0,1,0],![0,1,1,0,1,0,1,1,0,1],![0,1,1,1,0,1,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,0,1,0,0,0,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 14714429730 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_14714429730

theorem no_branch_15192762585 :
    ∀ {f : Pell.Solution₁ (15192762585 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 15192762585 (f^n).y {17, 19, 31} := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,23,29,37,41]
  let Q : Finset ℕ := {17, 19, 31}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,1,1,0,0,1,1,0,0],![0,1,0,1,0,0,0,0,0],![1,1,1,1,1,0,0,0,0],![0,1,0,1,0,0,1,1,0],![0,1,1,1,0,1,0,1,0],![1,1,0,0,0,0,0,1,0],![0,0,1,1,1,1,1,1,0],![0,0,1,0,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,1,0,0,0,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 15192762585 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_15192762585

theorem no_branch_15603377790 :
    ∀ {f : Pell.Solution₁ (15603377790 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 15603377790 (f^n).y {17, 31, 37} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,19,23,29,41]
  let Q : Finset ℕ := {17, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,1,1,1,0],![0,0,1,1,1,0,0,0,0,0],![0,0,0,0,0,1,1,0,0,1],![0,1,0,0,0,1,1,0,1,0],![0,0,0,0,0,1,1,1,0,0],![0,1,1,1,0,1,1,0,0,0],![0,1,1,1,0,0,1,1,1,0],![0,0,1,1,0,1,0,1,0,1],![0,1,1,1,1,1,0,0,0,1],![0,0,1,0,1,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,0,1,1,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 15603377790 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_15603377790

theorem no_branch_17098474965 :
    ∀ {f : Pell.Solution₁ (17098474965 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 17098474965 (f^n).y {7, 31, 41} := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,19,23,29,37]
  let Q : Finset ℕ := {7, 31, 41}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,0,1,0,0,0,0,1,0],![1,0,1,0,1,1,0,0,0],![1,0,1,1,1,0,1,1,0],![0,0,0,1,0,0,1,0,0],![0,1,1,0,1,0,0,0,0],![1,1,0,1,0,0,1,0,0],![0,1,0,0,1,1,0,1,0],![0,1,1,1,0,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,0,0,0,0,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 17098474965 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_17098474965

theorem no_branch_20404417110 :
    ∀ {f : Pell.Solution₁ (20404417110 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({13, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 20404417110 (f^n).y {13, 31, 37} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,19,23,29,41]
  let Q : Finset ℕ := {13, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,1,0,1,1,0],![0,0,1,1,1,0,0,0,0,0],![0,1,0,0,1,0,0,0,0,1],![0,1,0,0,0,0,0,1,1,0],![0,1,1,0,0,1,0,1,0,1],![0,0,0,1,0,1,1,0,1,1],![0,1,1,1,1,0,1,1,0,1],![0,0,1,1,1,0,1,0,1,0],![0,1,1,1,0,0,0,1,0,0],![0,0,0,0,1,1,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,1,1,1,1,0,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 20404417110 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_20404417110

theorem no_branch_20477201745 :
    ∀ {f : Pell.Solution₁ (20477201745 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 20477201745 (f^n).y {17, 19, 23} := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,29,31,37,41]
  let Q : Finset ℕ := {17, 19, 23}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,1,0,0,1,0,0,1,0],![1,1,0,0,1,1,0,1,0],![0,1,1,0,1,0,0,0,0],![0,1,1,1,1,0,1,1,0],![1,1,1,0,0,1,1,1,0],![0,1,0,1,0,1,0,0,0],![0,0,0,1,1,0,0,1,0],![0,0,1,0,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,1,0,1,1,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 20477201745 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_20477201745

theorem no_branch_22458866430 :
    ∀ {f : Pell.Solution₁ (22458866430 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 22458866430 (f^n).y {19, 23, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,29,37,41]
  let Q : Finset ℕ := {19, 23, 31}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,1,0,0,1,0],![0,0,1,0,1,1,1,1,0,0],![0,1,0,1,1,0,0,1,1,1],![0,1,0,1,0,0,0,0,1,0],![0,0,1,1,0,1,0,0,0,0],![0,1,1,0,1,1,1,0,0,1],![0,0,1,0,0,0,1,1,0,1],![0,0,0,0,0,1,1,0,1,1],![0,0,0,1,1,1,1,0,0,0],![0,0,1,0,1,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,0,1,0,1,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 22458866430 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_22458866430

theorem no_branch_24007753770 :
    ∀ {f : Pell.Solution₁ (24007753770 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 24007753770 (f^n).y {19, 23, 29} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,31,37,41]
  let Q : Finset ℕ := {19, 23, 29}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,0,1,0,1],![0,1,0,1,0,0,0,0,1,0],![0,1,1,1,1,1,0,0,0,0],![0,1,1,1,1,0,0,1,1,1],![0,0,0,1,1,0,0,1,1,0],![0,1,0,1,0,1,0,0,0,1],![0,1,0,0,0,0,1,1,1,0],![0,1,1,1,0,1,0,1,1,1],![0,1,0,1,1,1,1,1,1,1],![0,0,1,0,0,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![1,1,0,1,0,1,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 24007753770 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_24007753770

theorem no_branch_24114311130 :
    ∀ {f : Pell.Solution₁ (24114311130 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 24114311130 (f^n).y {11, 31, 37} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,17,19,23,29,41]
  let Q : Finset ℕ := {11, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,1,0,1,1,0],![0,0,1,0,0,1,1,1,0,1],![0,0,1,1,1,0,1,1,1,0],![0,1,1,1,1,0,1,1,0,1],![0,0,0,0,1,0,1,1,0,0],![0,0,1,1,1,0,1,0,1,1],![0,0,1,1,0,0,1,1,0,1],![0,1,0,0,1,0,0,0,0,1],![0,1,0,1,1,1,1,0,1,1],![0,1,1,1,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,0,1,1,1,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 24114311130 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_24114311130

theorem no_branch_25101086010 :
    ∀ {f : Pell.Solution₁ (25101086010 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 25101086010 (f^n).y {17, 23, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,19,29,37,41]
  let Q : Finset ℕ := {17, 23, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,1,0,0,0],![0,0,1,1,1,0,0,0,0,0],![0,0,0,1,0,1,0,0,1,1],![0,1,0,0,1,1,1,0,0,1],![0,1,0,0,0,1,1,1,0,1],![0,1,1,0,0,1,1,1,1,0],![0,1,1,1,0,1,0,1,0,0],![0,0,1,0,0,0,1,1,1,1],![0,0,1,1,1,0,1,1,0,0],![0,0,1,0,1,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,0,0,1,1,1,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 25101086010 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_25101086010

theorem no_branch_33578000610 :
    ∀ {f : Pell.Solution₁ (33578000610 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({13, 17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 33578000610 (f^n).y {13, 17, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,19,23,29,31,37]
  let Q : Finset ℕ := {13, 17, 41}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,1,0,0,1],![0,0,1,1,1,0,0,1,1,1],![0,0,0,0,0,0,0,1,1,1],![0,0,1,1,0,1,1,1,0,1],![0,1,0,1,1,1,1,1,0,0],![0,0,1,0,1,0,0,1,0,1],![0,1,0,1,0,1,1,1,1,1],![0,1,1,1,0,0,1,1,0,1],![0,0,1,1,0,1,1,0,0,0],![0,1,0,0,0,0,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,0,0,1,0,0,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 33578000610 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_33578000610

theorem no_branch_40507291110 :
    ∀ {f : Pell.Solution₁ (40507291110 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 40507291110 (f^n).y {7, 29, 37} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {7, 29, 37}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,0,1,0,1,0],![0,1,0,0,1,0,0,1,0,1],![0,1,1,1,1,0,0,1,1,0],![0,0,0,0,1,0,1,1,1,0],![0,1,1,1,1,1,0,0,1,0],![0,1,1,0,0,1,0,0,1,1],![0,1,0,0,1,1,0,1,1,1],![0,1,0,1,1,0,1,0,0,0],![0,1,1,1,0,0,1,0,0,1],![0,0,0,1,0,1,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![1,1,1,0,0,1,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 40507291110 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_40507291110

theorem no_branch_40954403490 :
    ∀ {f : Pell.Solution₁ (40954403490 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 40954403490 (f^n).y {17, 19, 23} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,29,31,37,41]
  let Q : Finset ℕ := {17, 19, 23}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,1,1,0,0,1],![0,1,1,0,1,1,0,1,0,0],![0,1,1,1,1,1,1,0,1,1],![0,1,1,1,1,1,0,0,0,0],![0,0,1,0,0,0,1,1,0,0],![0,1,1,0,1,0,0,1,1,1],![0,1,0,0,0,1,1,0,1,0],![0,1,1,1,0,1,1,1,0,0],![0,1,1,0,0,0,0,0,0,1],![0,0,0,1,1,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,0,0,1,1,1,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 40954403490 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_40954403490

theorem no_branch_41237498445 :
    ∀ {f : Pell.Solution₁ (41237498445 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 41237498445 (f^n).y {7, 17, 31} := by
  let p : Fin 9 → ℕ := ![3,5,11,13,19,23,29,37,41]
  let Q : Finset ℕ := {7, 17, 31}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,0],![1,0,0,1,0,0,0,1,0],![0,1,0,1,1,0,0,1,0],![0,1,1,0,1,0,1,1,0],![0,0,1,1,1,0,0,0,0],![0,1,1,0,0,0,1,0,0],![0,0,1,1,0,1,1,1,0],![1,0,0,1,0,1,1,0,0],![0,0,0,1,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,1,1,0,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 41237498445 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_41237498445

theorem no_branch_42815967285 :
    ∀ {f : Pell.Solution₁ (42815967285 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 42815967285 (f^n).y {11, 17, 19} := by
  let p : Fin 9 → ℕ := ![3,5,7,13,23,29,31,37,41]
  let Q : Finset ℕ := {11, 17, 19}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,1,0,1,1,0],![1,0,1,1,0,0,1,1,0],![1,0,1,0,1,0,0,1,0],![1,0,0,0,0,1,0,1,0],![0,1,0,0,0,1,1,0,0],![0,1,0,1,1,0,0,0,0],![0,0,1,1,1,0,1,1,0],![0,0,0,1,0,0,1,0,0],![1,0,1,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,1,0,0,1,1,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 42815967285 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_42815967285

theorem no_branch_44409613710 :
    ∀ {f : Pell.Solution₁ (44409613710 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({13, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 44409613710 (f^n).y {13, 17, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,19,23,29,37,41]
  let Q : Finset ℕ := {13, 17, 31}
  let H : Finset ℕ := {17, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,0,1,1,0],![0,1,0,1,1,1,1,1,0,0],![0,1,0,0,0,1,1,1,1,1],![0,1,1,0,1,1,0,0,0,1],![0,0,0,1,0,1,1,0,1,1],![0,1,0,1,0,0,1,0,1,0],![0,1,1,1,1,0,0,0,1,1],![0,1,0,0,0,0,0,1,0,1],![0,1,1,0,1,1,0,1,1,1],![0,0,1,1,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,0,0,1,0,0,1,1,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 44409613710 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_44409613710

theorem no_branch_51177504378 :
    ∀ {f : Pell.Solution₁ (51177504378 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 51177504378 (f^n).y {5, 29, 41} := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,23,31,37]
  let Q : Finset ℕ := {5, 29, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,0,0,1,1],![0,1,0,0,0,0,1,0,1,0],![0,1,1,1,0,0,0,1,1,0],![0,1,1,0,1,0,1,0,0,1],![0,1,1,1,1,1,1,1,0,0],![0,0,0,0,1,0,1,0,0,0],![0,0,1,0,1,1,0,0,0,1],![0,1,0,1,1,0,1,0,0,0],![0,0,1,1,1,0,1,1,1,1],![0,0,1,1,1,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![0,0,1,1,0,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 51177504378 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_51177504378

theorem no_branch_52484088930 :
    ∀ {f : Pell.Solution₁ (52484088930 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 52484088930 (f^n).y {11, 17, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,19,23,29,37,41]
  let Q : Finset ℕ := {11, 17, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,0,0,1,1,0],![0,0,0,1,1,0,0,1,0,1],![0,1,0,0,1,0,0,1,1,1],![0,1,0,1,1,0,1,0,0,1],![0,0,0,0,0,1,0,1,0,0],![0,0,0,0,1,1,1,0,0,0],![0,0,1,1,1,0,0,0,0,0],![0,0,0,0,0,0,1,1,1,1],![0,0,1,0,0,1,1,1,1,0],![0,1,0,0,1,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,0,0,0,0,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 52484088930 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_52484088930

theorem no_branch_53925959505 :
    ∀ {f : Pell.Solution₁ (53925959505 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 13, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 53925959505 (f^n).y {7, 13, 31} := by
  let p : Fin 9 → ℕ := ![3,5,11,17,19,23,29,37,41]
  let Q : Finset ℕ := {7, 13, 31}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,0],![0,1,1,1,0,1,1,0,0],![1,1,1,0,0,1,0,0,0],![1,0,0,0,0,0,1,1,0],![1,0,0,0,0,1,0,1,0],![1,0,0,0,1,1,0,0,0],![0,1,1,0,1,1,0,1,0],![1,0,0,1,0,0,0,0,0],![1,0,1,0,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,0,0,1,0,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 53925959505 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_53925959505

theorem no_branch_55795023570 :
    ∀ {f : Pell.Solution₁ (55795023570 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 55795023570 (f^n).y {7, 19, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {7, 19, 41}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,1,1,1],![0,0,0,1,1,1,1,1,1,1],![0,0,1,0,0,1,1,0,0,1],![0,1,0,0,0,0,0,1,1,0],![0,0,1,0,1,0,1,1,1,1],![0,0,0,1,1,0,1,1,0,1],![0,1,0,0,0,0,1,0,0,1],![0,0,0,1,0,0,0,0,1,1],![0,0,0,0,1,0,0,1,0,0],![0,0,1,1,1,1,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,1,1,1,1,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 55795023570 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_55795023570

theorem no_branch_57082601037 :
    ∀ {f : Pell.Solution₁ (57082601037 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 13, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 57082601037 (f^n).y {5, 13, 41} := by
  let p : Fin 9 → ℕ := ![3,7,11,17,19,23,29,31,37]
  let Q : Finset ℕ := {5, 13, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,1,0],![1,1,1,0,0,1,0,1,0],![0,1,1,1,1,1,0,1,0],![0,0,1,1,1,0,1,1,0],![1,0,1,0,1,0,1,0,0],![1,0,0,1,0,0,1,0,0],![0,0,1,1,0,1,1,1,0],![1,0,1,1,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,0,1,0,0,1,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 57082601037 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_57082601037

theorem no_branch_60959780310 :
    ∀ {f : Pell.Solution₁ (60959780310 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 60959780310 (f^n).y {7, 23, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,19,29,37,41]
  let Q : Finset ℕ := {7, 23, 31}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,1,1,1,0,1],![0,1,1,1,0,0,0,0,1,1],![0,1,0,1,0,1,1,0,1,1],![0,0,1,0,1,0,0,1,1,0],![0,1,0,0,0,0,1,0,0,0],![0,1,1,0,1,0,0,0,1,0],![0,0,1,1,0,1,0,0,0,0],![0,1,0,0,0,1,1,1,1,0],![0,0,1,0,0,0,1,1,1,1],![0,1,1,0,1,1,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,1,0,1,1,0,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 60959780310 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_60959780310

theorem no_branch_62359143990 :
    ∀ {f : Pell.Solution₁ (62359143990 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 62359143990 (f^n).y {7, 17, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,19,23,29,31,37]
  let Q : Finset ℕ := {7, 17, 41}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,0,1,0,1,0],![0,0,1,1,0,0,0,0,1,0],![0,0,1,1,1,0,0,1,1,0],![0,0,0,1,1,1,0,0,1,1],![0,0,0,1,1,0,1,1,0,1],![0,1,1,1,1,1,1,1,1,0],![0,0,0,0,1,1,0,1,0,1],![0,0,0,0,0,0,1,0,1,0],![0,1,1,0,1,1,0,1,1,1],![0,1,0,1,0,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,1,0,1,0,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 62359143990 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_62359143990

theorem no_branch_67282234305 :
    ∀ {f : Pell.Solution₁ (67282234305 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 67282234305 (f^n).y {7, 17, 19} := by
  let p : Fin 9 → ℕ := ![3,5,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {7, 17, 19}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,0,0,0,0],![1,0,0,1,0,0,0,1,0],![0,1,1,1,1,0,1,0,0],![1,1,0,1,1,1,1,0,0],![1,0,0,1,0,1,0,1,0],![1,0,1,1,0,0,1,1,0],![1,0,0,0,1,0,1,1,0],![1,1,1,0,0,0,1,1,0],![0,1,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,1,1,1,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 67282234305 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_67282234305

theorem no_branch_73793418270 :
    ∀ {f : Pell.Solution₁ (73793418270 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 73793418270 (f^n).y {7, 19, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {7, 19, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,0,0,1],![0,1,0,0,1,0,1,1,1,1],![0,1,0,0,0,1,1,1,0,1],![0,0,0,0,0,0,1,1,1,1],![0,1,1,1,0,1,0,1,0,0],![0,1,1,1,0,0,0,0,1,0],![0,1,1,0,0,0,0,1,1,0],![0,1,1,1,1,0,1,1,1,0],![0,1,0,1,0,1,1,1,1,0],![0,0,1,1,0,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,1,0,1,1,0,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 73793418270 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_73793418270

theorem no_branch_78113032998 :
    ∀ {f : Pell.Solution₁ (78113032998 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 78113032998 (f^n).y {5, 19, 41} := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {5, 19, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,0,0,0],![0,0,1,0,0,1,0,1,0,1],![0,1,0,0,0,1,1,1,1,0],![0,0,0,0,0,0,1,1,0,1],![0,1,1,0,1,0,1,0,0,0],![0,0,0,0,0,0,0,1,1,1],![0,1,1,1,1,1,1,0,1,1],![0,0,0,0,1,0,1,0,0,1],![0,0,1,0,1,0,0,1,0,0],![0,0,1,1,1,0,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![0,0,1,1,1,0,1,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 78113032998 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_78113032998

theorem no_branch_82474996890 :
    ∀ {f : Pell.Solution₁ (82474996890 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 82474996890 (f^n).y {7, 17, 31} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,19,23,29,37,41]
  let Q : Finset ℕ := {7, 17, 31}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,1,1,1],![0,1,0,0,1,0,1,0,0,1],![0,1,0,0,0,0,1,1,0,1],![0,0,0,0,0,0,1,1,1,1],![0,1,0,0,0,1,1,0,0,0],![0,1,1,1,0,1,0,0,0,1],![0,1,1,0,1,0,0,0,1,0],![0,1,0,0,0,0,0,0,1,1],![0,1,0,1,1,1,1,0,0,1],![0,0,1,1,1,0,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![1,1,1,0,0,0,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 82474996890 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_82474996890

theorem no_branch_85631934570 :
    ∀ {f : Pell.Solution₁ (85631934570 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 85631934570 (f^n).y {11, 17, 19} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,23,29,31,37,41]
  let Q : Finset ℕ := {11, 17, 19}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,0,1,1,1,0],![0,1,1,0,1,1,0,1,1,1],![0,0,1,1,1,1,0,1,0,1],![0,1,1,1,1,1,0,0,1,1],![0,0,1,1,0,1,1,1,0,0],![0,0,1,1,1,0,0,0,0,0],![0,0,1,0,0,1,1,0,0,1],![0,1,1,0,1,1,1,1,0,0],![0,1,0,0,0,1,0,1,1,0],![0,0,0,1,1,0,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,1,0,0,1,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 85631934570 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 1 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_85631934570

theorem no_branch_88419140810 :
    ∀ {f : Pell.Solution₁ (88419140810 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 88419140810 (f^n).y {3, 31, 37} := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,23,29,41]
  let Q : Finset ℕ := {3, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,0,0,1,1,1],![0,0,1,1,1,1,0,0,0,1],![0,1,1,1,1,0,1,1,0,1],![0,1,1,1,0,0,0,0,0,0],![0,0,0,1,1,0,1,1,1,1],![0,1,1,0,1,0,0,1,0,1],![0,1,0,1,1,1,1,1,0,1],![0,0,1,0,0,1,0,0,0,1],![0,0,1,0,0,1,1,0,1,1],![0,0,1,1,0,0,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,1,1,0,1,0,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 88419140810 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_88419140810

theorem no_branch_103310785578 :
    ∀ {f : Pell.Solution₁ (103310785578 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 103310785578 (f^n).y {5, 19, 31} := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {5, 19, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,1,1,0,1,1],![0,0,0,1,1,1,1,1,1,0],![0,1,1,1,0,0,0,1,1,1],![0,0,1,1,1,0,0,1,1,1],![0,1,0,1,1,1,0,0,1,1],![0,0,1,1,1,0,1,1,1,0],![0,1,1,0,0,0,1,0,1,0],![0,0,1,1,0,0,0,0,1,0],![0,0,0,1,0,0,1,1,0,0],![0,0,1,0,1,0,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,0,1,1,0,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 103310785578 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_103310785578

theorem no_branch_125154365910 :
    ∀ {f : Pell.Solution₁ (125154365910 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({11, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 125154365910 (f^n).y {11, 13, 17} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,19,23,29,31,37,41]
  let Q : Finset ℕ := {11, 13, 17}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,1,1,0],![0,1,0,0,1,1,1,0,1,0],![0,0,0,1,1,1,1,0,0,0],![0,0,0,1,1,0,0,1,1,1],![0,1,0,1,1,1,0,1,0,0],![0,1,1,0,0,1,0,1,0,1],![0,0,0,0,1,0,1,0,0,0],![0,0,0,1,1,0,1,1,0,1],![0,0,1,1,1,0,1,1,1,0],![0,0,0,0,0,1,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,1,0,1,1,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 125154365910 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_125154365910

theorem no_branch_137669802501 :
    ∀ {f : Pell.Solution₁ (137669802501 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 137669802501 (f^n).y {5, 13, 17} := by
  let p : Fin 9 → ℕ := ![3,7,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 13, 17}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,0],![0,0,1,1,0,0,1,1,0],![1,1,1,1,0,0,1,0,0],![1,0,0,1,1,1,0,1,0],![1,1,0,1,0,0,0,1,0],![0,1,1,1,1,0,1,1,0],![0,0,1,1,0,1,1,0,0],![1,0,0,0,0,1,0,1,0],![0,0,0,0,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,1,1,1,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 137669802501 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 1 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_137669802501

theorem no_branch_140207494713 :
    ∀ {f : Pell.Solution₁ (140207494713 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 7, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 140207494713 (f^n).y {5, 7, 31} := by
  let p : Fin 9 → ℕ := ![3,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {5, 7, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,1,0,1,0],![0,0,1,0,1,1,0,0,0],![1,0,1,0,0,0,0,1,0],![1,1,0,1,0,1,1,1,0],![1,1,0,1,1,0,0,0,0],![1,0,0,1,0,1,0,1,0],![1,0,0,0,1,0,0,0,0],![1,0,1,1,0,0,1,0,0],![0,1,1,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,0,0,0,1,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 140207494713 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_140207494713

theorem no_branch_142239487390 :
    ∀ {f : Pell.Solution₁ (142239487390 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 142239487390 (f^n).y {3, 23, 31} := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,29,37,41]
  let Q : Finset ℕ := {3, 23, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,0,1,0,1],![0,0,0,1,1,1,1,0,1,1],![0,0,0,0,0,0,1,1,0,1],![0,1,1,1,0,0,0,0,0,0],![0,0,0,0,0,1,1,0,1,1],![0,0,0,1,0,0,1,0,0,1],![0,0,1,0,0,1,1,1,0,1],![0,1,0,0,0,0,0,0,1,1],![0,0,1,0,0,1,0,0,0,1],![0,0,0,0,1,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,0,1,0,1,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 142239487390 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_142239487390

theorem no_branch_196671146430 :
    ∀ {f : Pell.Solution₁ (196671146430 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 196671146430 (f^n).y {7, 13, 17} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {7, 13, 17}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,0,1,1,0],![0,0,1,1,0,1,1,1,1,0],![0,0,0,0,1,1,1,1,0,1],![0,0,0,0,1,0,1,0,0,0],![0,1,1,1,0,0,1,1,0,1],![0,0,0,1,1,0,1,1,1,0],![0,1,0,0,1,1,1,0,1,0],![0,1,0,0,1,1,0,0,0,0],![0,1,1,0,1,0,0,1,1,0],![0,1,0,0,0,0,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,0,0,0,1,1,1,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 196671146430 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_196671146430

theorem no_branch_218257003965 :
    ∀ {f : Pell.Solution₁ (218257003965 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 218257003965 (f^n).y {17, 41} := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,19,23,29,31,37]
  let Q : Finset ℕ := {17, 41}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,0,1,0],![0,1,1,0,1,1,0,0,1,0],![1,0,0,0,1,1,0,1,1,0],![0,0,1,1,0,0,1,1,0,0],![1,1,1,0,0,0,0,1,1,0],![1,1,0,1,0,1,1,1,1,0],![0,0,1,1,0,1,1,1,1,0],![1,0,0,1,1,0,0,0,1,0],![0,0,0,0,1,0,1,0,0,0],![0,0,0,0,0,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,0,1,1,0,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 218257003965 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_218257003965

theorem no_branch_251654477690 :
    ∀ {f : Pell.Solution₁ (251654477690 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 13, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 251654477690 (f^n).y {3, 13, 31} := by
  let p : Fin 10 → ℕ := ![2,5,7,11,17,19,23,29,37,41]
  let Q : Finset ℕ := {3, 13, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,1,0,1,1,1,0,0,1,1],![0,1,1,1,0,0,0,0,0,0],![0,0,0,0,0,0,1,1,1,1],![0,1,1,1,1,0,0,1,1,0],![0,1,0,1,0,0,0,1,1,0],![0,0,0,1,1,0,1,1,0,1],![0,1,1,1,1,1,1,1,0,1],![0,0,0,1,1,1,1,0,0,1],![0,0,1,0,0,1,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,1,0,1,0,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 251654477690 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_251654477690

theorem no_branch_275339605002 :
    ∀ {f : Pell.Solution₁ (275339605002 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 275339605002 (f^n).y {5, 13, 17} := by
  let p : Fin 10 → ℕ := ![2,3,7,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 13, 17}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,0,0,0],![0,1,0,0,0,0,1,0,0,1],![0,1,1,1,1,1,0,0,1,1],![0,0,0,0,1,0,1,0,0,0],![0,1,1,0,0,0,1,1,0,1],![0,1,0,0,0,1,0,1,1,0],![0,1,0,1,1,0,0,0,1,1],![0,1,1,1,0,0,1,0,1,0],![0,1,0,1,0,1,0,0,0,0],![0,0,0,0,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,1,1,0,0,1,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 275339605002 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_275339605002

theorem no_branch_348112429665 :
    ∀ {f : Pell.Solution₁ (348112429665 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 348112429665 (f^n).y {19, 23} := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,29,31,37,41]
  let Q : Finset ℕ := {19, 23}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,0,0,0,0,1,0],![1,0,1,1,1,0,0,1,1,0],![1,1,0,0,1,0,0,1,0,0],![0,0,0,1,1,0,0,0,1,0],![1,1,1,1,1,0,0,0,0,0],![1,1,0,1,1,0,1,0,0,0],![1,0,1,0,1,1,0,0,1,0],![1,0,0,0,0,1,0,1,1,0],![1,0,1,1,0,0,1,0,0,0],![0,1,0,1,0,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![1,1,1,0,0,1,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 348112429665 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_348112429665

theorem no_branch_353368482610 :
    ∀ {f : Pell.Solution₁ (353368482610 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 7, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 353368482610 (f^n).y {3, 7, 41} := by
  let p : Fin 10 → ℕ := ![2,5,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {3, 7, 41}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,1,0,1,1,0],![0,1,0,1,0,1,1,0,0,1],![0,1,1,0,0,0,0,0,1,0],![0,0,0,1,1,0,0,1,1,0],![0,1,0,0,0,1,1,1,0,1],![0,0,0,1,1,0,0,0,0,1],![0,1,1,0,0,1,1,0,1,1],![0,0,1,0,0,0,1,1,0,0],![0,0,0,1,0,0,0,0,1,1],![0,1,1,0,1,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![1,1,1,0,1,1,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 353368482610 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_353368482610

theorem no_branch_357520873710 :
    ∀ {f : Pell.Solution₁ (357520873710 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({23, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 357520873710 (f^n).y {23, 37} := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,17,19,29,31,41]
  let Q : Finset ℕ := {23, 37}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,0,1,1,0,1],![0,1,1,0,0,1,0,0,1,1,1],![0,1,0,1,1,0,1,1,1,1,0],![0,1,1,1,0,0,1,0,0,1,1],![0,0,1,0,1,1,0,1,0,1,1],![0,1,0,0,0,0,1,0,1,0,1],![0,1,1,0,1,1,1,0,0,1,0],![0,1,1,0,1,0,1,0,1,0,0],![0,1,1,0,0,1,0,1,0,0,1],![0,1,1,1,0,0,0,1,1,1,0],![0,0,0,1,1,0,0,0,1,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![1,1,0,0,0,0,0,1,1,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 357520873710 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_357520873710

theorem no_branch_390565164990 :
    ∀ {f : Pell.Solution₁ (390565164990 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 390565164990 (f^n).y {19, 41} := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {19, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,1,1,1,0,1],![0,1,0,0,0,0,1,1,0,1,1],![0,0,1,0,0,0,1,1,1,0,0],![0,1,0,1,0,0,0,1,0,0,1],![0,1,0,1,0,0,0,0,1,1,0],![0,1,1,0,1,1,1,0,0,1,0],![0,0,1,1,0,1,0,1,0,1,0],![0,1,0,0,0,1,1,1,0,1,0],![0,0,0,1,1,0,0,1,1,0,0],![0,0,1,0,1,0,1,1,1,1,1],![0,0,0,1,0,1,1,0,0,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,0,1,0,0,0,1,1,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 390565164990 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_390565164990

theorem no_branch_436514007930 :
    ∀ {f : Pell.Solution₁ (436514007930 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 436514007930 (f^n).y {17, 41} := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,19,23,29,31,37]
  let Q : Finset ℕ := {17, 41}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,1,0,0,0,0],![0,0,0,0,0,1,0,0,1,1,0],![0,0,1,0,1,0,0,1,1,1,1],![0,0,1,0,0,1,1,1,1,1,0],![0,0,0,1,0,1,0,1,0,1,1],![0,0,0,0,1,1,1,0,0,1,1],![0,1,1,1,0,0,1,0,0,0,1],![0,0,1,0,1,1,1,1,0,0,0],![0,0,0,1,1,0,0,1,1,0,0],![0,1,0,0,0,0,0,1,0,1,1],![0,1,1,0,1,0,0,0,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,1,1,0,0,0,1,0,0,1,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 436514007930 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_436514007930

theorem no_branch_516553927890 :
    ∀ {f : Pell.Solution₁ (516553927890 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 516553927890 (f^n).y {19, 31} := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {19, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,1,1,0,0,1,1],![0,0,1,1,1,0,0,0,0,0,0],![0,0,1,0,0,0,1,1,1,0,1],![0,0,1,0,1,0,1,0,0,0,0],![0,1,1,1,1,1,1,0,1,1,0],![0,0,1,0,1,0,0,0,1,1,0],![0,0,1,1,0,1,0,1,0,0,1],![0,1,1,0,1,0,0,1,0,1,1],![0,1,1,1,0,0,0,1,0,0,0],![0,1,0,0,0,0,1,1,0,1,0],![0,0,0,1,0,1,1,0,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,0,0,0,0,1,0,0,1,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 516553927890 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_516553927890

theorem no_branch_701037473565 :
    ∀ {f : Pell.Solution₁ (701037473565 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 701037473565 (f^n).y {7, 31} := by
  let p : Fin 10 → ℕ := ![3,5,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {7, 31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,0,1,0,1,0],![1,1,1,0,0,0,1,0,0,0],![0,0,1,1,1,1,1,0,1,0],![1,1,1,1,0,0,0,1,1,0],![1,1,1,1,1,0,0,0,0,0],![1,0,1,0,1,1,1,0,1,0],![1,1,0,1,1,0,0,1,0,0],![1,0,0,1,1,1,0,0,1,0],![1,0,0,0,1,0,0,0,0,0],![0,0,0,1,1,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,0,0,1,1,1,0,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 701037473565 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_701037473565

theorem no_branch_852241634530 :
    ∀ {f : Pell.Solution₁ (852241634530 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 7, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 852241634530 (f^n).y {3, 7, 17} := by
  let p : Fin 10 → ℕ := ![2,5,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 7, 17}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,0,1,0,1,1],![0,0,1,1,0,0,1,1,1,1],![0,0,1,1,0,1,1,0,1,0],![0,0,1,0,0,0,0,1,1,1],![0,0,0,0,1,0,1,0,0,1],![0,1,0,0,0,1,1,1,0,1],![0,0,0,1,1,1,0,1,0,1],![0,1,1,0,0,1,0,0,0,1],![0,1,0,0,1,1,0,0,0,1],![0,1,1,1,1,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![1,1,1,1,0,1,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 852241634530 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_852241634530

theorem no_branch_1060105447830 :
    ∀ {f : Pell.Solution₁ (1060105447830 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 1060105447830 (f^n).y {7, 41} := by
  let p : Fin 11 → ℕ := ![2,3,5,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {7, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,1,0,0,0],![0,0,0,0,1,0,0,0,0,1,1],![0,0,0,1,0,1,1,1,1,0,1],![0,1,1,0,1,0,0,1,0,1,1],![0,1,0,0,0,1,0,0,1,0,0],![0,0,1,0,1,1,1,1,0,1,1],![0,0,1,1,0,0,1,0,1,1,0],![0,1,0,1,0,0,0,0,1,1,1],![0,0,1,1,1,0,0,0,0,0,1],![0,1,0,1,0,1,1,1,0,1,1],![0,1,1,0,0,0,1,0,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![0,0,1,1,1,0,0,1,1,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1060105447830 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_1060105447830

theorem no_branch_1789707432513 :
    ∀ {f : Pell.Solution₁ (1789707432513 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({5, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 1789707432513 (f^n).y {5, 17} := by
  let p : Fin 10 → ℕ := ![3,7,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 17}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,0,0,0,0,0],![1,0,1,1,1,0,1,0,0,0],![0,1,0,0,1,1,1,0,0,0],![1,0,0,0,0,0,1,0,1,0],![1,1,1,0,0,1,1,1,1,0],![1,0,0,1,1,0,0,1,0,0],![1,1,0,0,0,1,1,0,1,0],![1,0,1,1,0,1,0,0,1,0],![1,0,0,0,1,1,1,0,1,0],![0,0,1,1,1,0,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,1,1,0,0,1,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1789707432513 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 3 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_1789707432513

theorem no_branch_2473579378270 :
    ∀ {f : Pell.Solution₁ (2473579378270 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 2473579378270 (f^n).y {3, 41} := by
  let p : Fin 11 → ℕ := ![2,5,7,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {3, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,0,0],![0,1,1,1,0,0,0,0,0,1,0],![0,0,0,0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,1,1,0,1],![0,1,1,1,0,1,1,0,1,0,0],![0,0,0,0,1,1,0,0,1,1,0],![0,1,0,1,0,1,1,0,0,1,1],![0,0,0,1,1,1,1,1,0,0,1],![0,0,1,0,1,1,1,1,0,0,0],![0,1,1,1,1,1,0,0,0,1,1],![0,0,1,1,0,1,1,1,1,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,0,1,1,1,0,1,0,1,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 2473579378270 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_2473579378270

theorem no_branch_2897621557402 :
    ∀ {f : Pell.Solution₁ (2897621557402 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({3, 5, 7} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 2897621557402 (f^n).y {3, 5, 7} := by
  let p : Fin 10 → ℕ := ![2,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 7}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,0,0,0,1],![0,0,1,1,1,1,0,0,0,0],![0,1,0,0,0,1,0,0,1,0],![0,1,1,1,0,0,1,0,1,0],![0,1,1,1,1,1,0,1,1,1],![0,1,0,1,1,1,0,1,0,0],![0,1,0,1,0,0,0,0,1,0],![0,1,1,0,1,1,0,0,1,1],![0,1,1,0,1,0,1,0,0,1],![0,0,1,0,0,1,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,1,0,1,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 2897621557402 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_2897621557402

theorem no_branch_3951302123730 :
    ∀ {f : Pell.Solution₁ (3951302123730 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 3951302123730 (f^n).y {7, 11} := by
  let p : Fin 11 → ℕ := ![2,3,5,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {7, 11}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,0,1,0,1,1],![0,1,0,1,0,0,1,0,0,0,1],![0,0,0,1,0,1,0,1,1,1,0],![0,1,0,0,1,0,0,1,0,0,1],![0,1,0,1,0,1,0,1,1,0,0],![0,0,0,1,1,0,0,1,1,0,1],![0,0,1,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,1,0,1,1],![0,0,0,1,0,1,1,0,1,0,0],![0,1,1,0,1,0,1,1,1,1,1],![0,1,0,1,0,1,0,0,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,1,0,0,0,1,0,0,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 3951302123730 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 2 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_3951302123730

theorem no_branch_9814524629910 :
    ∀ {f : Pell.Solution₁ (9814524629910 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 9814524629910 (f^n).y {31} := by
  let p : Fin 12 → ℕ := ![2,3,5,7,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {31}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 12) (↥H ⊕ Fin 12) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,1,1,0,0,0,0],![0,1,1,0,1,1,1,0,0,0,0,0],![0,1,1,1,0,1,0,0,0,0,1,1],![0,1,1,1,1,0,1,1,0,0,0,1],![0,0,1,0,1,1,0,1,0,0,0,1],![0,1,0,1,0,1,0,0,1,0,0,1],![0,1,1,1,1,0,0,0,1,1,0,0],![0,1,1,1,1,1,0,0,0,0,0,0],![0,1,0,0,0,0,1,0,1,0,1,0],![0,1,0,0,1,0,0,1,0,0,1,1],![0,1,1,0,0,1,0,0,1,1,0,1],![0,0,1,0,0,0,0,1,0,1,1,1]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,1,1,1,1,0,1,0,1,0,1,0] : Fin 12 → F2) i else 0
  have hprod : primeProd univ p = 9814524629910 := by decide
  rw [← hprod]
  intro f hf
  exact certify_old p Q 4 0 H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_9814524629910


/-! The six additional exclusions have a one-dimensional internal
kernel. Adjoining a single coordinate row gives an explicit left
inverse. Each unique signature prevents a primitive divisor at a
specific required power of two. -/

private def augmentedInternal {m : ℕ} (p : Fin m → ℕ) (k : Fin m) :
    Matrix (Fin m ⊕ Unit) (Fin m) F2 :=
  fun r j => match r with
    | Sum.inl i => internalEntry p i j
    | Sum.inr _ => if j = k then 1 else 0

private theorem augmented_mulVec {m : ℕ} (p : Fin m → ℕ) (k : Fin m)
    (w : Fin m → F2) (hw : ∀ i, (∑ j, internalEntry p i j * w j) = 0) :
    augmentedInternal p k *ᵥ w = fun r => match r with
      | Sum.inl _ => 0
      | Sum.inr _ => w k := by
  funext r
  cases r with
  | inl i =>
    exact hw i
  | inr u =>
    change (∑ j, (if j = k then (1 : F2) else 0) * w j) = w k
    simp [ite_mul]

private theorem unique_nonzero_internal_kernel {m : ℕ}
    (p : Fin m → ℕ) (k : Fin m)
    (B : Matrix (Fin m) (Fin m ⊕ Unit) F2)
    (hleft : ∀ i j, (B * augmentedInternal p k) i j =
      (1 : Matrix (Fin m) (Fin m) F2) i j)
    (v : Fin m → F2) (hv : ∀ i, (∑ j, internalEntry p i j * v j) = 0)
    (hvk : v k = 1) (w : Fin m → F2) (hw : w ≠ 0)
    (hi : ∀ i, (∑ j, internalEntry p i j * w j) = 0) : w = v := by
  have hwk : w k ≠ 0 := by
    intro he
    apply hw
    apply kernel_of_left_inverse (augmentedInternal p k) B hleft
    rw [augmented_mulVec p k w hi]
    funext r
    cases r <;> simp [he]
  have hw1 : w k = 1 :=
    (by decide : ∀ x : F2, x ≠ 0 → x = 1) _ hwk
  have he : augmentedInternal p k *ᵥ w = augmentedInternal p k *ᵥ v := by
    rw [augmented_mulVec p k w hi, augmented_mulVec p k v hv, hw1, hvk]
  have hmat : B * augmentedInternal p k = 1 := by
    ext i j
    exact hleft i j
  have hmul := congrArg (fun x => B *ᵥ x) he
  simpa only [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] using hmul

private theorem certify_new {m : ℕ} (p : Fin m → ℕ) (Q : Finset ℕ)
    (k : Fin m) (B : Matrix (Fin m) (Fin m ⊕ Unit) F2)
    (v : Fin m → F2) (q₀ s a : ℕ)
    (hp : ∀ i, (p i).Prime)
    (hinj : ∀ i j, p i = p j → i = j)
    (hQ : ∀ q : ↥Q, q.1.Prime)
    (hQ2 : ∀ q : ↥Q, q.1 ≠ 2)
    (hdisj : ∀ q : ↥Q, ∀ i, q.1 ≠ p i)
    (hleft : ∀ i j, (B * augmentedInternal p k) i j =
      (1 : Matrix (Fin m) (Fin m) F2) i j)
    (hv : ∀ i, (∑ j, internalEntry p i j * v j) = 0)
    (hvk : v k = 1) (hpar : primeProd univ p % 4 ≠ 3)
    (hq₀ : q₀ ∈ Q) (hperiod : 2^(s+1) ∣ normOneOrder (primeProd univ p) q₀)
    (hsign : (∑ j, charBit q₀ (p j : ℤ) * v j) ≠ 0)
    (ha : 1 < a) (had : a ∣ 2^s)
    (hbad : ∀ q : ↥Q, ¬ signatureEligible p v a q.1)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  rintro ⟨n,hn,hc,hs⟩
  obtain ⟨w,hw,hi,hcover,g,hg,hm⟩ :=
    signature_conditioned_index_necessary p Q hp (fun {i j} h => hinj i j h)
      (fun q hq => hQ ⟨q,hq⟩) (fun q hq => hQ2 ⟨q,hq⟩)
      (fun q hq i => hdisj ⟨q,hq⟩ i) hf
      (odd_x_of_mod_four_ne_three f hpar) n hn hc hs
  have hwv := unique_nonzero_internal_kernel p k B hleft v hv hvk w hw hi
  subst w
  have hdvd : a ∣ n := had.trans (hcover q₀ hq₀ s hperiod hsign)
  have ham : a ∈ IndexBounds.nontrivialDivisors n :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd,hn.ne'⟩⟩
  exact hbad (g ⟨a,ham⟩) (hm ⟨a,ham⟩)

theorem no_branch_signature_8254436190 :
    ∀ {f : Pell.Solution₁ (8254436190 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({29, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 8254436190 (f^n).y {29, 31, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,23,37]
  let Q : Finset ℕ := {29, 31, 41}
  let v : Fin 10 → F2 := ![0,0,1,1,1,1,0,0,0,1]
  let B : Matrix (Fin 10) (Fin 10 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,1,0,0,1,0,1,1,0,0],![0,0,1,0,1,0,1,1,1,1],![0,0,0,0,0,0,0,0,0,0],![0,1,1,1,1,0,0,0,1,1],![0,1,0,0,0,1,0,0,1,0],![0,0,0,1,0,0,1,0,1,0],![0,0,1,1,1,1,1,1,0,0],![0,0,0,1,0,1,1,0,0,1],![0,1,1,1,0,0,0,0,1,0],![0,1,1,0,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inr _ => (![0,0,1,1,1,1,0,0,0,1] : Fin 10 → F2) i
  have hprod : primeProd univ p = 8254436190 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 2 B v 41 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_8254436190

theorem no_branch_signature_10555815270 :
    ∀ {f : Pell.Solution₁ (10555815270 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 10555815270 (f^n).y {19, 37, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,23,29,31]
  let Q : Finset ℕ := {19, 37, 41}
  let v : Fin 10 → F2 := ![1,1,0,1,1,1,0,0,1,0]
  let B : Matrix (Fin 10) (Fin 10 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,0,0,0,0,0,0,0,0,0],![0,1,1,0,0,1,1,1,0,0],![0,1,1,0,1,0,1,1,1,0],![0,1,1,1,0,0,0,0,1,0],![0,0,1,1,0,1,0,0,1,1],![0,0,0,1,1,0,0,1,0,1],![0,0,1,1,0,1,1,1,0,1],![0,0,0,1,1,0,0,1,1,0],![0,1,0,1,0,1,1,0,1,0],![0,0,1,1,0,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inr _ => (![1,1,0,1,1,1,0,0,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 10555815270 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 0 B v 41 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_10555815270

theorem no_branch_signature_18413742270 :
    ∀ {f : Pell.Solution₁ (18413742270 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({13, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 18413742270 (f^n).y {13, 31, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,19,23,29,37]
  let Q : Finset ℕ := {13, 31, 41}
  let v : Fin 10 → F2 := ![1,1,1,0,1,0,0,1,1,1]
  let B : Matrix (Fin 10) (Fin 10 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,1,1,1],![0,1,1,0,0,0,0,1,0,1],![0,1,0,0,0,0,1,1,0,0],![0,0,1,1,0,1,0,1,1,1],![0,1,0,0,0,1,1,1,1,1],![0,1,1,1,1,1,0,0,0,1],![0,0,1,0,1,0,1,0,0,0],![0,1,1,1,0,0,0,0,1,0],![0,0,0,0,0,1,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inr _ => (![1,1,1,0,1,0,0,1,1,1] : Fin 10 → F2) i
  have hprod : primeProd univ p = 18413742270 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 0 B v 41 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_18413742270

theorem no_branch_signature_59856435870 :
    ∀ {f : Pell.Solution₁ (59856435870 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({13, 17, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 59856435870 (f^n).y {13, 17, 23} := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,19,29,31,37,41]
  let Q : Finset ℕ := {13, 17, 23}
  let v : Fin 10 → F2 := ![1,1,1,0,0,1,0,1,0,0]
  let B : Matrix (Fin 10) (Fin 10 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,1,1,0,0,1],![0,0,1,1,0,0,0,1,0,1],![0,1,0,0,0,1,1,1,1,1],![0,0,0,0,0,1,1,0,0,0],![0,0,1,1,1,0,0,0,1,0],![0,1,0,0,1,1,0,0,1,1],![0,0,1,0,1,1,0,0,0,0],![0,1,1,0,1,0,0,1,1,0],![0,0,1,1,1,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inr _ => (![1,1,1,0,0,1,0,1,0,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 59856435870 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 0 B v 17 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_59856435870

theorem no_branch_signature_81546572910 :
    ∀ {f : Pell.Solution₁ (81546572910 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({7, 13, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 81546572910 (f^n).y {7, 13, 41} := by
  let p : Fin 10 → ℕ := ![2,3,5,11,17,19,23,29,31,37]
  let Q : Finset ℕ := {7, 13, 41}
  let v : Fin 10 → F2 := ![1,1,0,1,0,1,0,1,1,0]
  let B : Matrix (Fin 10) (Fin 10 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,0,0,0,0,0,0,0,0,0],![0,1,0,1,1,0,0,1,0,0],![0,0,0,0,1,0,0,0,1,0],![0,1,1,1,1,0,1,0,1,0],![0,1,0,1,0,1,0,0,0,1],![0,0,1,0,1,0,1,1,1,1],![0,0,1,0,1,0,1,0,0,1],![0,0,0,1,0,1,0,1,0,0],![0,1,0,0,0,1,1,1,1,0],![0,0,0,0,1,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inr _ => (![1,1,0,1,0,1,0,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 81546572910 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 0 B v 7 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_81546572910

theorem no_branch_signature_696224859330 :
    ∀ {f : Pell.Solution₁ (696224859330 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 696224859330 (f^n).y {19, 23} := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,17,29,31,37,41]
  let Q : Finset ℕ := {19, 23}
  let v : Fin 11 → F2 := ![1,0,1,1,1,0,1,1,0,1,1]
  let B : Matrix (Fin 11) (Fin 11 ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl j => (![![0,0,0,0,0,0,0,0,0,0,0],![0,1,1,1,1,0,0,1,0,0,1],![0,1,0,1,0,1,1,0,0,1,1],![0,0,0,1,0,1,1,1,1,1,0],![0,1,0,1,0,0,1,1,0,1,0],![0,1,1,1,0,0,0,0,1,0,0],![0,1,0,0,0,0,1,0,1,0,1],![0,0,0,0,1,1,1,1,1,0,1],![0,1,1,0,1,0,1,1,1,0,1],![0,1,1,1,1,1,0,0,1,1,0],![0,1,1,1,0,0,0,1,0,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inr _ => (![1,0,1,1,1,0,1,1,0,1,1] : Fin 11 → F2) i
  have hprod : primeProd univ p = 696224859330 := by decide
  rw [← hprod]
  intro f hf
  exact certify_new p Q 0 B v 23 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf

#print axioms no_branch_signature_696224859330

end PrimeComplete.Track2.Order13
