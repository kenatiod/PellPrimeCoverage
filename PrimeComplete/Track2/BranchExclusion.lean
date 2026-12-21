module

public import PrimeComplete.Track2.CombinedCharacterMatrix
public import PrimeComplete.Track2.PellIndexBounds

@[expose] public section

/-!
# Whole-branch count exclusion

The character matrix forces the occurrence of a particular complement
prime to lie at indices divisible by a large power of two. The smoothness
hypothesis limits the available odd external primes. Combining the two,
with the positive squarefree split derived from odd x, excludes all
positive indices in the branch, not just the fundamental solution.
-/

namespace PrimeComplete.Track2

open scoped BigOperators Matrix
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whole-branch count squeeze. For an odd fundamental x-coordinate,
a trivial filtered kernel and a cardinality budget smaller than s
exclude every positive index with full Q-coverage and odd external
smoothness. For prime-completeness take Q to be the odd complement. -/
theorem no_prime_complete_branch_of_filtered_kernel
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) (hbig : Q.card < s) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  obtain ⟨q, hq, _, _, _, hforced⟩ :=
    exists_forced_prime_of_odd_fundamental p Q s hp hinj hQ hdisj hker hf ho
  rintro ⟨n, hn, hcover, hsmooth⟩
  exact (IndexBounds.no_prime_complete_of_forced_two_power f hf.1 hf.2.1 ho s Q q hbig
    (fun j _ hd => hforced j hd)) ⟨n, hn, hcover q hq, hsmooth⟩

#print axioms no_prime_complete_branch_of_filtered_kernel

/-- An even x in the Pell equation forces D = 3 modulo 4.
Thus the odd-x hypothesis is automatic for every other residue class. -/
theorem odd_x_of_mod_four_ne_three {D : ℤ} (f : Pell.Solution₁ D)
    (hD : D % 4 ≠ 3) : Odd f.x := by
  by_cases hx : Even f.x
  · exfalso
    obtain ⟨k, hk⟩ := hx
    have he := f.prop
    rw [hk] at he
    by_cases hy : Even f.y
    · obtain ⟨l, hl⟩ := hy
      rw [hl] at he
      have hbad : (4 : ℤ) ∣ 1 := ⟨k^2 - D*l^2, by linear_combination -he⟩
      norm_num at hbad
    · let l := f.y / 2
      have hl : f.y = 2*l+1 := by
        have hy' := Int.not_even_iff.mp hy
        dsimp [l]
        omega
      rw [hl] at he
      have hd : (4 : ℤ) ∣ D+1 :=
        ⟨k^2 - D*(l^2+l), by linear_combination -he⟩
      omega
  · refine ⟨f.x / 2, ?_⟩
    have hx' := Int.not_even_iff.mp hx
    omega

/-- Whole-branch count exclusion without a fundamental-coordinate check
whenever the parameter is not 3 modulo 4. -/
theorem no_prime_complete_branch_of_filtered_kernel_mod_four
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (hD : primeProd univ p % 4 ≠ 3) (hbig : Q.card < s) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q :=
  no_prime_complete_branch_of_filtered_kernel p Q s hp hinj hQ hdisj hker hf
    (odd_x_of_mod_four_ne_three f hD) hbig

/-! ## Concrete all-index exclusion: P₈ / 17

The following certificate checks the entries of the actual matrix with
certified Jacobi-symbol evaluation. Seven nonzero rows have an integer
inverse; explicit row combinations below certify the trivial kernel
over F₂. No fundamental unit, native computation, or search is used.
-/

def branch570570Primes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 19]

theorem branch570570_primeProd :
    primeProd univ branch570570Primes = 570570 := by
  norm_num [primeProd, branch570570Primes, Fin.prod_univ_succ]

private def branch570570ExternalRow : Fin 7 → F2 := ![0,1,1,1,1,0,0]

private def branch570570InternalRows : Fin 7 → Fin 7 → F2 :=
  ![![0,0,0,0,0,0,0],
    ![1,0,1,0,1,0,0],
    ![1,1,0,1,0,1,0],
    ![0,1,1,1,0,1,1],
    ![1,0,0,1,1,1,1],
    ![1,0,1,1,1,1,1],
    ![1,1,0,0,0,1,0]]

private theorem branch570570_sum_erase (i : Fin 7) (g : Fin 7 → F2) :
    (∑ j ∈ univ.erase i, g j) = ∑ j, if j = i then 0 else g j := by
  calc
    _ = ∑ j ∈ univ.erase i, if j = i then 0 else g j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    _ = (∑ j ∈ univ.erase i, if j = i then 0 else g j) +
      (if i = i then 0 else g i) := by simp
    _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

private theorem branch570570_external_entry (j : Fin 7) :
    externalEntry branch570570Primes 17 j = branch570570ExternalRow j := by
  unfold externalEntry
  rw [branch570570_primeProd]
  fin_cases j <;>
    norm_num [branch570570Primes, branch570570ExternalRow, charBit] <;> decide

/-- Raw character bits are certified separately before computing the diagonal
sums, so the latter are just arithmetic over the two-element field. -/
private def branch570570RawChars : Fin 7 → Fin 7 → F2 :=
  ![![0,0,0,0,0,0,0],
    ![1,0,1,0,1,0,0],
    ![1,1,0,1,0,1,0],
    ![0,1,1,0,0,1,1],
    ![1,0,0,1,0,1,1],
    ![1,0,1,1,1,0,1],
    ![1,1,0,0,0,1,0]]

private theorem branch570570_raw_char (i j : Fin 7) :
    charBit (branch570570Primes i) (branch570570Primes j : ℤ) =
      branch570570RawChars i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [branch570570Primes, branch570570RawChars, charBit] <;> decide

private theorem branch570570_sum_fin7 (g : Fin 7 → F2) :
    (∑ j, g j) = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) := by
  simp [Fin.sum_univ_succ] <;> rfl

set_option maxHeartbeats 3000000 in
private theorem branch570570_internal_entry (i j : Fin 7) :
    internalEntry branch570570Primes i j = branch570570InternalRows i j := by
  unfold internalEntry
  simp only [internalDiag, branch570570_raw_char, branch570570_sum_erase,
    branch570570_sum_fin7]
  fin_cases i <;> fin_cases j <;>
    norm_num [branch570570Primes, branch570570InternalRows, branch570570RawChars, charBit] <;> decide

private theorem branch570570_filter_mem :
    17 ∈ highTwoAdicComplement branch570570Primes {17} 3 := by
  rw [mem_highTwoAdicComplement]
  norm_num [normOneOrder, branch570570_primeProd] <;> decide

/-- Trivial kernel for the actual filtered character matrix at s = 3. -/
theorem branch570570_trivial_kernel (w : Fin 7 → F2)
    (hw : (combinedMatrix branch570570Primes
      (highTwoAdicComplement branch570570Primes {17} 3)) *ᵥ w = 0) : w = 0 := by
  have he := congrFun hw (Sum.inl ⟨17, branch570570_filter_mem⟩)
  change (∑ j, externalEntry branch570570Primes 17 j * w j) = 0 at he
  have h0 : w 1 + w 2 + w 3 + w 4 = 0 := by
    simpa [branch570570_external_entry, branch570570ExternalRow,
      Fin.sum_univ_succ, add_assoc] using he
  have hi (i : Fin 7) : (∑ j, branch570570InternalRows i j * w j) = 0 := by
    have h := congrFun hw (Sum.inr i)
    change (∑ j, internalEntry branch570570Primes i j * w j) = 0 at h
    simpa only [branch570570_internal_entry] using h
  have h1 : w 0 + w 2 + w 4 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 1
  have h2 : w 0 + w 1 + w 3 + w 5 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 2
  have h3 : w 1 + w 2 + w 3 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 3
  have h4 : w 0 + w 3 + w 4 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 4
  have h5 : w 0 + w 2 + w 3 + w 4 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 5
  have h6 : w 0 + w 1 + w 5 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 6
  funext j
  fin_cases j
  · change w 0 = 0
    linear_combination -h0 + 2*h1 + h2 + h3 + h4 - 2*h5 - h6
  · change w 1 = 0
    linear_combination h1 + h3 + h4 - 2*h5
  · change w 2 = 0
    linear_combination -h4 + h5
  · change w 3 = 0
    linear_combination h2 - h6
  · change w 4 = 0
    linear_combination h0 - h1 - h2 - h3 + h5 + h6
  · change w 5 = 0
    linear_combination h0 - 3*h1 - h2 - 2*h3 - 2*h4 + 4*h5 + 2*h6
  · change w 6 = 0
    linear_combination -h0 + 2*h1 + 2*h3 + 2*h4 - 3*h5 - h6

/-- D=P₈/17, Q={17}. No positive index simultaneously has the required
prime 17 and odd external smoothness. The fundamental solution is not
computed, and its parity follows from D modulo 4. -/
theorem no_prime_complete_branch_570570 :
    ∀ {f : Pell.Solution₁ (570570 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (17 : ℤ) ∣ (f^n).y ∧
        IndexBounds.OddExternalSmooth 570570 (f^n).y {17} := by
  rw [← branch570570_primeProd]
  intro f hf
  have hp : ∀ i, (branch570570Primes i).Prime := by
    intro i
    fin_cases i <;> norm_num [branch570570Primes]
  have hinj : Function.Injective branch570570Primes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [branch570570Primes]
  have hQ : ∀ q ∈ ({17} : Finset ℕ), q.Prime := by
    intro q hq
    have hq' := Finset.mem_singleton.mp hq
    subst q
    norm_num
  have hdisj : ∀ q ∈ ({17} : Finset ℕ), ∀ i, q ≠ branch570570Primes i := by
    intro q hq i
    have hq' := Finset.mem_singleton.mp hq
    subst q
    fin_cases i <;> norm_num [branch570570Primes]
  have hD : primeProd univ branch570570Primes % 4 ≠ 3 := by
    norm_num [branch570570_primeProd]
  have hbig : ({17} : Finset ℕ).card < 3 := by decide
  simpa using
    (no_prime_complete_branch_of_filtered_kernel_mod_four branch570570Primes {17} 3
      hp hinj hQ hdisj branch570570_trivial_kernel hf hD hbig)

#print axioms odd_x_of_mod_four_ne_three
#print axioms no_prime_complete_branch_of_filtered_kernel_mod_four
#print axioms branch570570_primeProd
#print axioms branch570570_trivial_kernel
#print axioms no_prime_complete_branch_570570

/-! ## Full doubling-capacity exclusion -/

/-- The mathematical local capacities now instantiate the abstract
matching theorem: there is no additional local-order hypothesis. -/
theorem no_prime_complete_branch_of_no_capacity_matching
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x)
    (hno : ¬ ∃ g : Fin s → ↥Q, Function.Injective g ∧
      ∀ j, j.1+1 ≤ doublingCapacity (primeProd univ p) (g j).1) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  obtain ⟨q, hq, _, _, _, hforced⟩ :=
    exists_forced_prime_of_odd_fundamental p Q s hp hinj hQ hdisj hker hf ho
  have hlocal (k : ℕ) (_ : 0 < k) (j l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2)
      (hD : ¬ ((l : ℤ) ∣ primeProd univ p))
      (hd : (l : ℤ) ∣ IndexBounds.doubleX (f^k) j) :
      j+1 ≤ doublingCapacity (primeProd univ p) l := by
    letI : Fact l.Prime := ⟨hl⟩
    exact doubling_capacity_of_dvd_doubleX l hl2 hD (f^k) j hd
  rintro ⟨n, hn, hcover, hsmooth⟩
  exact (IndexBounds.no_prime_complete_of_no_doubling_matching f hf.1 hf.2.1
    ho s Q q (doublingCapacity (primeProd univ p))
    (fun j _ hd => hforced j hd) hlocal hno) ⟨n, hn, hcover q hq, hsmooth⟩

/-- Capacity squeeze with a direct Hall-shortage certificate and parity
determined solely by D mod 4. No matching enumeration is needed. -/
theorem no_prime_complete_branch_of_capacity_shortage_mod_four
    (p : ι → ℕ) (Q : Finset ℕ) (s k : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (hD : primeProd univ p % 4 ≠ 3)
    (hshort : (Q.filter fun q => k+1 ≤ doublingCapacity (primeProd univ p) q).card < s-k) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q :=
  no_prime_complete_branch_of_no_capacity_matching p Q s hp hinj hQ hdisj hker hf
    (odd_x_of_mod_four_ne_three f hD)
    (IndexBounds.no_doubling_matching_of_capacity_shortage s k Q
      (doublingCapacity (primeProd univ p)) hshort)

/-! ## Strict gain over the count squeeze: D = 10, Q = {3,7}

At order four the branch D = 2*5 has complement {3,7}. The external row
at 7 forces two doubling layers; the two columns have full rank.
The cardinality count alone cannot exclude it (s = 2 = |Q|), but
q = 3 has zero capacity and q = 7 has capacity two, so the two layers
cannot have distinct admissible primes.
-/

def branch10Primes : Fin 2 → ℕ := ![2, 5]
def branch10Q : Finset ℕ := {3, 7}

theorem branch10_primeProd : primeProd univ branch10Primes = 10 := by
  norm_num [primeProd, branch10Primes, Fin.prod_univ_succ]

theorem branch10_capacity_three : doublingCapacity 10 3 = 0 := by
  have hN : normOneOrder 10 3 = 2 := by norm_num [normOneOrder] <;> decide
  simp [doublingCapacity, hN, Nat.prime_two.factorization_self]

theorem branch10_capacity_seven : doublingCapacity 10 7 = 2 := by
  have hN : normOneOrder 10 7 = 2^3 := by norm_num [normOneOrder] <;> decide
  rw [doublingCapacity, hN, Nat.factorization_pow_self Nat.prime_two] <;> decide

private theorem branch10_filter_mem :
    7 ∈ highTwoAdicComplement branch10Primes branch10Q 2 := by
  rw [mem_highTwoAdicComplement, branch10_primeProd]
  norm_num [branch10Q, normOneOrder] <;> decide

private theorem branch10_external_entry (j : Fin 2) :
    externalEntry branch10Primes 7 j = (![0,1] : Fin 2 → F2) j := by
  unfold externalEntry
  rw [branch10_primeProd]
  fin_cases j <;> norm_num [branch10Primes, charBit] <;> decide

private theorem branch10_internal_diag : internalDiag branch10Primes 1 = 1 := by
  unfold internalDiag
  have he : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he, Finset.sum_singleton]
  norm_num [branch10Primes, charBit] <;> decide

private theorem branch10_internal_entry (j : Fin 2) :
    internalEntry branch10Primes 1 j = 1 := by
  unfold internalEntry
  simp only [branch10_internal_diag]
  fin_cases j <;> norm_num [branch10Primes, charBit] <;> decide

theorem branch10_trivial_kernel (w : Fin 2 → F2)
    (hw : (combinedMatrix branch10Primes
      (highTwoAdicComplement branch10Primes branch10Q 2)) *ᵥ w = 0) : w = 0 := by
  have he := congrFun hw (Sum.inl ⟨7, branch10_filter_mem⟩)
  change (∑ j, externalEntry branch10Primes 7 j * w j) = 0 at he
  have h1 : w 1 = 0 := by
    simpa [branch10_external_entry, Fin.sum_univ_succ] using he
  have hi := congrFun hw (Sum.inr (1 : Fin 2))
  change (∑ j, internalEntry branch10Primes 1 j * w j) = 0 at hi
  have h01 : w 0 + w 1 = 0 := by
    simpa [branch10_internal_entry, Fin.sum_univ_succ] using hi
  funext i
  fin_cases i
  · change w 0 = 0
    simpa [h1] using h01
  · exact h1

theorem branch10_card : branch10Q.card = 2 := by decide

theorem branch10_capacity_shortage :
    (branch10Q.filter (fun q => 0+1 ≤ doublingCapacity 10 q)).card < 2-0 := by
  have he : branch10Q.filter (fun q => 0+1 ≤ doublingCapacity 10 q) = {7} := by
    ext q
    simp only [Finset.mem_filter, branch10Q, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hc⟩
      rcases hq with hq | hq
      · rw [hq, branch10_capacity_three] at hc
        omega
      · exact hq
    · intro hq
      subst q
      exact ⟨Or.inr rfl, by rw [branch10_capacity_seven]; decide⟩
  rw [he]
  decide

/-- Certified order-four branch excluded by matching at s=2, where the
ordinary count budget is exactly two, not strictly less. -/
theorem no_prime_complete_branch_10_by_capacity :
    ∀ {f : Pell.Solution₁ (10 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ branch10Q, (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth 10 (f^n).y branch10Q := by
  rw [← branch10_primeProd]
  intro f hf
  have hp : ∀ i, (branch10Primes i).Prime := by
    intro i
    fin_cases i <;> norm_num [branch10Primes]
  have hinj : Function.Injective branch10Primes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [branch10Primes]
  have hQ : ∀ q ∈ branch10Q, q.Prime := by
    intro q hq
    simp only [branch10Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have hdisj : ∀ q ∈ branch10Q, ∀ i, q ≠ branch10Primes i := by
    intro q hq i
    simp only [branch10Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> fin_cases i <;> norm_num [branch10Primes]
  have hD : primeProd univ branch10Primes % 4 ≠ 3 := by
    norm_num [branch10_primeProd]
  have hshort : (branch10Q.filter
      (fun q => 0+1 ≤ doublingCapacity (primeProd univ branch10Primes) q)).card < 2-0 := by
    rw [branch10_primeProd]
    exact branch10_capacity_shortage
  exact no_prime_complete_branch_of_capacity_shortage_mod_four branch10Primes
    branch10Q 2 0 hp hinj hQ hdisj branch10_trivial_kernel hf hD hshort

#print axioms no_prime_complete_branch_of_no_capacity_matching
#print axioms no_prime_complete_branch_of_capacity_shortage_mod_four
#print axioms branch10_capacity_three
#print axioms branch10_capacity_seven
#print axioms branch10_trivial_kernel
#print axioms branch10_capacity_shortage
#print axioms no_prime_complete_branch_10_by_capacity

end PrimeComplete.Track2
