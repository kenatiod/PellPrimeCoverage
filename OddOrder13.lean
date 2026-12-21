module

public import PrimeComplete.Track2.OddIndexCharacters

@[expose] public section

namespace PrimeComplete.Track2.OddOrder13
open Finset
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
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



private theorem exclude {m : ℕ} (p : Fin m → ℕ) (Q H : Finset ℕ)
    (B : Matrix (Fin m) (↥H ⊕ Fin m) F2)
    (he : highTwoAdicComplement p Q 1 = H)
    (hp : ∀ i, (p i).Prime)
    (hi : ∀ i j, p i = p j → i = j)
    (hq : ∀ q : ↥Q, q.1.Prime)
    (hd : ∀ q : ↥Q, ∀ i, q.1 ≠ p i)
    (hl : ∀ i j, (B * combinedMatrix p H) i j = (1 : Matrix (Fin m) (Fin m) F2) i j)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    {n : ℕ} (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) : False := by
  subst H
  exact no_odd_index_of_trivial_kernel p Q hp (fun {i j} h => hi i j h)
    (fun q h => hq ⟨q,h⟩) (fun q h i => hd ⟨q,h⟩ i)
    (kernel_of_left_inverse _ B hl) hf hn hx hc


theorem no_odd_4360010655 :
    ∀ {f : Pell.Solution₁ (4360010655 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({23, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,29,31]
  let Q : Finset ℕ := {23, 37, 41}
  let H : Finset ℕ := {23, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,0,1,1,0,0],![1,1,0,1,1,1,0,0,1],![1,1,0,1,0,0,0,0,0],![1,1,1,0,0,1,0,0,0],![0,1,0,1,1,1,0,0,0],![0,1,0,1,1,0,1,0,0],![1,0,1,1,0,0,1,0,1],![0,1,1,1,0,1,0,0,1],![0,0,0,0,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,1,1,0,1,0,0,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 4360010655 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_4360010655

theorem no_support_8720021310_2 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({11, 31, 37, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({13, 17} : Finset ℕ), (q : ℤ) ∣ (-341 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {11, 31, 37, 41} {13, 17} (-341)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_8720021310_2

theorem no_support_8720021310_3 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({11, 23, 31, 37, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({13, 29} : Finset ℕ), (q : ℤ) ∣ (-341 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {11, 23, 31, 37, 41} {13, 29} (-341)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_8720021310_3

theorem no_odd_5277907635 :
    ∀ {f : Pell.Solution₁ (5277907635 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,23,29,31]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,0,1],![0,0,0,1,0,0,1,1,1],![1,1,0,0,1,0,1,0,1],![1,1,1,0,1,1,1,1,0],![1,1,0,1,1,1,0,1,1],![1,0,1,0,0,0,0,0,1],![1,0,0,1,0,1,0,0,1],![0,1,0,0,1,0,0,0,1],![0,0,1,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 5277907635 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_5277907635

theorem no_odd_9116385915 :
    ∀ {f : Pell.Solution₁ (9116385915 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,23,29,31]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,1,1,0,0],![1,1,1,0,1,0,1,0,0],![1,0,1,0,0,0,0,1,1],![0,1,1,0,1,0,1,0,1],![0,1,1,0,0,1,0,0,1],![0,0,0,1,0,1,1,0,1],![0,0,1,1,1,0,1,1,1],![0,0,0,0,1,0,1,1,0],![0,1,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 9116385915 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_9116385915

theorem no_odd_33426748355 :
    ∀ {f : Pell.Solution₁ (33426748355 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,23,29,31]
  let Q : Finset ℕ := {3, 37, 41}
  let H : Finset ℕ := {3, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,1,0,0],![1,0,1,0,0,0,1,0,0],![1,0,0,0,0,1,1,1,0],![1,0,1,1,1,0,0,0,0],![0,1,1,1,0,1,0,1,0],![0,0,1,0,1,1,0,0,0],![1,1,1,0,1,1,1,1,0],![0,1,1,0,0,0,1,1,0],![1,1,0,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,1,0,0,1,1,0,0] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 33426748355 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_33426748355

theorem no_odd_7040548515 :
    ∀ {f : Pell.Solution₁ (7040548515 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,23,29,37]
  let Q : Finset ℕ := {17, 31, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0],![0,0,1,0,1,1,1,1,0],![0,0,1,1,1,1,0,0,0],![1,1,0,0,0,0,0,1,0],![0,0,0,0,1,0,1,0,0],![0,0,1,0,1,0,0,1,0],![1,0,1,1,0,0,0,0,0],![1,1,0,0,1,1,1,0,0],![1,1,1,1,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,1,0,1,0,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 7040548515 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_7040548515

theorem no_odd_9206871135 :
    ∀ {f : Pell.Solution₁ (9206871135 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,23,29,37]
  let Q : Finset ℕ := {13, 31, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0],![0,1,1,0,1,0,0,0,0],![0,1,0,0,1,0,1,0,1],![1,0,0,0,1,1,1,0,1],![1,1,0,0,1,1,1,0,0],![1,1,0,1,1,1,0,0,1],![0,1,1,0,1,1,1,0,0],![1,1,0,0,0,1,1,0,1],![1,1,0,1,0,0,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,1,0,0,1,1,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 9206871135 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9206871135

theorem no_odd_23937864951 :
    ∀ {f : Pell.Solution₁ (23937864951 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,23,29,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![0,1,1,0,0,0,1,1,0],![0,1,0,0,1,0,0,0,1],![0,1,0,1,1,1,1,1,1],![0,0,0,1,0,0,1,0,0],![1,1,0,0,0,0,1,0,1],![1,0,1,1,1,0,1,0,1],![1,1,0,0,1,1,0,0,0],![1,1,1,1,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 23937864951 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_23937864951

theorem no_odd_5562772215 :
    ∀ {f : Pell.Solution₁ (5562772215 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({23, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,31,37]
  let Q : Finset ℕ := {23, 29, 41}
  let H : Finset ℕ := {29, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,1,0,0,1],![1,1,1,1,0,1,0,0,1],![0,0,0,0,1,0,1,0,1],![1,0,0,1,0,1,1,0,0],![0,1,1,1,0,1,1,0,1],![1,1,1,0,0,0,1,0,1],![0,0,0,1,1,0,0,0,1],![0,1,0,0,0,1,1,0,0],![0,0,1,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,1,1,0,0,1,0,1,1] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 5562772215 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_5562772215

theorem no_odd_11631250995 :
    ∀ {f : Pell.Solution₁ (11631250995 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,23,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,1,1,1,0],![0,1,0,1,1,0,1,0,0],![0,1,0,0,0,0,0,1,0],![0,1,0,1,1,1,1,1,1],![1,0,1,1,0,1,0,0,1],![0,0,1,0,0,1,1,0,0],![0,1,1,0,1,1,1,0,1],![1,1,1,1,1,0,0,1,0],![1,0,0,0,1,0,1,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 11631250995 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_11631250995

theorem no_odd_18277680135 :
    ∀ {f : Pell.Solution₁ (18277680135 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,19,23,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![1,1,1,0,0,0,1,0,0],![0,1,0,1,1,0,1,0,0],![0,1,0,0,0,1,0,0,1],![1,0,1,0,1,1,1,1,1],![1,1,0,0,1,0,1,1,0],![0,0,1,1,1,0,1,1,1],![1,1,1,1,1,0,0,1,0],![1,1,0,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 18277680135 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_18277680135

theorem no_odd_42647920315 :
    ∀ {f : Pell.Solution₁ (42647920315 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,23,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,1,1,1],![0,0,0,1,0,0,0,1,1],![0,0,0,1,0,1,1,1,0],![1,1,0,0,1,1,0,1,1],![1,0,1,1,0,0,1,1,1],![0,1,0,1,1,0,0,0,1],![0,1,0,0,0,0,0,0,1],![1,1,1,0,0,0,0,1,0],![0,0,1,0,1,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 42647920315 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_42647920315

theorem no_odd_9489434955 :
    ∀ {f : Pell.Solution₁ (9489434955 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 23, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,29,31,37]
  let Q : Finset ℕ := {17, 23, 41}
  let H : Finset ℕ := {23, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0],![0,0,0,0,1,1,0,0,0],![1,1,1,1,0,0,1,0,0],![0,1,1,0,1,0,0,0,0],![0,1,1,1,0,1,1,0,1],![0,0,0,1,1,0,0,0,1],![1,1,1,0,0,1,0,0,0],![0,1,0,1,0,0,1,0,0],![1,1,0,1,0,1,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 41 then (![1,1,1,0,0,0,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 9489434955 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9489434955

theorem no_odd_12409261095 :
    ∀ {f : Pell.Solution₁ (12409261095 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,1,1,0,1,1],![0,0,1,1,1,0,1,1,1],![1,1,0,0,0,1,0,1,1],![1,0,1,0,0,0,1,1,0],![1,0,0,0,0,0,1,0,1],![1,1,0,1,0,0,1,1,1],![0,0,1,0,0,1,1,1,1],![1,1,1,1,0,1,1,1,0],![1,0,1,1,1,0,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 12409261095 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_12409261095

theorem no_odd_32264078847 :
    ∀ {f : Pell.Solution₁ (32264078847 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,1,1,0],![1,0,0,1,0,0,0,0,1],![1,0,1,1,0,1,1,0,1],![0,0,1,0,1,0,1,0,0],![1,0,1,1,0,0,1,1,1],![1,0,1,0,1,1,0,0,0],![1,0,0,0,0,1,0,1,0],![0,1,1,0,1,1,1,0,1],![1,1,0,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 32264078847 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_32264078847

theorem no_odd_161320394235 :
    ∀ {f : Pell.Solution₁ (161320394235 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,19,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,1,1,1,0],![0,1,1,1,1,0,1,1,0,0],![1,1,0,1,1,0,0,1,1,1],![1,1,0,0,1,0,1,0,1,1],![1,0,1,0,0,1,1,0,0,1],![1,1,0,0,1,0,0,0,0,1],![0,0,1,1,1,1,0,1,1,1],![1,0,0,1,1,0,1,0,0,0],![1,0,1,1,0,0,1,0,1,0],![1,1,1,0,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 161320394235 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_161320394235

theorem no_odd_11487210735 :
    ∀ {f : Pell.Solution₁ (11487210735 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,0,0,0,0],![1,1,0,0,0,1,1,1,0],![1,0,1,1,0,1,1,1,1],![0,0,1,1,1,1,1,0,1],![1,0,0,0,0,0,1,0,1],![1,0,1,0,0,1,0,0,1],![0,0,1,0,0,1,0,1,0],![0,0,1,0,1,0,1,0,0],![1,1,1,0,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 11487210735 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_11487210735

theorem no_odd_15021737115 :
    ∀ {f : Pell.Solution₁ (15021737115 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,0,1,0,0,1],![0,1,0,0,0,1,1,0,1],![0,0,1,1,0,1,1,0,0],![1,1,1,0,0,0,1,1,1],![0,1,1,1,1,0,0,1,1],![0,0,0,0,0,0,1,1,0],![0,1,0,1,1,1,1,1,1],![1,0,0,0,1,1,0,1,1],![1,1,1,0,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 15021737115 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_15021737115

theorem no_odd_39056516499 :
    ∀ {f : Pell.Solution₁ (39056516499 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {5, 19, 41}
  let H : Finset ℕ := {5, 19, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0],![0,0,1,1,1,0,1,0,1],![1,0,0,1,1,0,0,0,0],![1,0,0,0,1,0,1,0,0],![0,1,1,0,1,0,0,1,0],![0,0,1,1,0,0,0,0,1],![0,1,1,0,0,0,0,1,1],![1,0,1,1,1,0,0,1,1],![0,0,0,0,1,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 41 then (![1,0,0,1,1,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 39056516499 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_39056516499

theorem no_odd_195282582495 :
    ∀ {f : Pell.Solution₁ (195282582495 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {19, 41}
  let H : Finset ℕ := {19, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,0],![0,0,1,1,1,0,1,0,0,0],![1,1,1,1,0,0,0,1,0,0],![0,0,1,1,0,0,1,1,0,0],![0,0,1,0,1,1,0,0,0,1],![1,0,1,1,1,0,0,1,0,1],![0,1,1,1,0,1,1,1,0,1],![0,1,0,0,0,1,1,1,0,0],![1,0,0,1,1,1,1,1,0,0],![0,1,0,0,0,0,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![1,1,1,0,0,0,0,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 195282582495 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_195282582495

theorem no_odd_19841545815 :
    ∀ {f : Pell.Solution₁ (19841545815 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,0,0,1,1,0],![0,0,0,0,0,0,1,1,1],![1,0,1,0,1,1,1,1,1],![0,0,0,1,1,1,0,1,0],![1,1,1,1,1,0,1,0,0],![0,1,1,0,1,1,1,0,1],![1,1,1,0,1,1,0,1,0],![0,1,1,0,0,1,1,1,1],![0,0,1,1,1,1,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 19841545815 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_19841545815

theorem no_odd_31179571995 :
    ∀ {f : Pell.Solution₁ (31179571995 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,0,0,1,1],![1,0,1,0,1,1,1,1,1],![1,1,1,0,1,1,0,1,0],![1,0,0,1,1,0,1,1,0],![0,1,1,1,1,1,0,0,0],![1,1,1,0,0,1,0,0,0],![1,1,0,0,0,1,1,1,0],![0,1,1,0,1,0,1,1,0],![1,1,0,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 31179571995 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_31179571995

theorem no_odd_25946636835 :
    ∀ {f : Pell.Solution₁ (25946636835 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,17,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,0,0,0],![1,0,1,0,1,0,1,0,1],![0,1,0,0,1,0,0,0,1],![0,0,0,0,1,0,1,0,0],![1,1,0,0,0,1,1,1,1],![0,0,1,1,0,1,1,1,1],![1,0,1,0,0,0,1,1,0],![1,1,1,1,0,0,1,1,0],![0,0,1,0,1,0,1,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 25946636835 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_25946636835

theorem no_odd_40773286455 :
    ∀ {f : Pell.Solution₁ (40773286455 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,17,19,23,29,31,37]
  let Q : Finset ℕ := {7, 13, 41}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,1,0,0,0],![0,0,0,1,0,0,0,1,0],![1,0,0,1,0,1,0,0,0],![1,0,1,1,1,0,0,0,0],![1,0,1,1,1,1,1,0,0],![1,0,0,1,1,0,1,1,0],![0,0,1,0,0,1,1,0,0],![1,1,1,1,0,0,1,1,0],![1,0,0,0,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,1,0,1,0,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 40773286455 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_40773286455

theorem no_support_48186611265_26 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 17, 23, 31, 37} : Finset ℕ))
    (hc : ∀ q ∈ ({13, 29, 41} : Finset ℕ), (q : ℤ) ∣ (-1345431 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 17, 23, 31, 37} {13, 29, 41} (-1345431)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_48186611265_26

theorem no_odd_67461255771 :
    ∀ {f : Pell.Solution₁ (67461255771 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,13,17,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,1,1,0],![0,1,1,0,1,0,1,1,1],![1,1,0,1,1,1,0,1,0],![1,0,1,0,0,1,1,1,1],![0,1,1,1,0,0,0,0,1],![1,0,1,0,1,1,1,0,1],![1,0,0,0,1,0,0,1,0],![0,0,1,0,1,1,0,1,0],![0,0,0,1,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 67461255771 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_67461255771

theorem no_odd_337306278855 :
    ∀ {f : Pell.Solution₁ (337306278855 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {11, 41}
  let H : Finset ℕ := {11, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,0,0,0,1,1],![0,1,0,1,0,0,1,0,0,1],![0,0,1,1,0,0,1,0,1,1],![0,1,1,0,1,0,0,0,0,0],![0,0,1,0,1,1,1,0,0,1],![1,0,1,0,0,0,1,0,0,1],![0,0,1,0,1,0,1,0,1,1],![0,0,1,0,0,1,1,0,0,0],![0,1,0,1,0,1,0,0,0,1],![1,1,1,0,1,1,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![1,1,0,1,1,0,1,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 337306278855 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_337306278855

theorem no_odd_530052723915 :
    ∀ {f : Pell.Solution₁ (530052723915 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {7, 41}
  let H : Finset ℕ := {41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,0],![1,0,0,1,0,0,0,0,0,1],![0,1,0,1,0,0,1,0,0,1],![0,0,0,0,1,1,1,0,1,0],![1,0,0,0,1,0,1,0,1,1],![0,1,1,1,0,1,0,0,1,0],![0,1,0,0,1,0,1,0,0,1],![1,0,0,0,0,0,1,0,1,0],![1,0,0,1,0,1,1,0,0,1],![0,0,1,1,1,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 41 then (![1,0,1,1,0,1,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 530052723915 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_530052723915

theorem no_odd_247357937827 :
    ∀ {f : Pell.Solution₁ (247357937827 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![7,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,0,0,1,1,0,0],![1,1,0,1,1,1,0,1,0],![0,0,0,1,0,1,0,0,1],![1,1,0,0,0,0,1,1,1],![0,1,1,0,0,0,1,0,0],![0,1,1,1,0,1,0,1,1],![0,0,1,1,0,0,1,1,0],![1,1,1,1,0,0,1,1,0],![1,0,1,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 247357937827 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_247357937827

theorem no_odd_1236789689135 :
    ∀ {f : Pell.Solution₁ (1236789689135 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![5,7,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,0,1,1,1,0],![1,0,0,0,1,0,1,0,0,1],![1,1,1,0,0,0,0,0,1,0],![1,1,0,1,0,0,0,1,0,1],![0,0,1,1,0,1,0,0,1,1],![1,0,1,1,0,0,1,1,1,1],![0,1,1,0,0,0,1,1,0,0],![1,1,1,1,1,1,0,0,0,0],![0,1,0,0,0,1,0,1,1,1],![1,1,0,1,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 1236789689135 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_1236789689135

theorem no_odd_4573403835 :
    ∀ {f : Pell.Solution₁ (4573403835 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({29, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,23,41]
  let Q : Finset ℕ := {29, 31, 37}
  let H : Finset ℕ := {31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,0,0,0],![1,1,1,0,1,1,0,0,0],![1,1,1,0,0,0,0,1,0],![0,1,0,0,1,1,0,1,0],![0,0,1,1,0,0,0,1,1],![1,0,1,1,1,0,0,1,0],![1,1,1,1,1,0,0,0,0],![0,0,0,1,1,0,0,1,1],![1,0,0,0,0,0,0,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![1,1,0,0,0,1,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 4573403835 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_4573403835

theorem no_odd_7801688895 :
    ∀ {f : Pell.Solution₁ (7801688895 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,23,29,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,1,0,1],![1,0,0,0,1,1,1,1,0],![0,1,1,0,0,1,1,0,1],![0,0,1,1,1,1,0,0,0],![1,0,0,1,0,0,1,0,0],![0,0,0,1,0,0,0,1,1],![1,1,0,0,0,1,1,0,0],![1,0,1,0,1,0,1,1,0],![0,1,0,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 7801688895 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_7801688895

theorem no_odd_132628711215 :
    ∀ {f : Pell.Solution₁ (132628711215 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,19,23,29,41]
  let Q : Finset ℕ := {31, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,0,0,1,1,1,0,0,0,1],![1,0,0,0,0,1,0,0,0,0],![0,1,0,0,1,0,0,1,0,1],![1,0,0,0,0,1,0,0,1,1],![0,1,1,1,0,0,0,1,0,0],![1,0,1,0,0,0,0,1,0,0],![0,0,1,1,1,1,0,1,1,1],![0,1,1,1,0,1,0,1,0,1],![1,1,1,1,1,1,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,0,1,0,1,1,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 132628711215 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_132628711215

theorem no_odd_6164152995 :
    ∀ {f : Pell.Solution₁ (6164152995 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({23, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,31,41]
  let Q : Finset ℕ := {23, 29, 37}
  let H : Finset ℕ := {23, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,0,1,1,0,0],![1,0,0,0,1,1,1,1,0],![1,1,0,1,0,0,0,0,0],![0,1,1,0,1,0,0,0,0],![1,0,1,0,1,0,1,1,0],![1,0,1,0,1,1,0,1,0],![1,0,0,1,1,0,1,0,0],![1,1,1,1,1,0,0,1,0],![0,1,0,1,1,1,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,1,0,1,0,0,1,0] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 6164152995 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_6164152995

theorem no_odd_20253645555 :
    ∀ {f : Pell.Solution₁ (20253645555 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {7, 29, 37}
  let H : Finset ℕ := {7, 29, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![1,0,0,1,1,0,0,0,1],![1,0,1,0,1,1,0,0,0],![1,0,0,1,0,0,1,0,1],![1,0,0,1,1,1,0,0,1],![1,1,0,0,0,1,0,0,1],![0,1,1,0,1,1,1,0,1],![0,0,1,1,0,1,0,0,0],![0,1,0,0,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,1,1,1,0,1,1] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 20253645555 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_20253645555

theorem no_odd_47258506295 :
    ∀ {f : Pell.Solution₁ (47258506295 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {3, 29, 37}
  let H : Finset ℕ := {3, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,1,0,1,0],![1,0,1,0,0,0,1,0,0],![0,1,0,0,0,1,1,0,0],![1,1,0,1,1,0,0,1,0],![1,1,0,0,1,1,1,1,0],![0,0,1,0,1,1,0,0,0],![0,0,1,1,0,1,0,0,0],![0,1,1,0,0,1,0,1,0],![1,0,1,1,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,0,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 47258506295 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_47258506295

theorem no_odd_10515319815 :
    ∀ {f : Pell.Solution₁ (10515319815 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,1,0,1,1],![0,0,0,0,1,1,0,0,1],![1,0,0,0,1,1,1,1,0],![1,1,1,0,1,0,1,1,1],![1,1,0,1,0,1,1,0,0],![0,0,1,1,1,0,1,1,1],![1,0,0,1,1,1,0,0,0],![1,0,1,1,0,1,0,1,0],![1,1,1,0,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 10515319815 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_10515319815

theorem no_odd_13750802835 :
    ∀ {f : Pell.Solution₁ (13750802835 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,1,1,1],![0,1,1,0,1,0,0,0,1],![1,0,0,0,1,1,1,1,0],![1,1,0,0,0,1,0,1,1],![1,0,0,1,1,1,0,0,0],![1,0,1,1,0,0,1,0,0],![0,1,0,1,1,1,1,1,1],![0,0,1,1,1,1,0,0,1],![1,1,1,0,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 13750802835 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_13750802835

theorem no_odd_178760436855 :
    ∀ {f : Pell.Solution₁ (178760436855 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,19,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,0,1,1,1,1,1,0,0,1],![1,1,0,0,1,0,1,0,1,1],![0,1,1,0,1,0,0,0,0,0],![0,1,1,1,0,1,1,1,0,1],![1,1,1,0,1,1,0,1,1,1],![0,0,0,1,0,0,1,1,1,1],![1,1,1,0,0,0,1,0,0,1],![0,1,0,1,1,1,1,0,1,0],![1,1,0,1,1,0,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 178760436855 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_178760436855

theorem no_odd_12729071355 :
    ∀ {f : Pell.Solution₁ (12729071355 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 19, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,23,29,31,41]
  let Q : Finset ℕ := {17, 19, 37}
  let H : Finset ℕ := {17, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,1],![1,1,0,0,0,0,0,0,1],![0,0,1,1,0,0,0,1,1],![0,0,0,0,1,0,0,1,0],![1,1,1,0,1,0,1,1,1],![1,0,0,0,1,0,1,0,1],![0,1,1,1,1,0,0,1,1],![1,0,1,0,0,0,0,1,0],![1,0,1,1,1,0,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,1,1,1,0,0,0,1] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 12729071355 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_12729071355

theorem no_odd_16645708695 :
    ∀ {f : Pell.Solution₁ (16645708695 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,1],![0,1,0,1,1,0,1,0,1],![0,0,1,1,1,0,0,1,1],![0,0,0,0,1,1,1,0,0],![1,0,0,0,1,0,1,0,1],![1,1,1,0,0,0,1,1,1],![0,1,1,1,0,1,1,0,1],![0,0,1,1,1,0,1,1,0],![1,1,0,1,1,0,1,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 16645708695 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_16645708695

theorem no_odd_216394213035 :
    ∀ {f : Pell.Solution₁ (216394213035 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,0,0,0,0,0],![0,0,0,0,1,1,1,0,0,1],![1,0,0,0,1,1,1,1,1,0],![0,0,0,0,0,1,1,1,0,0],![1,0,1,1,1,1,0,1,0,0],![1,1,0,1,0,1,1,1,0,0],![0,1,0,1,0,0,1,1,1,1],![0,0,0,1,1,0,1,0,1,1],![1,1,0,1,1,1,0,0,1,0],![1,1,1,0,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 216394213035 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_216394213035

theorem no_odd_21986577795 :
    ∀ {f : Pell.Solution₁ (21986577795 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,19,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,0,0,0,0],![1,0,0,1,0,1,0,1,0],![1,1,1,1,0,1,0,0,1],![0,1,0,0,0,0,1,1,1],![0,1,1,0,0,1,0,1,1],![1,1,0,0,0,1,1,1,0],![0,0,1,0,1,1,0,0,0],![1,0,0,1,1,0,0,1,1],![1,1,0,0,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 21986577795 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_21986577795

theorem no_support_43973155590_45 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({11, 13, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (-176111 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {11, 13, 19, 23, 31} {17, 37, 41} (-176111)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_43973155590_45

theorem no_odd_34550336535 :
    ∀ {f : Pell.Solution₁ (34550336535 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 17, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,19,23,29,31,41]
  let Q : Finset ℕ := {7, 17, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![1,0,0,1,0,0,0,0,0],![0,1,0,1,0,1,0,0,1],![1,0,0,1,1,1,1,0,0],![1,1,0,0,0,0,0,0,1],![0,1,1,0,1,1,1,0,1],![0,0,1,1,1,1,0,0,1],![1,0,0,1,1,1,0,0,1],![0,0,0,1,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,1,1,0,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 34550336535 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_34550336535

theorem no_odd_80617451915 :
    ∀ {f : Pell.Solution₁ (80617451915 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 17, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,19,23,29,31,41]
  let Q : Finset ℕ := {3, 17, 37}
  let H : Finset ℕ := {3, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,1,1,0],![1,0,0,1,0,1,0,1,0],![1,1,1,0,0,0,0,1,0],![0,0,1,0,0,1,0,0,0],![0,1,0,0,0,0,0,1,0],![1,0,1,1,0,1,1,0,0],![1,1,0,0,1,1,1,1,0],![1,0,1,1,1,1,0,1,0],![0,0,0,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,0,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 80617451915 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_80617451915

theorem no_odd_45181209315 :
    ∀ {f : Pell.Solution₁ (45181209315 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,17,19,23,29,31,41]
  let Q : Finset ℕ := {7, 13, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![1,1,0,0,1,0,0,1,0],![0,0,0,1,1,0,1,0,1],![1,0,0,0,0,0,1,0,0],![0,1,1,0,0,0,1,0,0],![0,0,1,0,1,0,1,1,1],![1,0,0,1,0,0,1,0,1],![1,0,0,1,0,0,0,0,0],![0,1,0,0,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,1,1,1,0,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 45181209315 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_45181209315

theorem no_odd_74754364503 :
    ∀ {f : Pell.Solution₁ (74754364503 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {5, 11, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,1,0,0],![1,1,1,0,1,0,0,0,1],![1,1,1,0,0,1,1,0,1],![0,0,1,0,1,0,0,0,1],![1,1,0,0,0,1,0,0,0],![0,0,0,1,0,1,1,0,0],![0,1,0,0,1,1,0,0,0],![0,1,0,1,0,0,0,0,0],![0,1,0,1,1,1,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,1,1,0,1,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 74754364503 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_74754364503

theorem no_support_124590607505_50 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 5, 7, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 5, 7, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_124590607505_50

theorem no_support_124590607505_51 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_124590607505_51

theorem no_odd_373771822515 :
    ∀ {f : Pell.Solution₁ (373771822515 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,0,0,0,0],![0,0,0,0,1,0,0,1,1,1],![0,1,1,1,0,1,1,1,0,0],![0,0,0,1,0,1,1,0,1,0],![0,0,0,0,1,0,1,1,0,0],![0,0,0,1,1,0,0,0,1,0],![0,1,1,0,1,1,1,1,0,1],![0,0,1,1,1,1,1,0,0,1],![1,0,1,1,0,0,1,1,0,0],![1,1,0,1,0,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 373771822515 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_373771822515

theorem no_odd_117471144219 :
    ∀ {f : Pell.Solution₁ (117471144219 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,1,0,1],![1,1,1,1,0,1,0,0,1],![1,0,0,0,0,1,1,1,0],![0,0,1,0,1,0,0,0,1],![1,1,0,1,1,0,0,0,0],![0,1,1,0,1,0,1,1,1],![1,0,0,0,1,0,0,1,0],![1,0,1,1,0,0,1,0,0],![1,0,1,1,1,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 117471144219 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_117471144219

theorem no_odd_587355721095 :
    ∀ {f : Pell.Solution₁ (587355721095 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,1,0,1,0,1],![1,0,1,1,0,0,1,1,0,0],![1,1,1,1,1,0,1,0,0,1],![0,1,1,0,0,1,0,0,1,1],![1,1,0,0,0,0,1,1,1,0],![0,1,1,0,1,0,1,0,1,1],![1,1,1,0,0,0,1,0,0,0],![0,0,1,1,0,0,1,0,1,1],![1,0,0,0,1,0,0,0,0,0],![1,1,0,1,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 587355721095 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_587355721095

theorem no_odd_274099336511 :
    ∀ {f : Pell.Solution₁ (274099336511 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![7,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,0,1,0,1,1],![0,0,0,1,0,1,1,0,0],![0,0,0,0,1,1,1,1,1],![0,0,0,1,0,0,1,1,1],![0,0,1,1,0,1,0,0,1],![1,0,0,1,0,0,0,0,1],![1,0,0,1,1,0,1,1,1],![1,1,1,0,1,0,0,0,0],![0,1,0,0,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 274099336511 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_274099336511

theorem no_odd_13016610915 :
    ∀ {f : Pell.Solution₁ (13016610915 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,23,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,1],![1,1,1,0,0,1,0,0,1],![0,1,0,1,1,1,1,1,1],![1,0,0,1,1,0,1,1,1],![1,1,0,0,1,1,1,0,1],![1,1,0,0,1,0,0,1,0],![1,1,1,0,0,0,1,0,0],![1,1,0,0,0,1,1,1,0],![1,1,0,1,0,0,1,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 13016610915 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_13016610915

theorem no_support_26033221830_57 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 7, 13, 29} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 17, 37} : Finset ℕ), (q : ℤ) ∣ (-21 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 7, 13, 29} {5, 17, 37} (-21)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_26033221830_57

theorem no_support_26033221830_58 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 7, 13, 29, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 17, 37} : Finset ℕ), (q : ℤ) ∣ (-21 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 7, 13, 29, 31} {5, 17, 37} (-21)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_26033221830_58

theorem no_odd_33843188379 :
    ∀ {f : Pell.Solution₁ (33843188379 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,23,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![1,1,0,0,1,1,0,0,0],![0,1,1,1,0,1,0,0,0],![0,1,0,1,1,1,1,1,1],![1,0,1,1,0,1,0,1,0],![1,1,1,1,1,1,1,0,0],![0,0,0,1,0,1,0,1,1],![1,1,1,1,0,0,0,1,0],![1,1,1,1,1,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 33843188379 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_33843188379

theorem no_odd_169215941895 :
    ∀ {f : Pell.Solution₁ (169215941895 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({29, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,19,23,37,41]
  let Q : Finset ℕ := {29, 31}
  let H : Finset ℕ := {29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,0,1,0,1],![0,1,1,1,1,0,0,1,0,1],![1,0,1,0,1,1,1,0,0,0],![1,1,1,1,0,0,0,0,0,1],![0,1,1,0,0,1,0,0,0,1],![1,0,0,1,0,1,1,0,0,0],![1,1,1,0,0,1,0,1,0,0],![0,0,1,1,0,1,1,0,0,1],![0,1,1,0,0,0,1,1,0,1],![1,0,1,0,1,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![1,1,1,1,0,0,1,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 169215941895 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_169215941895

theorem no_odd_11229433215 :
    ∀ {f : Pell.Solution₁ (11229433215 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,0,1,1,0],![1,1,1,1,1,1,1,0,0],![1,1,1,1,1,0,0,0,0],![1,1,1,1,0,1,0,0,1],![0,1,1,0,0,0,1,0,1],![0,1,0,1,1,0,0,0,1],![1,1,0,0,0,1,0,1,0],![1,0,0,0,1,1,1,1,0],![0,0,0,1,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 11229433215 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_11229433215

theorem no_odd_19396293735 :
    ∀ {f : Pell.Solution₁ (19396293735 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,29,37,41]
  let Q : Finset ℕ := {11, 23, 31}
  let H : Finset ℕ := {23, 31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,1,1,1],![0,0,1,0,1,0,0,1,0],![1,0,1,0,1,0,1,1,1],![1,1,1,1,0,0,1,0,1],![1,0,1,1,0,0,1,1,0],![0,0,1,1,1,0,1,1,1],![1,1,0,0,0,0,1,0,1],![1,0,0,1,0,0,0,0,1],![1,1,0,0,1,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 31 then (![1,0,1,1,1,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 19396293735 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_19396293735

theorem no_odd_30479890155 :
    ∀ {f : Pell.Solution₁ (30479890155 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,19,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,1,1,0,1],![1,0,0,1,0,0,0,1,0],![0,1,0,1,0,1,0,1,0],![1,1,0,0,1,0,0,0,0],![0,1,0,0,1,1,0,1,1],![1,0,1,0,1,1,0,0,0],![0,1,1,1,1,0,1,0,1],![1,1,0,0,0,0,1,1,0],![0,1,1,1,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 30479890155 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_30479890155

theorem no_support_42671846217_64 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 17, 19} : Finset ℕ))
    (hc : ∀ q ∈ ({29, 41} : Finset ℕ), (q : ℤ) ∣ (-10659 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 17, 19} {29, 41} (-10659)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_42671846217_64

theorem no_support_42671846217_65 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 17, 19, 23} : Finset ℕ))
    (hc : ∀ q ∈ ({29, 41} : Finset ℕ), (q : ℤ) ∣ (-10659 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 17, 19, 23} {29, 41} (-10659)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_42671846217_65

theorem no_odd_71119743695 :
    ∀ {f : Pell.Solution₁ (71119743695 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,1,1,1],![0,0,0,1,1,1,1,0,1],![1,1,0,1,0,0,0,0,0],![0,1,1,1,0,1,0,0,0],![1,0,1,0,0,0,1,0,0],![0,0,1,1,0,0,0,1,0],![0,0,1,0,1,0,0,1,0],![0,1,0,0,1,0,0,0,1],![0,0,1,0,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 71119743695 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_71119743695

theorem no_odd_23479723995 :
    ∀ {f : Pell.Solution₁ (23479723995 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,23,29,37,41]
  let Q : Finset ℕ := {11, 19, 31}
  let H : Finset ℕ := {11, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,1,1,0],![0,0,1,0,1,1,1,0,0],![1,1,1,0,1,1,1,0,0],![0,1,0,1,0,0,0,1,0],![1,1,1,0,1,0,0,1,0],![0,1,1,1,0,0,0,0,0],![1,0,1,1,1,0,1,0,0],![0,1,0,1,1,1,0,1,0],![1,0,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,1,0,1,1,0,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 23479723995 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_23479723995

theorem no_odd_36896709135 :
    ∀ {f : Pell.Solution₁ (36896709135 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,23,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![0,0,1,1,1,0,1,1,0],![1,1,1,0,1,1,1,0,0],![1,0,0,0,1,0,1,0,1],![0,1,1,0,1,0,0,0,0],![0,0,1,1,0,0,0,1,0],![0,1,1,0,0,0,0,1,1],![1,0,0,0,1,0,0,0,0],![0,1,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 36896709135 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_36896709135

theorem no_support_86092321315_69 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 41} {37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_86092321315_69

theorem no_support_86092321315_70 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 13, 17} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 3, 11, 41} {5, 13, 17} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_86092321315_70

theorem no_odd_22204806855 :
    ∀ {f : Pell.Solution₁ (22204806855 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,19,23,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,1],![0,1,1,1,0,1,0,1,0],![1,1,0,0,1,1,1,0,1],![0,0,0,0,1,0,1,0,0],![0,1,1,1,1,0,0,1,1],![0,1,0,1,0,0,1,0,0],![0,1,0,1,1,1,1,1,1],![1,1,0,0,1,1,0,0,0],![1,1,1,1,0,0,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 22204806855 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_22204806855

theorem no_odd_75496343307 :
    ∀ {f : Pell.Solution₁ (75496343307 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,11,17,19,23,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,1,1],![1,0,1,0,1,0,1,1,0],![1,0,0,0,1,1,0,1,1],![1,0,1,1,1,0,0,0,0],![1,1,1,1,1,1,1,0,0],![0,1,1,1,1,0,0,0,1],![0,0,1,1,1,1,1,1,1],![0,1,1,0,0,1,0,0,1],![1,1,1,1,0,0,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 75496343307 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_75496343307

theorem no_odd_377481716535 :
    ∀ {f : Pell.Solution₁ (377481716535 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,17,19,23,29,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,1,1,0,0,0,0],![0,1,1,0,1,1,1,1,1,1],![1,0,0,0,0,1,1,0,0,0],![1,1,0,0,0,0,0,1,0,1],![1,0,0,0,0,0,0,1,1,0],![0,0,0,1,1,1,1,1,0,1],![0,0,1,1,1,0,1,1,1,1],![0,1,0,0,0,1,0,1,1,1],![1,0,0,0,1,1,1,1,1,0],![0,1,0,0,1,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 377481716535 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_377481716535

theorem no_support_754963433070_74 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 11, 13, 17, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 37} : Finset ℕ), (q : ℤ) ∣ (15334 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 11, 13, 17, 41} {5, 37} (15334)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_754963433070_74

theorem no_odd_63730679415 :
    ∀ {f : Pell.Solution₁ (63730679415 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {7, 11, 31}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,0,0,0,1],![1,0,1,0,0,0,1,1,1],![0,0,0,1,0,1,0,0,1],![1,0,0,0,0,1,1,0,1],![0,1,0,1,0,0,0,0,0],![0,1,1,0,0,1,1,1,0],![0,0,0,0,0,1,1,1,1],![0,0,0,1,0,1,1,0,0],![1,1,0,0,0,1,0,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,0,1,1,0,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 63730679415 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_63730679415

theorem no_odd_981452462991 :
    ∀ {f : Pell.Solution₁ (981452462991 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,7,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {5, 31}
  let H : Finset ℕ := {5, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,1,1,0,0,0],![1,0,0,1,0,0,0,0,1,0],![0,0,0,1,0,1,0,0,1,0],![0,1,1,0,1,0,1,1,0,0],![1,1,0,0,1,1,0,0,1,0],![0,1,1,1,0,1,0,0,0,0],![0,0,1,0,1,1,1,1,1,0],![1,1,0,0,0,0,1,0,0,0],![0,0,1,1,1,1,1,0,1,0],![1,0,1,1,0,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,1,1,1,0,1,1,0,0] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 981452462991 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_981452462991

theorem no_odd_13416097695 :
    ∀ {f : Pell.Solution₁ (13416097695 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,1],![1,0,0,0,0,1,1,0,0],![1,1,1,0,0,1,0,0,1],![1,1,0,1,0,0,1,1,0],![0,1,0,1,1,1,1,1,1],![1,0,1,0,1,1,0,1,0],![0,1,1,1,0,1,0,1,1],![1,1,1,0,1,0,1,1,1],![1,1,0,1,0,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 13416097695 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_13416097695

theorem no_odd_45614732163 :
    ∀ {f : Pell.Solution₁ (45614732163 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,31,37,41]
  let Q : Finset ℕ := {5, 23, 29}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,0,0,0],![0,0,1,0,0,1,0,1,1],![0,1,0,0,0,1,0,0,0],![0,1,1,0,1,1,0,1,1],![0,0,0,1,0,1,0,0,1],![1,0,1,0,1,1,0,0,0],![1,1,0,1,0,1,0,0,0],![1,1,0,1,1,0,0,1,0],![1,1,0,1,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,1,1,0,0,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 45614732163 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_45614732163

theorem no_odd_228073660815 :
    ∀ {f : Pell.Solution₁ (228073660815 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,19,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,1,0,1,1],![0,1,0,0,1,1,0,1,0,1],![1,0,1,1,0,0,1,1,0,0],![1,0,1,1,1,1,1,1,0,1],![1,0,0,1,1,0,1,0,0,0],![1,1,0,1,1,1,0,1,0,0],![0,0,1,1,1,1,0,1,1,1],![1,0,1,1,1,0,0,0,1,0],![1,0,0,0,1,1,1,1,1,0],![1,1,0,1,1,0,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 228073660815 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_228073660815

theorem no_odd_16240539315 :
    ∀ {f : Pell.Solution₁ (16240539315 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,23,31,37,41]
  let Q : Finset ℕ := {17, 19, 29}
  let H : Finset ℕ := {17, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,0,0,0,0,1,0],![1,1,1,1,1,1,1,0,0],![1,1,1,0,0,0,1,1,0],![0,1,0,1,1,1,1,1,0],![1,1,0,1,1,0,1,0,0],![1,1,0,0,1,0,0,1,0],![1,1,1,0,1,1,0,0,0],![1,0,0,0,1,1,1,1,0],![0,0,1,0,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![1,0,0,0,1,0,1,0,1] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 16240539315 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_16240539315

theorem no_odd_21237628335 :
    ∀ {f : Pell.Solution₁ (21237628335 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,23,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,0,1,1],![1,1,1,1,1,1,1,0,0],![0,1,0,1,1,1,1,1,1],![1,1,1,0,0,0,1,1,1],![1,1,0,0,1,0,0,1,0],![1,1,0,1,0,0,1,0,0],![1,1,1,0,0,1,0,0,0],![1,0,0,0,1,1,1,1,0],![1,0,0,0,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 21237628335 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_21237628335

theorem no_odd_55217833671 :
    ∀ {f : Pell.Solution₁ (55217833671 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,23,31,37,41]
  let Q : Finset ℕ := {5, 19, 29}
  let H : Finset ℕ := {5, 19, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![0,1,1,1,1,1,0,0,1],![1,1,1,0,1,1,1,0,1],![1,0,0,0,1,0,0,0,1],![1,1,0,0,0,1,0,0,1],![0,1,1,1,0,1,0,0,1],![1,1,0,1,0,0,1,0,1],![0,0,1,0,0,1,1,0,0],![1,1,1,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 29 then (![0,1,1,1,1,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 55217833671 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_55217833671

theorem no_odd_276089168355 :
    ∀ {f : Pell.Solution₁ (276089168355 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,17,23,31,37,41]
  let Q : Finset ℕ := {19, 29}
  let H : Finset ℕ := {19, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,1,0,0,1,0],![1,0,0,0,0,0,0,1,0,0],![1,1,1,0,0,1,0,0,1,0],![1,0,0,1,0,1,0,0,0,0],![1,1,1,0,1,1,0,1,0,0],![0,1,1,1,1,0,0,1,0,0],![0,0,0,1,1,0,0,0,1,0],![0,0,1,1,0,0,0,1,1,0],![0,0,1,1,1,1,0,0,1,0],![1,1,1,1,0,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,1,1,1,0,0,0,0,1,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 276089168355 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_276089168355

theorem no_odd_44081463855 :
    ∀ {f : Pell.Solution₁ (44081463855 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 17, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,19,23,31,37,41]
  let Q : Finset ℕ := {7, 17, 29}
  let H : Finset ℕ := {29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,0,0,1],![0,0,0,1,1,0,0,0,1],![0,1,0,0,0,0,1,0,0],![1,0,0,0,0,0,0,1,0],![1,1,0,0,1,0,1,1,0],![1,0,1,1,1,0,0,0,0],![1,0,0,1,1,0,1,0,0],![0,1,1,1,0,0,0,1,1],![0,1,1,0,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![1,0,0,1,0,0,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 44081463855 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_44081463855

theorem no_odd_102856748995 :
    ∀ {f : Pell.Solution₁ (102856748995 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,19,23,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,0,1,0,0],![1,0,1,0,1,1,0,1,0],![0,1,0,1,0,1,1,1,0],![0,1,0,0,1,1,0,0,1],![1,0,1,1,0,1,1,0,0],![1,1,0,0,1,0,1,1,1],![0,1,1,1,1,0,0,0,0],![1,0,1,0,1,0,1,0,0],![0,0,1,0,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 102856748995 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_102856748995

theorem no_odd_36683176215 :
    ∀ {f : Pell.Solution₁ (36683176215 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 13, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,17,19,23,31,37,41]
  let Q : Finset ℕ := {11, 13, 29}
  let H : Finset ℕ := {13, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,0,1,1,0,1],![0,1,1,1,0,0,0,0,1],![1,0,1,0,1,1,1,0,0],![0,1,0,1,0,1,0,0,0],![0,0,1,0,1,1,0,0,0],![1,0,1,1,1,1,1,0,1],![1,0,0,1,1,1,0,0,1],![1,0,1,0,0,0,1,0,1],![1,1,0,0,1,1,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,1,1,0,0,1,0,1] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 36683176215 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_36683176215

theorem no_odd_57644991195 :
    ∀ {f : Pell.Solution₁ (57644991195 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,17,19,23,31,37,41]
  let Q : Finset ℕ := {7, 13, 29}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,1,0,0,0],![1,0,1,0,1,1,1,0,0],![0,1,0,0,0,0,1,0,0],![1,0,1,1,1,0,0,0,0],![0,0,0,1,1,1,1,0,1],![0,1,0,1,0,0,1,0,1],![0,0,1,1,1,0,1,0,1],![0,1,0,0,1,1,1,0,1],![1,0,0,0,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,0,0,1,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 57644991195 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_57644991195

theorem no_odd_95376258159 :
    ∀ {f : Pell.Solution₁ (95376258159 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {5, 11, 29}
  let H : Finset ℕ := {5, 11, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,0,1,0,1,0,0],![0,1,1,1,1,0,1,0,0],![0,0,1,0,1,1,1,0,0],![1,0,1,1,1,1,1,0,0],![1,0,0,1,1,0,0,0,0],![0,1,0,0,1,1,0,0,0],![1,0,0,0,1,0,1,0,0],![0,0,0,1,0,1,0,0,0],![0,1,1,1,0,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 11 then (![1,0,0,1,1,0,0,0,1] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,1,0,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 95376258159 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_95376258159

theorem no_odd_749384885535 :
    ∀ {f : Pell.Solution₁ (749384885535 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,11,13,17,19,23,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,1],![1,0,0,0,0,1,0,1,0,0],![0,1,0,0,0,1,1,1,0,1],![0,0,1,1,1,1,1,0,1,0],![0,0,1,0,0,0,1,1,1,1],![1,1,0,0,1,0,0,0,1,0],![1,1,0,1,0,0,1,1,0,0],![1,0,0,0,0,0,1,1,0,1],![0,0,1,0,1,0,1,1,0,0],![1,0,1,1,0,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 749384885535 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_749384885535

theorem no_support_5245694198745_90 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 23, 29, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 13, 37, 41} : Finset ℕ), (q : ℤ) ∣ (23529 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 23, 29, 31} {5, 13, 37, 41} (23529)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_5245694198745_90

theorem no_odd_49730347095 :
    ∀ {f : Pell.Solution₁ (49730347095 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![1,0,0,1,0,0,0,1,0],![1,0,1,1,0,0,1,0,1],![0,0,1,1,0,0,0,1,0],![1,0,0,1,0,1,0,0,1],![1,0,0,1,1,1,0,1,0],![0,1,1,0,1,1,0,1,1],![1,1,0,0,0,1,0,1,0],![1,0,1,0,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 49730347095 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_49730347095

theorem no_odd_116037476555 :
    ∀ {f : Pell.Solution₁ (116037476555 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,29,31,37,41]
  let Q : Finset ℕ := {3, 19, 23}
  let H : Finset ℕ := {3, 19, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,1,0,0],![0,1,1,0,0,0,1,0,0],![1,1,0,1,0,0,0,0,0],![1,1,1,1,1,1,0,0,0],![0,0,1,0,1,0,0,0,0],![0,0,1,1,0,0,0,0,0],![0,1,0,1,1,1,0,0,0],![0,0,1,1,0,1,1,0,0],![1,0,1,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,0,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 19 then (![1,1,0,0,1,1,1,0,1] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 116037476555 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_116037476555

theorem no_odd_29928217935 :
    ∀ {f : Pell.Solution₁ (29928217935 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 17, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,19,29,31,37,41]
  let Q : Finset ℕ := {13, 17, 23}
  let H : Finset ℕ := {17, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,1,0,0],![0,0,0,1,1,1,1,0,0],![1,0,1,0,1,0,0,1,0],![1,0,1,1,1,1,1,1,0],![0,1,0,1,0,1,0,1,0],![1,1,1,0,0,1,1,0,0],![1,0,1,0,1,1,0,0,0],![1,0,0,0,0,1,0,1,0],![1,0,1,1,0,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,1,1,1,0,1,0,0,1] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 29928217935 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_29928217935

theorem no_support_70739424210_94 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 13, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 29, 37} : Finset ℕ), (q : ℤ) ∣ (-1209 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 13, 23, 31} {5, 29, 37} (-1209)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_70739424210_94

theorem no_odd_77813366631 :
    ∀ {f : Pell.Solution₁ (77813366631 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,19,29,31,37,41]
  let Q : Finset ℕ := {5, 17, 23}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,0,0,0,1,0],![1,0,0,0,0,1,0,1,0],![0,1,0,1,0,0,0,0,0],![1,0,0,0,1,0,1,1,0],![1,1,1,1,1,1,1,0,0],![1,1,0,1,0,1,1,1,0],![1,0,1,0,0,0,1,1,0],![1,0,0,1,1,1,1,1,0],![0,0,0,0,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,1,1,0,0,1,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 77813366631 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_77813366631

theorem no_odd_389066833155 :
    ∀ {f : Pell.Solution₁ (389066833155 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,19,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,1,0,1,1],![0,0,1,1,1,0,1,1,1,1],![1,1,0,0,0,1,0,1,1,0],![0,0,1,0,1,1,1,1,0,0],![1,0,0,0,0,0,1,0,1,0],![1,0,1,1,0,1,0,1,0,0],![1,0,1,0,1,0,1,1,1,0],![1,1,0,1,0,1,1,0,1,0],![0,1,1,1,0,0,0,1,1,1],![0,1,0,0,1,0,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 389066833155 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_389066833155

theorem no_odd_101755940979 :
    ∀ {f : Pell.Solution₁ (101755940979 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,17,19,29,31,37,41]
  let Q : Finset ℕ := {5, 13, 23}
  let H : Finset ℕ := {5, 13, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,1,0,1],![1,1,1,0,1,0,1,0,0],![1,1,1,1,1,0,1,0,1],![0,0,0,0,1,0,0,0,1],![1,1,1,1,1,1,1,0,0],![1,0,1,0,1,0,0,0,0],![0,1,1,0,1,1,0,0,1],![0,0,0,1,0,1,1,0,1],![1,0,0,1,0,1,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 13 then (![1,0,1,1,0,1,0,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 101755940979 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_101755940979

theorem no_support_203511881958_98 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 13, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (4123 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 13, 19, 23, 31} {17, 37, 41} (4123)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_203511881958_98

theorem no_support_203511881958_99 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 13, 19, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (4123 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 13, 19, 31} {17, 37, 41} (4123)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_203511881958_99

theorem no_odd_508779704895 :
    ∀ {f : Pell.Solution₁ (508779704895 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,17,19,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,0,1,0,0],![0,0,0,1,0,0,1,0,1,1],![1,1,1,0,1,1,0,0,1,0],![1,1,1,1,0,0,1,0,0,1],![0,1,1,0,1,0,0,0,0,1],![1,0,0,1,1,1,0,0,0,0],![0,1,0,1,1,1,1,1,1,1],![1,1,0,0,1,0,0,0,0,0],![0,1,1,1,0,0,0,1,1,1],![0,1,0,1,0,1,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 508779704895 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_508779704895

theorem no_odd_85897872255 :
    ∀ {f : Pell.Solution₁ (85897872255 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {7, 11, 23}
  let H : Finset ℕ := {7, 11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,0,0,1,0,1,0],![1,0,1,0,1,1,1,1,0],![0,1,1,0,0,0,0,0,0],![0,0,1,0,1,1,1,0,0],![1,1,0,1,0,1,1,1,0],![0,1,0,0,0,0,1,0,0],![0,1,1,1,0,1,0,1,0],![1,1,0,0,1,0,1,1,0],![1,0,0,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,1,1,1,0,1,0,1] : Fin 9 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 85897872255 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_85897872255

theorem no_odd_200428368595 :
    ∀ {f : Pell.Solution₁ (200428368595 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 11, 23}
  let H : Finset ℕ := {23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,1,1,0],![1,1,1,0,0,0,0,0,0],![1,0,0,1,0,1,1,1,0],![1,1,1,0,0,0,1,1,0],![0,1,1,1,1,0,0,0,0],![0,1,0,0,1,0,0,0,0],![0,0,1,0,1,0,1,0,0],![0,0,0,1,0,1,0,0,0],![1,1,1,0,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,0,0,1,1,1,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 200428368595 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_200428368595

theorem no_odd_314958864935 :
    ∀ {f : Pell.Solution₁ (314958864935 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 7, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 7, 23}
  let H : Finset ℕ := {3, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,0,1,0],![0,1,1,0,1,1,1,1,0],![1,1,1,1,0,0,1,0,0],![1,0,1,0,0,0,0,1,0],![0,1,0,1,1,0,0,0,0],![0,1,1,0,1,0,0,0,0],![1,1,1,0,0,1,1,1,0],![0,1,0,1,0,1,1,0,0],![0,0,1,0,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 314958864935 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_314958864935

theorem no_odd_1322827232727 :
    ∀ {f : Pell.Solution₁ (1322827232727 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,7,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,1],![0,0,1,1,1,0,1,0,1,0],![0,0,0,1,0,0,0,1,0,1],![1,0,0,0,1,0,1,0,0,1],![1,0,0,1,1,1,0,1,0,0],![0,0,1,1,0,0,0,0,1,0],![1,0,0,1,0,1,0,1,1,1],![1,1,0,0,0,1,0,0,1,1],![0,1,1,1,0,1,1,0,0,1],![1,0,1,1,1,0,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 1322827232727 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_1322827232727

theorem no_odd_36228895395 :
    ∀ {f : Pell.Solution₁ (36228895395 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,1,0,1],![1,1,1,1,1,1,1,0,0],![1,1,1,0,1,0,0,1,0],![1,1,1,1,0,1,0,0,1],![0,1,1,1,0,0,1,1,1],![0,1,0,1,1,1,1,1,1],![1,1,0,1,0,0,1,1,0],![1,0,0,1,1,0,0,0,0],![1,0,1,0,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 36228895395 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_36228895395

theorem no_odd_94195128027 :
    ∀ {f : Pell.Solution₁ (94195128027 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {5, 17, 19}
  let H : Finset ℕ := {17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![0,1,1,1,1,0,0,0,1],![1,1,1,0,1,0,1,0,1],![1,0,0,0,0,1,0,0,1],![0,1,1,1,1,1,0,0,1],![1,1,0,0,1,0,0,0,1],![0,1,1,0,0,0,1,0,1],![1,0,0,1,1,0,1,0,0],![1,1,1,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,1,1,1,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 94195128027 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_94195128027

theorem no_odd_123178244343 :
    ∀ {f : Pell.Solution₁ (123178244343 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,11,17,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,1],![0,1,1,0,0,1,1,1,1],![0,0,0,0,1,1,0,1,1],![1,0,0,0,1,0,1,1,1],![1,1,0,0,0,1,1,1,1],![0,0,1,1,1,1,1,1,1],![0,1,1,1,0,0,1,0,1],![0,0,1,0,1,1,1,0,0],![1,1,1,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 123178244343 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_123178244343

theorem no_odd_615891221715 :
    ∀ {f : Pell.Solution₁ (615891221715 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,17,23,29,31,37,41]
  let Q : Finset ℕ := {13, 19}
  let H : Finset ℕ := {13, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,1,0,0],![0,1,0,1,0,1,0,1,0,0],![1,0,1,0,0,1,0,0,1,0],![0,0,1,0,0,1,0,1,1,0],![1,0,0,0,0,0,1,0,1,0],![0,0,0,1,0,0,0,0,1,0],![1,1,1,0,1,0,1,1,0,0],![0,1,1,1,1,1,1,0,0,0],![0,1,0,1,0,0,1,0,1,0],![1,1,1,1,1,0,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,1,0,1,0,0,0,1] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 615891221715 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_615891221715

theorem no_odd_103981634835 :
    ∀ {f : Pell.Solution₁ (103981634835 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,5,13,17,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,0,0,0,1],![1,1,1,1,1,1,1,0,0],![1,1,0,1,1,0,1,0,1],![0,1,1,1,0,0,1,1,1],![1,1,1,0,1,0,1,0,0],![1,1,0,1,0,0,0,1,0],![0,1,1,0,1,1,0,1,0],![1,0,0,0,0,1,0,1,1],![0,0,1,1,0,1,1,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 103981634835 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_103981634835

theorem no_odd_242623814615 :
    ∀ {f : Pell.Solution₁ (242623814615 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![5,7,13,17,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,0,0],![1,0,1,0,0,1,1,0,1],![1,0,0,0,1,0,0,0,0],![1,1,1,1,0,1,0,0,1],![1,0,0,1,0,1,1,0,0],![1,1,0,1,1,0,1,0,1],![1,1,0,0,1,1,1,1,0],![0,0,1,1,0,0,1,0,0],![0,0,0,0,1,1,0,1,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 242623814615 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_242623814615

theorem no_support_485247629230_111 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 11, 19, 23, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({13, 17, 37} : Finset ℕ), (q : ℤ) ∣ (-1886 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 11, 19, 23, 41} {13, 17, 37} (-1886)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_485247629230_111

theorem no_odd_381265994395 :
    ∀ {f : Pell.Solution₁ (381265994395 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![5,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,0,0],![1,1,0,1,1,0,1,0,1],![1,0,1,0,1,1,0,0,1],![1,1,1,0,0,0,0,1,0],![1,1,1,0,1,0,1,0,0],![1,0,0,1,0,1,1,1,1],![1,1,0,0,1,1,1,1,0],![0,0,1,0,0,1,1,1,1],![0,1,0,0,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 381265994395 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_381265994395

theorem no_support_2668861960765_113 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 41} {37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_2668861960765_113

theorem no_support_2668861960765_114 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 19, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 13, 29} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 19, 41} {5, 13, 29} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_2668861960765_114

theorem no_odd_8006585882295 :
    ∀ {f : Pell.Solution₁ (8006585882295 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 11 → ℕ := ![3,5,7,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,1,1,1,0,1],![1,1,1,1,1,1,1,1,1,0,0],![1,1,0,1,0,0,1,0,0,0,0],![1,1,0,0,1,0,1,0,1,1,1],![0,1,1,0,0,1,0,0,0,0,1],![0,1,0,0,0,1,1,1,0,0,1],![0,1,1,1,0,0,0,0,1,1,1],![0,1,0,1,1,0,0,0,0,1,1],![1,1,1,1,0,1,0,0,0,1,0],![1,0,1,0,0,0,1,0,0,1,0],![1,0,1,1,1,0,0,1,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 8006585882295 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_8006585882295

theorem no_odd_62577182955 :
    ∀ {f : Pell.Solution₁ (62577182955 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,19,23,29,31,37,41]
  let Q : Finset ℕ := {11, 13, 17}
  let H : Finset ℕ := {13, 17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,0,0,1],![0,0,0,1,0,0,0,0,1],![1,0,0,1,0,1,1,0,0],![0,0,0,1,0,1,0,0,0],![0,1,1,0,0,0,0,0,0],![1,1,0,0,1,1,1,0,0],![0,0,0,1,1,0,1,0,0],![1,1,1,1,1,0,1,0,1],![0,1,1,1,0,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,1,1,0,1,0,1,1,1] : Fin 9 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 62577182955 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_62577182955

theorem no_odd_98335573215 :
    ∀ {f : Pell.Solution₁ (98335573215 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {7, 13, 17}
  let H : Finset ℕ := {7, 13, 17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,0,1,0],![1,0,0,0,0,0,0,1,0],![0,0,0,1,1,0,1,0,0],![1,1,0,1,0,1,1,1,0],![1,1,1,0,1,1,0,0,0],![1,1,0,1,1,0,0,1,0],![1,1,0,0,1,0,1,0,0],![1,0,1,0,1,0,0,0,0],![0,0,1,0,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 13 then (![0,1,1,1,1,0,1,0,1] : Fin 9 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 98335573215 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_98335573215

theorem no_odd_229449670835 :
    ∀ {f : Pell.Solution₁ (229449670835 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 13, 17}
  let H : Finset ℕ := {3, 17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,0,0],![1,1,1,0,0,0,1,0,0],![0,0,0,1,0,1,0,0,0],![0,1,0,0,1,0,0,1,0],![1,1,0,1,0,1,0,1,0],![0,0,0,0,0,1,0,1,0],![0,0,1,0,1,1,1,1,0],![1,1,1,0,1,0,0,1,0],![1,0,0,1,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,0,1,1,1,0,0,0] : Fin 9 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 229449670835 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_229449670835

theorem no_odd_162700675683 :
    ∀ {f : Pell.Solution₁ (162700675683 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 9 → ℕ := ![3,7,13,19,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,1,1,1],![1,0,1,0,0,0,0,1,0],![0,0,0,1,0,1,0,0,0],![0,1,1,1,0,0,1,1,1],![0,1,0,1,1,1,0,1,1],![1,0,0,0,1,0,1,0,1],![0,1,1,0,1,0,1,1,0],![1,1,0,1,1,0,1,0,1],![0,1,0,1,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 162700675683 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_162700675683

theorem no_odd_255672490359 :
    ∀ {f : Pell.Solution₁ (255672490359 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 7, 17}
  let H : Finset ℕ := {5, 7}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,0,0,0,1,0],![1,1,0,0,1,0,0,0,0],![1,0,0,0,0,1,0,1,0],![0,1,1,0,1,0,1,0,0],![1,0,0,0,1,1,1,0,0],![0,1,0,1,1,0,0,1,0],![1,0,0,1,0,0,1,1,0],![1,0,1,0,1,0,1,0,0],![0,0,1,1,1,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,1,1,1,1,0,1] : Fin 9 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 255672490359 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_255672490359

theorem no_support_596569144171_121 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 41} {37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_596569144171_121

theorem no_support_596569144171_122 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 13, 17} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 3, 11, 41} {5, 13, 17} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_596569144171_122

theorem no_support_596569144171_123 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 5, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 29, 37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 5, 11, 41} {17, 29, 37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_596569144171_123

theorem no_support_596569144171_124 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 3, 5, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 29, 37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 3, 5, 11, 41} {17, 29, 37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_596569144171_124

theorem no_odd_2982845720855 :
    ∀ {f : Pell.Solution₁ (2982845720855 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![5,7,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 17}
  let H : Finset ℕ := {3, 17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,0,0,1,1],![1,0,1,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0,0,1],![0,0,0,1,1,1,1,0,1,0],![0,0,1,1,0,1,0,0,1,1],![1,1,1,0,1,1,1,0,1,1],![1,1,0,0,1,0,0,0,0,1],![0,1,1,0,1,1,0,0,1,0],![1,1,0,1,0,1,0,0,0,1],![0,1,1,0,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,0,1,1,1,1,1,1,0] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 2982845720855 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_2982845720855

theorem no_odd_212762422047 :
    ∀ {f : Pell.Solution₁ (212762422047 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 11, 13}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,0,1,0],![1,1,0,1,0,0,1,0,0],![1,0,0,0,0,1,0,1,0],![0,1,1,1,1,1,0,0,0],![0,1,1,0,0,1,1,1,0],![1,1,1,0,1,1,0,1,0],![0,0,1,1,0,1,1,0,0],![0,1,0,0,0,1,0,0,0],![1,1,0,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,0,0,1,0,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 212762422047 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_212762422047

theorem no_odd_780128880839 :
    ∀ {f : Pell.Solution₁ (780128880839 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![7,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 13}
  let H : Finset ℕ := {3, 5, 13}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,0,0,0],![0,1,0,0,0,0,0,0,1],![0,1,1,1,0,0,0,0,0],![1,1,1,1,1,1,0,0,0],![1,0,1,1,0,1,0,0,1],![0,0,1,0,0,1,0,0,1],![1,1,1,0,0,1,0,0,1],![1,0,0,0,1,1,0,0,1],![1,0,1,0,0,0,0,0,1]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 5 then (![1,0,0,0,1,0,0,1,1] : Fin 9 → F2) i else if q.1 = 13 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 780128880839 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_780128880839

theorem no_support_3900644404195_128 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 41} {37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_3900644404195_128

theorem no_support_3900644404195_129 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({2, 3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({5, 13, 17} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {2, 3, 11, 41} {5, 13, 17} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_3900644404195_129

theorem no_support_23403866425170_130 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 13, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 13, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_23403866425170_130

theorem no_support_23403866425170_131 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_23403866425170_131

theorem no_odd_658550353955 :
    ∀ {f : Pell.Solution₁ (658550353955 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 7, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 7, 11}
  let H : Finset ℕ := {3, 11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,0,1,0],![0,1,0,1,1,0,1,0,0],![1,1,0,1,1,1,0,1,0],![1,0,0,1,0,0,1,1,0],![0,0,1,0,1,0,1,1,0],![1,0,0,0,0,0,1,0,0],![1,1,0,1,0,0,0,1,0],![0,0,1,0,1,1,0,0,0],![0,0,1,1,0,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,1,1,0,0,0,0] : Fin 9 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 658550353955 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_658550353955

theorem no_odd_2765911486611 :
    ∀ {f : Pell.Solution₁ (2765911486611 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → False := by
  let p : Fin 10 → ℕ := ![3,7,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := ∅
  let H : Finset ℕ := ∅
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,0,1,1,0,1],![0,1,0,1,1,1,1,0,0,0],![0,1,0,0,1,0,0,1,1,1],![1,0,0,1,1,1,1,0,1,0],![1,1,1,1,1,1,1,1,0,0],![0,1,1,0,1,1,1,0,0,1],![1,1,0,1,1,1,0,1,0,1],![1,0,0,1,1,0,1,1,1,1],![0,1,0,1,0,1,0,1,1,1],![0,0,0,0,0,1,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => 0
  have hprod : primeProd univ p = 2765911486611 := by decide
  rw [← hprod]
  intro f hf n hn hx
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx (by simp [Q])

#print axioms no_odd_2765911486611

theorem no_support_7244053893505_134 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 11, 41} : Finset ℕ))
    (hc : ∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (-451 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 11, 41} {37} (-451)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_7244053893505_134

theorem no_odd_21732161680515 :
    ∀ {f : Pell.Solution₁ (21732161680515 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![3,5,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {7}
  let H : Finset ℕ := {7}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0,0,0],![1,1,1,0,0,0,1,0,0,0,0],![1,0,1,0,1,1,1,1,0,0,1],![1,1,1,1,1,0,0,0,1,0,0],![0,1,0,1,0,0,1,0,1,0,1],![1,0,1,0,0,1,0,0,1,0,0],![0,0,0,1,1,1,0,1,0,0,1],![0,0,0,0,1,1,0,1,1,0,1],![0,1,1,0,0,0,1,1,1,0,1],![1,0,1,1,1,0,0,1,0,0,0],![0,0,1,0,0,0,1,1,0,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,1,0,1,1,0,1,0,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 21732161680515 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_21732161680515

theorem no_odd_10141675450907 :
    ∀ {f : Pell.Solution₁ (10141675450907 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![7,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,1,0,0,1],![1,0,0,0,1,1,1,1,0,1],![0,1,0,1,1,0,1,1,0,0],![0,0,1,0,1,0,0,0,0,1],![1,1,1,1,1,1,1,1,0,0],![1,1,1,0,1,1,1,0,0,1],![0,0,0,0,1,0,0,1,0,0],![0,1,0,0,1,1,0,0,0,0],![0,1,0,1,0,1,1,0,0,1],![0,1,0,0,0,0,0,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,0,0,0,1,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 10141675450907 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_10141675450907

theorem no_support_101416754509070_137 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({3, 5, 7, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {3, 5, 7, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_101416754509070_137

theorem no_support_101416754509070_138 (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({5, 7, 19, 23, 31} : Finset ℕ))
    (hc : ∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (474145 : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {5, 7, 19, 23, 31} {17, 37, 41} (474145)
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms no_support_101416754509070_138

theorem no_odd_5898837945 :
    ∀ {f : Pell.Solution₁ (5898837945 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,19,23,29,31]
  let Q : Finset ℕ := {17, 37, 41}
  let H : Finset ℕ := {37, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,0,1,0],![1,1,1,1,1,1,1,0,0],![0,0,1,1,1,0,1,1,0],![0,1,0,1,1,1,1,0,0],![1,0,0,0,0,0,0,1,0],![0,0,1,0,1,1,1,0,0],![1,0,1,1,0,1,1,1,0],![1,1,0,1,1,0,1,0,0],![0,0,1,1,1,1,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,1,1,0,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 5898837945 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_5898837945

theorem no_odd_7357214865 :
    ∀ {f : Pell.Solution₁ (7357214865 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({23, 29, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,19,37,41]
  let Q : Finset ℕ := {23, 29, 31}
  let H : Finset ℕ := {29, 31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,0,1,1,0,0],![1,0,1,0,0,1,1,0,0],![1,1,1,1,0,0,0,1,0],![0,0,1,1,1,1,1,1,0],![1,1,1,1,0,1,0,0,0],![1,1,0,0,1,0,0,1,0],![1,0,0,1,1,0,1,0,0],![1,0,1,1,1,1,0,0,0],![0,1,0,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,0,1,1,0,0,0,1,1] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 7357214865 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_7357214865

theorem no_odd_7713865005 :
    ∀ {f : Pell.Solution₁ (7713865005 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,23,29,31]
  let Q : Finset ℕ := {13, 37, 41}
  let H : Finset ℕ := {37, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0],![1,1,1,1,0,1,1,0,0],![0,1,1,0,1,0,0,0,0],![1,0,1,0,1,0,1,0,0],![1,1,1,0,1,1,0,0,0],![1,1,0,1,1,0,1,0,0],![1,1,0,1,0,1,0,0,0],![1,1,1,0,0,1,0,0,0],![1,1,1,1,0,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,0,0,0,1,1,1,0,0] : Fin 9 → F2) i else if q.1 = 41 then (![1,1,1,0,0,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 7713865005 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_7713865005

theorem no_odd_8490547065 :
    ∀ {f : Pell.Solution₁ (8490547065 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 23, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,29,31,37]
  let Q : Finset ℕ := {19, 23, 41}
  let H : Finset ℕ := {19, 23, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,1,0],![0,1,0,1,1,0,0,1,0],![1,0,1,1,1,0,1,1,0],![0,0,1,1,0,0,1,0,0],![0,0,0,0,0,0,1,1,0],![0,0,1,1,0,0,1,1,0],![1,0,1,0,1,0,0,1,0],![0,0,1,1,1,0,0,0,0],![1,1,1,0,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,1,1,1,1] : Fin 9 → F2) i else if q.1 = 23 then (![0,1,1,1,0,1,1,0,1] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 8490547065 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_8490547065

theorem no_odd_9146807670 :
    ∀ {f : Pell.Solution₁ (9146807670 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({29, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,23,41]
  let Q : Finset ℕ := {29, 31, 37}
  let H : Finset ℕ := {29, 31, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,0,1,0,1],![0,1,1,1,1,0,0,0,0,1],![0,1,0,1,0,0,1,1,0,0],![0,1,0,1,1,0,1,1,1,1],![0,1,0,1,1,1,1,0,0,0],![0,0,1,0,1,0,1,1,1,0],![0,1,1,1,0,1,0,0,1,0],![0,0,1,0,0,0,1,0,1,1],![0,0,1,1,0,0,0,1,1,1],![0,0,0,1,1,1,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,1,0,1,1,1,1,1,0,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 9146807670 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9146807670

theorem no_odd_9408444045 :
    ∀ {f : Pell.Solution₁ (9408444045 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 23, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,13,17,29,31,41]
  let Q : Finset ℕ := {19, 23, 37}
  let H : Finset ℕ := {19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,0,0,1,0],![1,1,1,1,1,0,0,0,0],![1,1,1,1,1,1,1,0,0],![0,0,0,0,1,1,0,1,0],![1,0,0,1,1,0,1,1,0],![1,0,0,1,0,1,0,0,0],![1,0,1,1,0,0,1,0,0],![1,1,0,0,1,0,1,1,0],![0,1,0,1,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![1,0,0,0,0,1,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 9408444045 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9408444045

theorem no_odd_9841827765 :
    ∀ {f : Pell.Solution₁ (9841827765 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,23,31,37]
  let Q : Finset ℕ := {13, 29, 41}
  let H : Finset ℕ := {13, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,0,1,0],![1,1,1,1,0,0,1,1,0],![1,0,1,1,0,1,0,1,0],![0,0,0,0,0,1,1,1,0],![1,1,0,1,1,0,0,1,0],![0,1,1,1,1,1,0,0,0],![1,0,0,1,0,1,0,0,0],![0,1,0,0,1,1,1,1,0],![0,1,1,1,0,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,1,1,1,1,1,1] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 9841827765 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9841827765

theorem no_odd_10880847705 :
    ∀ {f : Pell.Solution₁ (10880847705 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 31, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,23,29,37]
  let Q : Finset ℕ := {11, 31, 41}
  let H : Finset ℕ := {11, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,1,1,0,0,0],![0,1,0,0,1,1,0,1,0],![1,1,0,0,0,0,1,0,0],![0,0,1,1,0,1,0,0,0],![0,0,0,1,0,0,1,0,0],![1,1,0,0,0,1,1,1,0],![0,1,1,1,0,0,0,0,0],![0,0,1,0,0,0,1,1,0],![0,1,0,1,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,1,1,0,0,0,1,1] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 10880847705 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_10880847705

theorem no_odd_10905809145 :
    ∀ {f : Pell.Solution₁ (10905809145 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,19,23,31,41]
  let Q : Finset ℕ := {13, 29, 37}
  let H : Finset ℕ := {13, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,0,0,0,0,1,0,1,0],![0,0,0,1,1,0,1,1,0],![0,0,1,0,0,1,1,0,0],![1,1,1,0,1,0,0,1,0],![0,1,0,1,0,0,1,1,0],![0,1,0,1,1,1,0,1,0],![0,1,1,1,1,1,0,0,0],![1,0,0,1,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,0,0,1,1,1,0,0] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 10905809145 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_10905809145

theorem no_odd_11532931410 :
    ∀ {f : Pell.Solution₁ (11532931410 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({23, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,29,41]
  let Q : Finset ℕ := {23, 31, 37}
  let H : Finset ℕ := {23, 31, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,1,0,0],![0,1,0,1,0,1,0,0,0,1],![0,1,0,1,1,0,0,0,0,1],![0,1,1,0,1,0,0,1,0,1],![0,0,0,0,0,1,0,1,0,0],![0,1,1,0,1,1,1,0,0,0],![0,1,1,1,0,0,1,0,0,1],![0,1,0,0,0,1,1,0,0,1],![0,1,0,0,1,1,0,1,0,0],![0,0,1,0,1,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 23 then (![0,1,1,0,1,0,0,1,0,1] : Fin 10 → F2) i else if q.1 = 31 then (![1,0,1,0,1,1,1,1,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 11532931410 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_11532931410

theorem no_odd_13467764310 :
    ∀ {f : Pell.Solution₁ (13467764310 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,23,31,37]
  let Q : Finset ℕ := {19, 29, 41}
  let H : Finset ℕ := {19, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,1,0,0,1],![0,0,1,1,1,0,0,0,1,0],![0,1,0,0,0,0,0,0,1,0],![0,1,0,0,1,1,0,1,0,1],![0,0,1,1,1,1,1,0,0,0],![0,0,0,0,1,1,1,1,0,1],![0,0,0,1,0,1,1,0,0,1],![0,1,0,0,1,0,1,0,1,0],![0,1,1,1,0,0,0,1,0,0],![0,0,1,0,0,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,1,0,1,1,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 13467764310 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_13467764310

theorem no_odd_13960916970 :
    ∀ {f : Pell.Solution₁ (13960916970 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,23,29,41]
  let Q : Finset ℕ := {19, 31, 37}
  let H : Finset ℕ := {19, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,1,0,1,1,0],![0,1,1,0,1,1,1,1,0,1],![0,1,1,0,1,0,0,1,0,1],![0,1,1,1,1,0,0,0,1,1],![0,1,1,0,1,1,0,1,1,0],![0,0,0,1,1,1,1,1,0,0],![0,0,1,1,1,0,1,1,1,0],![0,1,0,0,0,1,1,0,1,0],![0,1,0,1,1,1,1,0,1,1],![0,0,1,1,0,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,1,0,1,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 13960916970 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_13960916970

theorem no_odd_14665490385 :
    ∀ {f : Pell.Solution₁ (14665490385 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 23, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,29,31,37]
  let Q : Finset ℕ := {11, 23, 41}
  let H : Finset ℕ := {11, 23, 41}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,0,0,1,0],![0,0,1,1,1,0,1,1,0],![0,0,1,0,0,0,1,0,0],![0,1,1,0,1,0,0,1,0],![1,1,1,0,0,0,1,1,0],![1,1,1,1,0,0,0,0,0],![0,1,0,1,1,0,0,0,0],![1,0,0,1,1,0,1,0,0],![0,0,0,0,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,1,0,1,1,0,1,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,1,1,1,0,1,1,1] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 14665490385 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_14665490385

theorem no_odd_14923738830 :
    ∀ {f : Pell.Solution₁ (14923738830 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,23,31,41]
  let Q : Finset ℕ := {19, 29, 37}
  let H : Finset ℕ := {19, 29, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,0,1,0],![0,1,0,1,0,1,0,1,0,1],![0,1,1,1,0,0,1,0,1,1],![0,1,1,1,1,1,0,1,1,0],![0,0,0,0,0,1,0,1,1,0],![0,1,0,1,1,0,1,1,1,0],![0,1,0,0,0,1,1,1,1,1],![0,1,0,0,1,1,0,0,0,0],![0,1,1,0,0,1,1,1,0,0],![0,0,1,1,0,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![1,0,0,0,1,0,0,1,1,1] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 14923738830 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_14923738830

theorem no_odd_16789000305 :
    ∀ {f : Pell.Solution₁ (16789000305 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,19,23,29,31,37]
  let Q : Finset ℕ := {13, 17, 41}
  let H : Finset ℕ := {13, 17}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,1,0,0,0,0],![1,1,0,1,0,0,0,1,0],![1,1,0,1,0,1,0,0,0],![1,1,1,0,1,0,0,0,0],![1,0,1,1,1,0,0,1,0],![0,1,0,1,1,1,0,0,0],![0,1,1,1,1,1,0,1,0],![0,0,0,0,0,1,0,0,0],![0,1,0,1,0,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,0,0,1,0,1,1] : Fin 9 → F2) i else if q.1 = 17 then (![1,1,0,0,0,0,0,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 16789000305 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_16789000305

theorem no_odd_18232771830 :
    ∀ {f : Pell.Solution₁ (18232771830 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,17,19,23,29,31]
  let Q : Finset ℕ := {11, 37, 41}
  let H : Finset ℕ := {37, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,1,0,1,1,0],![0,1,1,1,0,1,0,1,0,0],![0,0,1,1,1,0,1,1,1,0],![0,1,1,1,0,1,1,0,0,0],![0,0,0,0,1,0,1,1,0,1],![0,1,1,0,1,0,0,0,1,0],![0,1,1,0,0,0,0,1,0,1],![0,1,0,0,0,1,0,1,0,1],![0,1,0,1,0,0,1,1,1,1],![0,0,1,0,1,0,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,0,0,1,0,0,0,1,1,1] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 18232771830 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_18232771830

theorem no_odd_18816888090 :
    ∀ {f : Pell.Solution₁ (18816888090 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19, 23, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,29,31,41]
  let Q : Finset ℕ := {19, 23, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,1,0,0,0,0],![0,1,1,1,0,1,1,0,1,0],![0,0,0,1,0,1,1,1,0,1],![0,0,0,0,0,0,0,0,1,1],![0,0,1,0,0,0,1,1,1,0],![0,0,1,0,1,0,0,1,0,0],![0,1,1,0,0,1,0,0,0,0],![0,0,0,1,1,0,0,0,1,0],![0,1,0,0,1,1,1,0,1,1],![0,1,1,1,0,0,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,1,0,0,0,1,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 18816888090 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_18816888090

theorem no_odd_18946958745 :
    ∀ {f : Pell.Solution₁ (18946958745 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,19,23,29,41]
  let Q : Finset ℕ := {7, 31, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![1,0,1,1,1,0,1,0,0],![0,0,0,0,1,0,1,1,0],![1,0,0,0,0,1,1,0,0],![1,0,0,0,1,0,0,0,0],![1,1,0,1,1,0,0,1,0],![1,1,1,0,0,0,1,0,0],![1,0,0,0,1,1,1,1,0],![0,1,1,1,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,0,0,0,1,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 18946958745 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_18946958745

theorem no_odd_19907757870 :
    ∀ {f : Pell.Solution₁ (19907757870 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 29, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,19,23,37,41]
  let Q : Finset ℕ := {17, 29, 31}
  let H : Finset ℕ := {29, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,1,0,0,1],![0,1,0,1,1,1,0,0,1,0],![0,1,1,1,0,0,0,1,0,0],![0,1,0,0,0,1,1,1,1,1],![0,0,1,0,0,1,1,0,1,0],![0,1,1,0,1,1,1,0,0,1],![0,1,0,0,1,0,1,0,1,1],![0,1,1,1,1,1,0,0,1,1],![0,1,0,1,1,0,1,1,1,0],![0,0,0,1,1,0,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,0,0,0,0,1,0,1,0,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 19907757870 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_19907757870

theorem no_odd_20056049013 :
    ∀ {f : Pell.Solution₁ (20056049013 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,23,29,31]
  let Q : Finset ℕ := {5, 37, 41}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![1,1,1,1,1,0,0,1,0],![0,0,0,0,1,0,1,1,0],![1,1,0,0,0,1,0,1,0],![1,1,0,0,1,0,1,1,0],![0,1,0,1,1,0,0,0,0],![0,1,1,0,0,0,1,1,0],![1,0,0,0,1,1,1,1,0],![1,0,1,1,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,0,0,1,1,1,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 20056049013 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_20056049013

theorem no_odd_20733969165 :
    ∀ {f : Pell.Solution₁ (20733969165 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,17,19,31,37,41]
  let Q : Finset ℕ := {11, 23, 29}
  let H : Finset ℕ := {11, 23, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,0,1,0,0,0],![0,1,1,1,0,0,0,0,0],![0,0,1,0,0,1,0,0,0],![0,1,0,1,1,0,0,0,0],![1,1,0,1,0,0,0,0,0],![1,0,0,0,1,1,0,0,0],![1,1,1,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0],![0,0,1,0,0,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,0,0,1,1,0,0,1] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,1,1,1,0,1,1,1] : Fin 9 → F2) i else if q.1 = 29 then (![0,0,0,0,1,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 20733969165 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_20733969165

theorem no_odd_21811618290 :
    ∀ {f : Pell.Solution₁ (21811618290 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,19,23,31,41]
  let Q : Finset ℕ := {13, 29, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,1,1,0,1],![0,1,0,0,1,0,1,0,0,1],![0,1,0,1,1,0,0,1,1,1],![0,1,0,0,1,1,1,1,1,0],![0,0,1,1,1,1,0,1,0,1],![0,1,1,1,1,0,1,1,0,0],![0,1,0,1,0,0,0,1,0,0],![0,1,1,1,1,0,0,0,0,1],![0,1,1,1,0,1,0,0,1,1],![0,0,0,1,0,0,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,1,0,1,0,0,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 21811618290 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_21811618290

theorem no_odd_23262501990 :
    ∀ {f : Pell.Solution₁ (23262501990 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,17,19,23,31,37]
  let Q : Finset ℕ := {11, 29, 41}
  let H : Finset ℕ := {11, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,1,1,0,0],![0,1,0,0,0,1,0,1,1,1],![0,1,1,0,0,0,1,1,0,0],![0,1,0,1,0,0,0,0,1,0],![0,0,1,0,1,1,0,1,0,0],![0,1,1,1,1,1,1,0,0,1],![0,1,0,1,0,0,0,1,0,1],![0,0,0,0,1,0,1,1,1,0],![0,1,1,0,0,1,0,0,0,1],![0,0,0,1,1,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,1,1,0,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 23262501990 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_23262501990

theorem no_odd_23736172845 :
    ∀ {f : Pell.Solution₁ (23736172845 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 17, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,19,23,31,37,41]
  let Q : Finset ℕ := {13, 17, 29}
  let H : Finset ℕ := {17, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,0,0,1,1,0],![1,0,1,0,1,0,0,1,0],![1,1,0,1,0,1,0,0,0],![0,0,0,0,1,0,0,0,0],![1,1,1,1,0,0,0,0,0],![1,1,0,0,0,1,1,0,0],![1,0,0,1,1,1,1,0,0],![1,0,0,0,0,0,0,1,0],![0,0,1,1,0,1,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 29 then (![0,1,0,1,1,1,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 23736172845 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_23736172845

theorem no_odd_26242044465 :
    ∀ {f : Pell.Solution₁ (26242044465 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,19,23,29,37,41]
  let Q : Finset ℕ := {11, 17, 31}
  let H : Finset ℕ := {11, 31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,1,0],![0,1,0,1,1,0,0,1,0],![0,0,1,1,0,1,1,1,0],![1,0,0,0,0,0,1,1,0],![0,0,1,1,1,0,0,0,0],![1,0,1,0,1,0,1,0,0],![1,0,1,1,0,0,0,1,0],![1,1,1,1,1,0,0,0,0],![0,0,1,1,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,1,0,1,0,1,0,0] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 26242044465 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_26242044465

theorem no_odd_26777879205 :
    ∀ {f : Pell.Solution₁ (26777879205 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,11,17,29,31,37,41]
  let Q : Finset ℕ := {13, 19, 23}
  let H : Finset ℕ := {13, 19, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![0,1,0,1,0,1,0,1,0],![1,1,0,0,0,1,0,1,0],![0,1,1,0,0,0,0,0,0],![0,1,1,1,1,0,1,1,0],![1,1,1,0,0,1,1,1,0],![1,1,0,0,1,0,0,0,0],![0,0,0,1,0,0,0,1,0],![0,0,1,0,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,0,1,1,1,0,1,1] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 26777879205 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_26777879205

theorem no_odd_27897511785 :
    ∀ {f : Pell.Solution₁ (27897511785 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {7, 19, 41}
  let H : Finset ℕ := {7, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,0,0],![0,0,1,0,1,1,0,0,0],![0,1,0,1,1,0,1,0,0],![1,1,1,1,0,0,0,0,0],![1,1,1,0,0,1,1,1,0],![0,0,1,0,0,1,1,0,0],![0,0,1,1,0,1,1,1,0],![1,1,0,1,0,1,0,1,0],![1,0,1,1,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,1,1,1,1,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 27897511785 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_27897511785

theorem no_odd_28355103777 :
    ∀ {f : Pell.Solution₁ (28355103777 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {5, 29, 37}
  let H : Finset ℕ := {29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,0,0,0],![1,0,1,1,0,0,1,0,0],![0,0,0,0,1,0,1,0,0],![1,1,1,1,1,0,0,0,0],![1,1,1,1,0,1,1,0,0],![1,1,1,0,0,1,0,1,0],![1,0,1,0,1,0,0,1,0],![1,1,0,0,1,1,0,0,0],![0,1,1,1,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,1,1,1,1,0,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 28355103777 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_28355103777

theorem no_odd_28651498590 :
    ∀ {f : Pell.Solution₁ (28651498590 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,19,23,29,31]
  let Q : Finset ℕ := {7, 37, 41}
  let H : Finset ℕ := {37, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,0,1,0,1],![0,0,0,0,1,1,0,0,1,1],![0,1,0,1,1,0,0,1,1,0],![0,0,0,0,1,1,1,1,1,1],![0,1,1,1,1,0,0,0,1,1],![0,0,1,0,0,1,0,1,0,0],![0,1,0,0,0,1,1,1,1,0],![0,0,1,1,0,1,0,1,1,1],![0,0,0,1,0,1,1,1,0,0],![0,1,1,1,1,1,0,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,0,0,1,1,1,1,1,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 28651498590 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_28651498590

theorem no_odd_30043474230 :
    ∀ {f : Pell.Solution₁ (30043474230 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,23,29,31,37]
  let Q : Finset ℕ := {13, 19, 41}
  let H : Finset ℕ := {13, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,1,0,1,0,1,0],![0,0,0,0,0,1,0,1,1,0],![0,0,1,0,1,0,0,1,0,1],![0,0,0,1,0,1,0,0,0,1],![0,1,0,1,0,1,0,0,1,1],![0,0,1,1,1,0,0,1,1,0],![0,1,1,1,0,0,0,0,1,0],![0,1,0,1,1,0,1,1,1,0],![0,0,0,1,0,0,0,1,0,0],![0,1,0,1,0,0,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,1,0,1,0,1,0,1,1,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 30043474230 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_30043474230

theorem no_odd_30913459005 :
    ∀ {f : Pell.Solution₁ (30913459005 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 19, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,23,29,31,41]
  let Q : Finset ℕ := {7, 19, 37}
  let H : Finset ℕ := {19, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,0],![0,1,1,1,0,0,1,1,0],![1,1,1,0,0,1,0,0,0],![0,1,1,1,0,1,0,1,0],![1,0,0,1,0,0,1,1,0],![0,1,1,1,1,0,0,1,0],![0,0,1,0,1,1,0,1,0],![1,0,0,0,1,0,0,0,0],![0,0,0,0,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,1,0,0,1,1,0,0,1] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 30913459005 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_30913459005

theorem no_odd_33291417390 :
    ∀ {f : Pell.Solution₁ (33291417390 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 19, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,23,29,31,41]
  let Q : Finset ℕ := {13, 19, 37}
  let H : Finset ℕ := {13, 19, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,0,0,0,0],![0,1,1,0,1,1,0,0,1,0],![0,1,0,1,1,1,1,1,1,0],![0,1,1,1,1,0,0,0,0,0],![0,0,0,0,0,0,1,0,1,0],![0,1,0,0,1,0,1,0,0,0],![0,1,1,0,1,1,0,1,0,0],![0,1,0,0,1,0,0,1,1,0],![0,1,0,1,0,1,1,0,1,0],![0,0,1,1,1,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,1,1,1,0,1,1,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![1,0,0,0,1,0,1,0,1,1] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 33291417390 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_33291417390

theorem no_odd_35369712105 :
    ∀ {f : Pell.Solution₁ (35369712105 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 17, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,13,19,29,31,37,41]
  let Q : Finset ℕ := {11, 17, 23}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,1,0],![1,1,1,0,1,1,0,1,0],![0,1,1,1,0,0,0,0,0],![0,0,0,0,1,1,0,0,0],![0,0,0,1,0,0,0,1,0],![0,1,1,1,0,1,1,0,0],![0,1,0,0,0,1,0,0,0],![1,1,0,0,0,0,1,1,0],![0,0,0,1,1,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,0,0,1,1,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 35369712105 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_35369712105

theorem no_odd_38792587470 :
    ∀ {f : Pell.Solution₁ (38792587470 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,17,19,29,37,41]
  let Q : Finset ℕ := {11, 23, 31}
  let H : Finset ℕ := {11, 23, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,1,1,0,0,0],![0,0,0,1,1,1,1,0,0,0],![0,0,1,1,1,0,0,1,0,1],![0,0,1,1,1,0,0,0,0,0],![0,1,1,0,0,1,0,0,0,0],![0,0,0,1,0,1,1,0,0,1],![0,0,1,0,0,1,0,1,0,1],![0,1,1,1,0,0,0,1,0,1],![0,0,1,1,0,0,1,0,0,1],![0,1,0,1,1,0,0,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,1,0,0,1,0,1,0,0] : Fin 10 → F2) i else if q.1 = 23 then (![0,1,1,0,0,0,1,0,1,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 38792587470 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_38792587470

theorem no_odd_39441309765 :
    ∀ {f : Pell.Solution₁ (39441309765 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,13,17,23,31,37,41]
  let Q : Finset ℕ := {7, 19, 29}
  let H : Finset ℕ := {19, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,0,0,0],![1,0,0,1,0,0,0,1,0],![0,1,1,1,1,1,1,0,0],![1,1,0,1,0,1,1,0,0],![1,0,1,1,1,0,1,1,0],![1,0,0,1,1,0,0,1,0],![1,0,1,0,1,1,0,1,0],![1,1,0,0,1,0,0,1,0],![0,1,0,0,1,1,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 29 then (![1,0,1,0,0,1,1,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 39441309765 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_39441309765

theorem no_odd_39734917530 :
    ∀ {f : Pell.Solution₁ (39734917530 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,23,29,37,41]
  let Q : Finset ℕ := {13, 19, 31}
  let H : Finset ℕ := {13, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,0,0,0,0],![0,1,0,1,0,0,1,0,1,0],![0,1,0,0,1,1,1,0,0,1],![0,1,1,1,0,1,0,0,1,0],![0,0,0,1,0,1,1,0,1,1],![0,1,0,1,1,1,1,1,0,0],![0,1,1,0,0,1,0,0,0,0],![0,1,0,0,1,0,0,0,1,1],![0,1,1,1,0,0,0,1,0,0],![0,0,1,0,0,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![1,0,0,1,1,1,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 39734917530 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_39734917530

theorem no_odd_44209570405 :
    ∀ {f : Pell.Solution₁ (44209570405 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,23,29,41]
  let Q : Finset ℕ := {3, 31, 37}
  let H : Finset ℕ := {31, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,1,1,0,0],![1,1,1,1,1,0,1,0,0],![1,0,0,1,0,1,0,0,0],![1,1,1,1,0,0,1,1,0],![0,0,1,1,1,1,1,0,0],![0,1,1,1,0,1,0,0,0],![1,0,1,1,0,1,1,1,0],![0,0,1,0,1,0,0,0,0],![1,1,0,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,1,1,1,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 44209570405 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_44209570405

theorem no_odd_46252700445 :
    ∀ {f : Pell.Solution₁ (46252700445 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 13, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,17,19,29,31,37,41]
  let Q : Finset ℕ := {11, 13, 23}
  let H : Finset ℕ := {11, 13, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,1,0],![0,0,0,1,1,1,1,0,0],![1,0,0,0,0,0,1,1,0],![1,0,0,0,0,1,0,1,0],![1,1,1,0,0,0,1,0,0],![0,1,1,0,1,0,1,1,0],![1,0,1,0,1,0,1,0,0],![1,0,1,1,1,0,0,1,0],![1,0,0,0,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,1,0,0,0,1,0,0] : Fin 9 → F2) i else if q.1 = 13 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 46252700445 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_46252700445

theorem no_odd_50198030610 :
    ∀ {f : Pell.Solution₁ (50198030610 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,17,23,31,37,41]
  let Q : Finset ℕ := {11, 19, 29}
  let H : Finset ℕ := {11, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,0,0,1,0],![0,0,1,1,1,1,1,0,1,0],![0,0,1,0,1,0,0,0,1,1],![0,1,1,0,1,1,0,1,0,1],![0,1,1,1,1,0,0,0,0,0],![0,0,1,0,1,0,1,1,1,0],![0,1,1,1,1,1,0,1,1,0],![0,1,1,0,0,0,1,0,1,1],![0,0,0,1,0,0,0,1,1,0],![0,1,0,1,1,0,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,1,1,1,1,1,0,1,1,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 50198030610 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_50198030610

theorem no_odd_51655392789 :
    ∀ {f : Pell.Solution₁ (51655392789 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {5, 19, 31}
  let H : Finset ℕ := {5, 19, 31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,0,1,1,1,0,0],![1,1,0,1,1,0,1,0,0],![0,1,0,1,1,0,1,0,0],![1,1,1,1,0,0,0,0,0],![1,0,1,0,1,0,0,0,0],![1,1,0,1,0,0,0,0,0],![1,1,0,0,1,1,1,0,0],![1,1,1,1,1,1,0,0,0],![0,1,1,0,1,1,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,1,1,0,0,1,1,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,1,0,0,1,1,0,1,0] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 51655392789 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_51655392789

theorem no_odd_51893273670 :
    ∀ {f : Pell.Solution₁ (51893273670 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 13, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,17,19,23,29,31,37]
  let Q : Finset ℕ := {11, 13, 41}
  let H : Finset ℕ := {11, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,1,0,0,0],![0,1,1,0,0,1,1,1,0,0],![0,1,0,0,0,1,0,1,0,1],![0,1,0,1,1,1,1,1,0,0],![0,1,1,1,1,1,0,0,0,1],![0,1,1,0,1,0,1,0,0,1],![0,0,1,1,0,0,0,0,0,0],![0,0,0,1,0,0,1,1,0,0],![0,0,1,0,0,1,0,0,0,1],![0,0,0,0,1,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,0,1,1,0,1,0,1,0,1] : Fin 10 → F2) i else if q.1 = 13 then (![0,0,1,0,0,0,1,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 51893273670 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_51893273670

theorem no_odd_53051484486 :
    ∀ {f : Pell.Solution₁ (53051484486 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 31, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,23,29,41]
  let Q : Finset ℕ := {5, 31, 37}
  let H : Finset ℕ := {5, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,0,0,0,1],![0,1,1,0,1,1,0,1,1,1],![0,1,0,1,1,0,0,1,1,0],![0,0,0,0,0,0,0,1,1,1],![0,1,0,1,1,1,0,1,0,0],![0,1,1,0,0,0,0,1,1,1],![0,1,0,0,0,1,1,1,1,0],![0,1,1,1,1,1,1,1,0,0],![0,1,1,1,1,0,0,0,0,0],![0,0,1,1,0,1,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,1,0,1,1,0,1,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 53051484486 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_53051484486

theorem no_odd_55990111065 :
    ∀ {f : Pell.Solution₁ (55990111065 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 13, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,7,17,23,29,31,37,41]
  let Q : Finset ℕ := {11, 13, 19}
  let H : Finset ℕ := {19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,0,0,0],![1,1,1,1,0,0,0,1,0],![0,1,1,1,1,0,1,0,0],![0,0,0,0,0,1,0,0,0],![1,0,0,1,1,0,1,1,0],![1,1,0,0,1,0,0,1,0],![1,0,1,1,1,0,1,0,0],![0,0,0,1,1,1,0,0,0],![0,0,1,0,0,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,1,0,1,0,1,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 55990111065 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_55990111065

theorem no_odd_56710207554 :
    ∀ {f : Pell.Solution₁ (56710207554 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {5, 29, 37}
  let H : Finset ℕ := {5, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,1,0,1,1],![0,0,0,0,0,1,1,1,1,1],![0,1,1,1,0,1,0,1,1,1],![0,0,0,0,1,0,1,1,1,0],![0,1,0,1,0,0,0,0,1,1],![0,0,0,0,1,0,1,0,0,1],![0,0,1,0,0,0,1,1,0,1],![0,1,0,1,0,1,1,0,0,1],![0,1,0,0,0,0,1,0,1,0],![0,1,1,0,1,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,1,0,0,0,0,1,1,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 56710207554 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_56710207554

theorem no_odd_59586812285 :
    ∀ {f : Pell.Solution₁ (59586812285 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 23, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,19,29,31,41]
  let Q : Finset ℕ := {3, 23, 37}
  let H : Finset ℕ := {3, 23, 37}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,0,1,0],![1,1,1,0,0,0,0,1,0],![0,0,1,0,1,1,0,0,0],![1,1,1,0,1,1,0,0,0],![1,0,0,1,0,0,0,0,0],![0,0,1,1,0,0,0,0,0],![0,0,1,0,1,0,0,0,0],![0,1,1,1,1,0,0,1,0],![1,0,0,0,1,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,0,1,0,0,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,1,1,1,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 59586812285 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_59586812285

theorem no_odd_64528157694 :
    ∀ {f : Pell.Solution₁ (64528157694 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 23, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,29,31,37]
  let Q : Finset ℕ := {5, 23, 41}
  let H : Finset ℕ := {5, 23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,1,0,1,0],![0,0,1,1,0,0,0,0,1,0],![0,0,1,0,1,1,1,1,1,0],![0,0,1,0,1,0,0,0,0,0],![0,1,1,0,0,0,1,1,0,1],![0,1,0,0,1,0,0,0,0,1],![0,0,1,0,1,1,0,0,0,1],![0,1,0,1,1,1,1,0,0,1],![0,0,0,1,0,1,1,1,1,1],![0,1,1,1,1,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,1,0,1,0,1,0,0] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 64528157694 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_64528157694

theorem no_odd_65094194165 :
    ∀ {f : Pell.Solution₁ (65094194165 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 19, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,23,29,31,37]
  let Q : Finset ℕ := {3, 19, 41}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,0,1,0],![1,1,1,0,0,0,0,1,0],![1,1,1,1,0,0,0,0,0],![0,1,0,1,1,1,0,1,0],![0,0,0,1,1,0,1,1,0],![0,0,1,0,1,0,0,1,0],![0,1,1,1,0,1,1,1,0],![0,1,0,1,0,0,1,0,0],![1,0,1,1,1,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,1,0,0,1,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 65094194165 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_65094194165

theorem no_odd_65163903090 :
    ∀ {f : Pell.Solution₁ (65163903090 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,17,19,31,37,41]
  let Q : Finset ℕ := {7, 23, 29}
  let H : Finset ℕ := {7, 23, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,1,1,0,0,0],![0,1,1,1,1,1,0,1,0,0],![0,1,0,0,1,1,0,0,0,1],![0,0,1,1,1,0,1,1,0,1],![0,1,0,1,1,1,1,1,0,0],![0,1,0,0,1,0,1,0,1,0],![0,1,1,1,1,0,0,0,0,0],![0,1,1,1,0,1,1,1,0,1],![0,1,0,1,0,0,1,0,1,1],![0,0,1,0,1,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,1,1,1,1,0,1] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 65163903090 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_65163903090

theorem no_odd_66853496710 :
    ∀ {f : Pell.Solution₁ (66853496710 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,23,29,31]
  let Q : Finset ℕ := {3, 37, 41}
  let H : Finset ℕ := {37, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,1,0,1,1],![0,1,0,0,1,1,1,1,0,1],![0,0,0,0,1,0,0,0,0,1],![0,0,1,1,0,0,0,1,1,0],![0,1,1,0,1,0,0,0,1,0],![0,1,0,1,1,0,1,1,1,0],![0,0,1,0,1,1,0,0,0,0],![0,0,0,1,0,1,1,0,1,1],![0,0,0,1,0,1,0,0,0,0],![0,1,1,1,0,0,0,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![1,1,1,0,1,1,1,1,1,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 66853496710 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_66853496710

theorem no_odd_68125898685 :
    ∀ {f : Pell.Solution₁ (68125898685 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {7, 11, 29}
  let H : Finset ℕ := {7, 29}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,1,1,1,0],![0,1,0,0,0,0,1,0,0],![0,0,1,0,1,1,1,0,0],![1,0,1,1,1,0,1,1,0],![1,0,0,1,1,1,0,1,0],![0,1,1,1,0,1,0,0,0],![0,0,1,1,1,1,1,1,0],![0,0,0,1,0,1,0,0,0],![1,1,1,1,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 29 then (![1,0,0,0,1,0,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 68125898685 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_68125898685

theorem no_odd_72682814985 :
    ∀ {f : Pell.Solution₁ (72682814985 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,5,11,17,19,29,31,37,41]
  let Q : Finset ℕ := {7, 13, 23}
  let H : Finset ℕ := {13, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,0,1,1,0],![1,0,0,0,0,0,0,1,0],![0,0,0,0,1,0,1,0,0],![1,0,0,1,0,0,1,1,0],![0,0,1,0,0,0,0,1,0],![1,1,0,0,1,0,0,1,0],![1,1,0,0,0,0,1,0,0],![0,0,1,1,1,0,0,1,0],![0,1,0,1,0,0,0,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,1,0,1,0,1,1,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,1,1,0,1,1,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 72682814985 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_72682814985

theorem no_odd_85295840630 :
    ∀ {f : Pell.Solution₁ (85295840630 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 29, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,23,31,37]
  let Q : Finset ℕ := {3, 29, 41}
  let H : Finset ℕ := {3, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,1,1,0,0,0],![0,1,0,1,1,1,0,0,1,0],![0,1,0,0,0,0,1,0,1,1],![0,0,0,1,0,1,0,0,0,1],![0,1,1,1,1,0,0,1,1,0],![0,1,0,1,1,0,1,1,0,0],![0,1,1,0,0,1,1,0,0,1],![0,0,0,0,0,1,0,1,1,1],![0,0,1,1,1,0,0,0,0,1],![0,0,1,1,0,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,1,0,1,0,1,1,1,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 85295840630 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_85295840630

theorem no_odd_85343692434 :
    ∀ {f : Pell.Solution₁ (85343692434 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 23, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,29,37,41]
  let Q : Finset ℕ := {5, 23, 31}
  let H : Finset ℕ := {5, 23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,1,1,0,0,0],![0,1,1,0,1,1,1,0,0,1],![0,1,0,1,1,0,1,0,1,0],![0,0,1,0,1,0,0,0,0,0],![0,1,0,0,0,1,0,0,0,0],![0,1,1,0,1,1,1,1,0,0],![0,1,1,0,0,1,1,0,1,0],![0,1,0,1,0,0,1,0,1,1],![0,1,0,0,1,0,0,1,1,1],![0,0,0,0,0,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,1,1,0,1,0,0,1] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 85343692434 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_85343692434

theorem no_odd_86557685214 :
    ∀ {f : Pell.Solution₁ (86557685214 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 19, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,23,29,31,41]
  let Q : Finset ℕ := {5, 19, 37}
  let H : Finset ℕ := {5, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,1,1,1,0,1],![0,1,1,1,1,1,0,1,0,1],![0,1,1,0,0,0,1,0,0,0],![0,0,1,0,1,0,1,0,1,0],![0,1,0,1,1,1,0,0,1,1],![0,1,0,0,1,0,1,0,1,0],![0,0,0,1,0,0,1,1,1,0],![0,0,1,0,0,0,1,1,1,1],![0,1,1,1,0,0,0,1,0,1],![0,0,1,1,1,0,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,1,1,1,0,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 86557685214 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_86557685214

theorem no_odd_87302801586 :
    ∀ {f : Pell.Solution₁ (87302801586 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,19,23,29,31,37]
  let Q : Finset ℕ := {5, 17, 41}
  let H : Finset ℕ := {5, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,1,1,1,0],![0,1,0,1,0,0,0,0,1,1],![0,1,0,1,1,0,0,1,1,1],![0,0,1,1,1,0,0,1,1,0],![0,0,0,1,1,1,1,0,0,0],![0,0,1,1,0,1,1,0,1,1],![0,1,0,0,1,0,0,0,0,1],![0,0,1,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,1,1,1],![0,0,0,1,1,1,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,1,1,1,1,1,1,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 87302801586 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_87302801586

theorem no_odd_89222951181 :
    ∀ {f : Pell.Solution₁ (89222951181 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![3,7,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {5, 11, 31}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,0,0,1,0],![0,1,0,1,0,0,0,1,0],![0,0,1,0,1,0,0,1,0],![1,1,0,1,0,1,1,1,0],![1,1,1,1,0,1,0,0,0],![0,1,1,0,0,0,0,0,0],![0,1,1,1,1,1,0,1,0],![0,0,0,1,0,1,1,0,0],![1,0,0,1,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,1,0,1,1,1,0,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 89222951181 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_89222951181

theorem no_odd_90362418630 :
    ∀ {f : Pell.Solution₁ (90362418630 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,17,19,23,29,31,41]
  let Q : Finset ℕ := {7, 13, 37}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,1,1,0],![0,1,0,0,1,0,0,1,0,1],![0,1,1,0,0,0,1,1,1,1],![0,0,0,0,0,1,1,0,1,0],![0,1,0,1,0,0,1,0,0,0],![0,1,0,1,0,0,0,1,1,0],![0,1,1,0,0,1,0,0,1,1],![0,1,1,1,1,0,0,1,1,0],![0,1,0,1,1,1,1,0,1,1],![0,0,1,1,0,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,0,1,1,0,1,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 90362418630 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_90362418630

theorem no_odd_91229464326 :
    ∀ {f : Pell.Solution₁ (91229464326 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,19,31,37,41]
  let Q : Finset ℕ := {5, 23, 29}
  let H : Finset ℕ := {5, 23, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,1,1,1,0],![0,0,0,1,0,1,0,0,1,0],![0,1,0,0,0,0,1,1,1,0],![0,1,0,1,1,1,0,1,0,0],![0,0,1,1,0,1,1,0,1,0],![0,0,0,0,1,1,0,1,0,1],![0,0,1,1,0,0,0,1,1,0],![0,1,1,0,0,1,1,0,0,0],![0,1,1,1,0,0,1,1,0,1],![0,0,0,1,1,0,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,1,1,1,1,0,0,1,1] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 91229464326 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_91229464326

theorem no_odd_94517012590 :
    ∀ {f : Pell.Solution₁ (94517012590 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 29, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,23,31,41]
  let Q : Finset ℕ := {3, 29, 37}
  let H : Finset ℕ := {29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,0,1,1,0,1,1,1,1,0],![0,1,1,1,0,0,0,0,1,0],![0,1,0,0,1,1,0,1,0,0],![0,0,1,1,1,0,1,0,0,1],![0,1,1,1,0,1,0,1,0,1],![0,1,1,1,1,1,1,0,0,1],![0,1,0,1,1,0,0,0,0,1],![0,1,0,1,1,0,1,0,1,1],![0,0,0,0,1,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,0,0,0,1,0,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 94517012590 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_94517012590

theorem no_odd_96220829705 :
    ∀ {f : Pell.Solution₁ (96220829705 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 17, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,19,23,29,37,41]
  let Q : Finset ℕ := {3, 17, 31}
  let H : Finset ℕ := {3, 31}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,1,0,0],![1,0,1,0,0,1,0,0,0],![1,1,0,1,1,1,1,1,0],![0,0,0,0,0,0,1,1,0],![0,1,0,0,0,1,0,1,0],![1,0,1,0,1,0,1,1,0],![1,1,0,1,0,1,1,0,0],![1,0,0,0,1,1,0,0,0],![0,0,0,1,0,1,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,1,0,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 96220829705 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_96220829705

theorem no_odd_106791949290 :
    ∀ {f : Pell.Solution₁ (106791949290 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {7, 11, 37}
  let H : Finset ℕ := {7, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,1,0,0,0],![0,1,0,0,1,0,1,0,1,0],![0,1,1,0,0,1,0,0,1,0],![0,0,0,1,1,0,1,1,1,0],![0,0,1,0,0,1,0,0,1,0],![0,1,0,0,0,0,1,0,0,0],![0,1,0,0,1,1,1,1,0,0],![0,0,1,1,1,0,1,0,0,0],![0,0,0,1,0,0,1,0,1,0],![0,1,0,0,0,0,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,1,1,1,0,0,1,1] : Fin 10 → F2) i else if q.1 = 37 then (![1,1,1,0,0,1,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 106791949290 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_106791949290

theorem no_odd_107546929490 :
    ∀ {f : Pell.Solution₁ (107546929490 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 23, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,29,31,37]
  let Q : Finset ℕ := {3, 23, 41}
  let H : Finset ℕ := {3, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,0],![0,1,1,0,0,1,1,0,0,1],![0,1,1,1,1,1,1,0,0,0],![0,1,0,1,1,1,0,0,1,0],![0,1,0,1,0,0,1,0,1,1],![0,0,1,1,1,1,1,0,1,0],![0,1,0,1,1,0,1,0,1,0],![0,0,0,1,0,1,0,0,0,1],![0,1,1,1,0,0,0,0,1,0],![0,0,1,0,0,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,0,1,0,1,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![1,0,1,0,0,1,1,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 107546929490 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_107546929490

theorem no_odd_107851919010 :
    ∀ {f : Pell.Solution₁ (107851919010 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,17,19,23,29,37,41]
  let Q : Finset ℕ := {7, 13, 31}
  let H : Finset ℕ := {7, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,0,1,0,1,0],![0,1,1,1,0,1,0,0,0,1],![0,1,1,1,1,1,0,0,1,1],![0,0,0,1,1,1,1,0,1,0],![0,1,0,1,0,1,1,0,1,0],![0,1,1,1,0,0,0,0,0,0],![0,1,0,0,0,0,1,0,0,1],![0,1,1,0,0,0,1,0,0,0],![0,1,0,0,0,1,1,0,1,1],![0,0,1,0,1,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,1,1,1,1,0,1] : Fin 10 → F2) i else if q.1 = 13 then (![1,0,1,1,0,1,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 107851919010 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_107851919010

theorem no_odd_112810627930 :
    ∀ {f : Pell.Solution₁ (112810627930 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 29, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,23,37,41]
  let Q : Finset ℕ := {3, 29, 31}
  let H : Finset ℕ := {29, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,1,0,0,0],![0,1,1,1,0,0,0,0,0,0],![0,1,0,1,0,0,0,1,1,0],![0,0,1,0,1,0,1,1,1,0],![0,1,0,1,0,1,0,1,0,0],![0,1,1,1,1,1,0,0,1,0],![0,1,1,1,0,1,0,1,1,0],![0,0,0,1,0,1,1,0,1,0],![0,0,0,1,0,1,0,0,1,0],![0,0,0,0,1,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 29 then (![0,0,1,1,0,0,1,1,0,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,1,1,0,1,1,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 112810627930 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_112810627930

theorem no_odd_114165202074 :
    ∀ {f : Pell.Solution₁ (114165202074 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,17,19,23,29,31,37]
  let Q : Finset ℕ := {5, 13, 41}
  let H : Finset ℕ := {5, 13, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,1,1,1,0,1],![0,0,1,0,0,1,1,0,0,1],![0,0,1,1,0,0,1,1,0,0],![0,0,0,1,1,1,1,0,0,1],![0,1,1,0,1,0,1,1,0,1],![0,1,1,1,0,0,0,0,0,0],![0,0,0,0,1,1,0,1,0,1],![0,1,1,1,1,1,1,1,0,0],![0,0,1,0,1,1,1,0,0,0],![0,0,1,1,0,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,0,1,1,1,0,1,0] : Fin 10 → F2) i else if q.1 = 13 then (![1,1,0,1,0,1,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 114165202074 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_114165202074

theorem no_odd_123428098794 :
    ∀ {f : Pell.Solution₁ (123428098794 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,19,23,31,37,41]
  let Q : Finset ℕ := {5, 17, 29}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,0,1,1,1],![0,1,0,1,0,1,0,0,1,1],![0,1,0,0,0,1,0,1,1,0],![0,0,0,1,1,1,0,1,0,1],![0,1,1,1,1,0,1,1,0,0],![0,1,1,0,1,0,0,1,0,1],![0,1,0,0,1,1,1,0,0,1],![0,1,1,1,1,0,0,0,1,0],![0,1,1,1,1,1,0,1,1,1],![0,0,0,1,1,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,1,1,1,0,1,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 123428098794 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_123428098794

theorem no_odd_126507386082 :
    ∀ {f : Pell.Solution₁ (126507386082 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,17,19,23,29,31,41]
  let Q : Finset ℕ := {5, 13, 37}
  let H : Finset ℕ := {13, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,0,1,1,1],![0,1,0,1,0,0,0,0,1,1],![0,1,1,1,1,0,1,1,1,1],![0,0,0,0,0,1,1,0,1,0],![0,0,0,0,0,1,0,0,0,1],![0,0,0,0,0,1,1,1,1,1],![0,1,1,1,1,1,0,0,1,1],![0,0,1,0,1,1,1,0,0,1],![0,0,1,1,1,0,1,0,0,0],![0,1,0,0,1,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,1,1,1,0,1,1,1,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 126507386082 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_126507386082

theorem no_odd_134564468610 :
    ∀ {f : Pell.Solution₁ (134564468610 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {7, 17, 19}
  let H : Finset ℕ := {7, 17, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,0,0,1,0],![0,0,1,1,0,0,0,1,0,0],![0,0,1,1,1,0,1,1,0,0],![0,1,1,1,1,0,1,1,1,0],![0,0,1,1,0,0,1,0,1,0],![0,1,1,0,1,0,0,0,1,0],![0,1,1,1,1,0,0,0,0,1],![0,0,1,0,1,1,0,1,0,1],![0,1,0,0,0,1,0,0,1,0],![0,0,0,1,0,1,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![1,1,1,0,0,0,1,1,1,0] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 134564468610 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_134564468610

theorem no_odd_139244971866 :
    ∀ {f : Pell.Solution₁ (139244971866 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 19, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,17,29,31,37,41]
  let Q : Finset ℕ := {5, 19, 23}
  let H : Finset ℕ := {5, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,0,0,1,0],![0,1,0,1,1,1,0,1,1,1],![0,0,0,1,1,1,1,0,1,0],![0,1,0,0,0,1,0,0,1,1],![0,1,0,0,1,1,1,0,1,0],![0,0,0,0,1,0,0,0,0,1],![0,1,0,0,0,0,0,1,0,0],![0,1,1,0,1,1,1,0,0,0],![0,1,1,1,0,0,0,1,1,1],![0,1,0,1,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,1,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 139244971866 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_139244971866

theorem no_odd_149508729006 :
    ∀ {f : Pell.Solution₁ (149508729006 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {5, 11, 37}
  let H : Finset ℕ := {5, 11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,1,0,1],![0,0,1,0,0,0,1,1,1,1],![0,0,1,0,1,1,0,1,1,1],![0,0,1,1,1,0,1,1,1,0],![0,0,1,0,0,1,0,0,1,0],![0,0,0,0,1,0,1,1,0,1],![0,0,1,0,0,1,1,0,0,1],![0,0,0,1,1,0,1,0,0,0],![0,1,0,1,0,1,0,1,1,1],![0,1,1,0,1,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,0,1,1,1,1,0,1] : Fin 10 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 149508729006 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_149508729006

theorem no_odd_150992686614 :
    ∀ {f : Pell.Solution₁ (150992686614 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,17,19,23,29,37,41]
  let Q : Finset ℕ := {5, 13, 31}
  let H : Finset ℕ := {5, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,1,1,1,0,0],![0,0,0,1,0,1,1,0,0,0],![0,0,0,1,1,0,0,1,1,0],![0,1,1,0,0,0,1,1,1,1],![0,0,0,0,0,1,0,0,0,1],![0,1,1,0,0,0,1,0,1,0],![0,0,1,1,1,1,0,1,0,0],![0,0,0,0,1,0,1,0,1,1],![0,0,0,1,1,1,1,0,1,0],![0,1,0,0,1,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 13 then (![0,0,1,1,1,0,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 150992686614 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_150992686614

theorem no_odd_152049107210 :
    ∀ {f : Pell.Solution₁ (152049107210 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 23, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,19,31,37,41]
  let Q : Finset ℕ := {3, 23, 29}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,0,0,0,0,0,1,1,0,0],![0,1,1,1,0,0,0,1,0,0],![0,0,0,1,1,0,1,0,0,0],![0,1,1,1,1,1,1,0,0,1],![0,1,0,0,1,0,0,0,1,0],![0,0,0,1,1,1,0,0,0,1],![0,0,1,1,1,0,0,1,0,1],![0,0,0,1,0,1,0,0,1,0],![0,1,0,0,0,0,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,0,1,0,1,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 152049107210 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_152049107210

theorem no_odd_156991880045 :
    ∀ {f : Pell.Solution₁ (156991880045 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {3, 17, 19}
  let H : Finset ℕ := {3, 17, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,1,1,1,1,0],![1,1,1,1,1,0,1,1,0],![0,0,0,1,1,0,1,0,0],![0,1,1,1,1,1,0,1,0],![0,0,1,1,0,0,0,1,0],![0,1,1,0,0,0,1,1,0],![1,1,1,1,0,1,1,0,0],![0,0,1,1,0,1,1,1,0],![1,1,0,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![1,1,1,0,0,0,0,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 156991880045 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_156991880045

theorem no_odd_158960430265 :
    ∀ {f : Pell.Solution₁ (158960430265 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {3, 11, 29}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,0,0],![1,1,0,0,0,0,1,0,0],![1,0,1,1,0,1,0,0,0],![1,1,0,0,0,1,0,1,0],![0,1,0,0,1,1,0,0,0],![0,1,1,1,1,1,0,0,0],![0,0,0,1,1,1,1,0,0],![0,0,0,1,0,0,0,1,0],![1,1,1,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,0,1,0,0,0,1,1] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 158960430265 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_158960430265

theorem no_odd_161405975346 :
    ∀ {f : Pell.Solution₁ (161405975346 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,17,19,23,31,37,41]
  let Q : Finset ℕ := {5, 13, 29}
  let H : Finset ℕ := {5, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,1,1,0,1],![0,1,0,0,1,0,0,0,0,1],![0,1,1,1,1,1,1,0,0,0],![0,0,0,1,1,0,1,1,0,1],![0,1,0,0,1,0,1,1,1,0],![0,1,0,1,0,1,0,0,1,1],![0,1,1,0,0,0,0,1,1,0],![0,1,0,0,0,1,0,1,0,0],![0,1,1,1,1,0,0,0,0,0],![0,0,1,1,0,0,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,1,1,1,0,0,0,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 161405975346 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_161405975346

theorem no_odd_172184642630 :
    ∀ {f : Pell.Solution₁ (172184642630 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 19, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {3, 19, 31}
  let H : Finset ℕ := {3, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,0,0,0,1,0,0,1,1,1],![0,0,1,1,0,1,1,0,1,1],![0,1,1,1,0,1,0,0,1,0],![0,0,0,0,0,1,0,1,0,1],![0,1,1,0,1,0,1,1,0,0],![0,0,1,0,1,0,1,0,0,1],![0,1,0,1,1,1,0,1,0,0],![0,0,1,0,0,0,1,0,1,0],![0,1,1,1,0,0,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,0,1,1,1,1,0,1,1] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 172184642630 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_172184642630

theorem no_odd_175968920490 :
    ∀ {f : Pell.Solution₁ (175968920490 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 13, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,11,17,23,29,31,37,41]
  let Q : Finset ℕ := {7, 13, 19}
  let H : Finset ℕ := {7, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,0,1,0,0],![0,0,1,1,0,0,0,1,0,0],![0,0,1,1,1,1,1,0,1,0],![0,1,1,1,0,0,0,0,0,0],![0,0,1,1,1,1,1,1,0,0],![0,1,1,0,1,1,1,0,1,0],![0,0,1,1,0,0,1,0,1,0],![0,0,1,1,1,0,0,0,0,0],![0,0,0,1,1,0,1,1,0,0],![0,0,0,0,1,0,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,1,1,1,0,1,0,0,1,1] : Fin 10 → F2) i else if q.1 = 13 then (![1,0,0,1,1,0,0,0,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 175968920490 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_175968920490

theorem no_odd_184059445570 :
    ∀ {f : Pell.Solution₁ (184059445570 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 19, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,13,17,23,31,37,41]
  let Q : Finset ℕ := {3, 19, 29}
  let H : Finset ℕ := {19, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,1,1,1],![0,1,1,1,0,1,0,1,1,1],![0,1,1,0,0,0,1,1,0,1],![0,1,1,1,1,1,0,1,1,0],![0,1,0,1,1,0,0,0,1,1],![0,1,0,0,0,1,1,0,0,1],![0,1,0,0,1,1,0,1,0,1],![0,1,1,1,1,0,0,1,0,1],![0,0,1,0,1,1,1,1,0,1],![0,0,1,1,0,0,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![1,1,1,0,0,1,0,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 184059445570 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_184059445570

theorem no_odd_188390256054 :
    ∀ {f : Pell.Solution₁ (188390256054 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {5, 17, 19}
  let H : Finset ℕ := {5, 17, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,1,1,0,0,0],![0,1,1,0,0,1,0,0,1,0],![0,1,1,0,1,1,1,0,1,0],![0,0,1,1,1,0,1,1,0,0],![0,1,1,1,1,0,0,0,0,0],![0,1,1,1,1,1,0,1,1,0],![0,1,0,0,1,1,1,1,0,0],![0,1,0,0,0,1,0,1,1,0],![0,1,0,1,0,0,0,1,1,0],![0,0,0,1,0,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,0,1,1,0,1,0,1,1] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,1,1,0,1] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 188390256054 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_188390256054

theorem no_odd_200560490130 :
    ∀ {f : Pell.Solution₁ (200560490130 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({37, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,17,19,23,29,31]
  let Q : Finset ℕ := {37, 41}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,1,1,1,0,1],![0,0,1,1,0,1,0,1,1,0,0],![0,1,1,1,0,1,1,1,0,1,0],![0,1,1,1,1,0,1,0,1,1,1],![0,1,1,0,0,0,0,1,1,1,0],![0,0,0,0,1,1,1,1,1,0,0],![0,0,1,1,1,1,0,0,0,1,1],![0,1,0,1,0,0,0,0,1,0,0],![0,0,1,0,1,1,1,1,0,0,1],![0,0,0,0,0,0,1,1,1,1,1],![0,1,0,0,1,0,1,1,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,1,0,0,1,0,1,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 200560490130 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_200560490130

theorem no_odd_207963269670 :
    ∀ {f : Pell.Solution₁ (207963269670 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {7, 11, 19}
  let H : Finset ℕ := {11, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,0,0,0,0],![0,0,0,0,0,0,1,0,0,1],![0,0,1,1,0,1,1,0,1,1],![0,0,0,0,1,0,0,0,1,1],![0,0,1,0,1,1,1,0,0,1],![0,1,1,1,1,1,0,0,0,1],![0,0,1,0,0,1,0,0,1,0],![0,0,1,1,0,0,0,0,1,0],![0,0,0,1,1,1,0,0,1,0],![0,1,1,0,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,1,1,0,1,1,0,1,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,1,1,0,0,0,1,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 207963269670 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_207963269670

theorem no_odd_210845643470 :
    ∀ {f : Pell.Solution₁ (210845643470 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,17,19,23,29,31,41]
  let Q : Finset ℕ := {3, 13, 37}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,1,1,1,0,0,0,0,1,0],![0,0,0,0,0,0,1,1,1,0],![0,1,0,0,0,0,0,1,1,1],![0,1,0,0,1,1,0,1,1,0],![0,1,1,1,1,1,0,1,0,1],![0,0,0,1,1,1,1,0,0,1],![0,0,0,0,1,0,0,1,0,1],![0,0,0,1,1,0,1,1,1,1],![0,1,1,1,1,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,1,0,1,0,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 210845643470 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_210845643470

theorem no_odd_212021089566 :
    ∀ {f : Pell.Solution₁ (212021089566 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {5, 7, 41}
  let H : Finset ℕ := {5, 7, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,0,0,0,0],![0,1,1,1,1,0,0,0,1,0],![0,0,1,1,0,1,0,0,1,0],![0,0,0,0,0,1,1,1,1,0],![0,0,1,1,0,1,1,0,0,0],![0,0,1,0,0,1,0,1,1,0],![0,1,1,1,0,1,1,0,1,0],![0,1,0,1,1,0,0,0,0,0],![0,0,1,1,1,0,0,1,0,0],![0,1,0,1,0,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,0,1,1,0,0,1,1] : Fin 10 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,1,1,0,0,0,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 212021089566 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_212021089566

theorem no_odd_232429536690 :
    ∀ {f : Pell.Solution₁ (232429536690 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,5,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {7, 11, 17}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,1,0,0,0],![0,0,0,0,1,0,1,0,0,1],![0,0,0,1,1,0,0,0,0,1],![0,0,1,1,1,1,1,0,1,1],![0,1,1,1,1,0,1,1,1,0],![0,0,0,1,1,1,0,1,0,0],![0,1,0,0,1,1,1,1,0,1],![0,0,0,1,1,1,1,0,0,0],![0,1,1,0,0,1,1,1,1,1],![0,1,1,1,1,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,0,1,0,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 232429536690 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_232429536690

theorem no_odd_240514042314 :
    ∀ {f : Pell.Solution₁ (240514042314 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {5, 11, 23}
  let H : Finset ℕ := {5, 11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,1,0,1,0,0],![0,0,1,0,0,1,1,0,1,0],![0,1,1,1,0,1,0,0,1,1],![0,0,0,1,1,1,0,1,1,1],![0,0,0,1,0,1,0,0,0,1],![0,0,0,0,1,1,1,1,1,0],![0,1,0,1,0,1,0,0,0,0],![0,0,1,1,0,1,1,1,1,0],![0,1,1,1,1,0,1,0,0,0],![0,1,0,0,0,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 11 then (![1,1,0,1,0,1,1,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 240514042314 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_240514042314

theorem no_odd_241852355745 :
    ∀ {f : Pell.Solution₁ (241852355745 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,13,19,23,29,31,41]
  let Q : Finset ℕ := {17, 37}
  let H : Finset ℕ := {17, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,1,1,0,1,0,0,1,0],![1,1,1,1,0,0,1,1,1,0],![1,1,1,0,1,0,0,1,1,0],![0,0,0,0,1,1,1,0,1,0],![1,0,0,1,0,0,1,0,0,0],![1,0,0,1,1,0,0,1,1,0],![1,0,0,0,1,1,1,1,0,0],![1,0,1,0,0,1,1,1,1,0],![1,1,0,1,0,0,0,0,1,0],![0,1,0,1,0,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,1,0,0,0,1,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 241852355745 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_241852355745

theorem no_odd_249181215010 :
    ∀ {f : Pell.Solution₁ (249181215010 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {3, 11, 37}
  let H : Finset ℕ := {11, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,0,1,1,0,0],![0,0,1,1,0,1,0,1,1,0],![0,1,1,0,1,0,1,1,1,1],![0,1,1,1,0,1,1,1,0,0],![0,1,0,0,1,1,0,0,0,0],![0,0,1,1,1,1,1,0,0,0],![0,0,1,0,1,1,1,0,0,1],![0,0,0,0,0,0,1,1,0,1],![0,0,0,1,0,1,1,0,1,0],![0,1,1,0,1,1,0,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,1,0,0,0,0,1,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 249181215010 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_249181215010

theorem no_odd_269009958910 :
    ∀ {f : Pell.Solution₁ (269009958910 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,17,19,23,31,37,41]
  let Q : Finset ℕ := {3, 13, 29}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,0,1,0,1],![0,1,0,1,0,0,0,0,1,1],![0,0,1,0,0,1,0,1,1,1],![0,1,1,1,0,0,0,1,0,0],![0,1,1,1,1,0,1,0,1,1],![0,0,1,0,1,1,1,0,0,1],![0,1,0,0,0,0,0,1,1,1],![0,1,0,1,1,0,0,0,0,1],![0,0,0,1,0,0,1,1,0,1],![0,1,1,1,1,1,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,1,0,0,1,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 269009958910 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_269009958910

theorem no_odd_280414989426 :
    ∀ {f : Pell.Solution₁ (280414989426 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {5, 7, 31}
  let H : Finset ℕ := {5, 7, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,1,1,0],![0,1,1,0,0,0,1,0,1,1],![0,0,1,1,1,0,0,1,0,1],![0,1,0,0,0,1,1,0,0,0],![0,1,1,1,1,0,1,0,0,1],![0,0,1,0,1,0,0,0,0,0],![0,1,1,0,1,1,0,0,1,1],![0,1,0,0,1,1,1,1,1,0],![0,0,0,0,0,1,0,1,1,1],![0,1,1,1,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,0,1,1,0,0,1,1] : Fin 10 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 280414989426 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_280414989426

theorem no_odd_297409837270 :
    ∀ {f : Pell.Solution₁ (297409837270 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {3, 11, 31}
  let H : Finset ℕ := {11, 31}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,0,0,0,0,1],![0,0,0,0,0,1,1,0,0,0],![0,0,1,0,1,1,1,0,1,1],![0,1,0,1,0,1,0,0,1,0],![0,0,1,1,0,0,0,1,0,1],![0,1,1,0,0,0,0,0,1,1],![0,1,1,1,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,1,0],![0,1,1,1,1,0,1,1,0,1],![0,0,1,0,0,0,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,0,0,0,0,0,1,1,1] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 297409837270 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_297409837270

theorem no_odd_299753954214 :
    ∀ {f : Pell.Solution₁ (299753954214 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,11,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {5, 7, 29}
  let H : Finset ℕ := {5, 29}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,1,0,0,0,0],![0,1,0,0,1,1,1,0,1,0],![0,0,0,0,0,0,1,0,1,1],![0,1,0,1,1,0,0,0,0,1],![0,1,0,1,1,1,1,0,1,0],![0,1,0,0,0,1,0,1,0,0],![0,1,1,1,1,1,1,1,1,0],![0,1,0,1,0,0,0,0,1,1],![0,1,1,0,0,1,0,0,1,1],![0,0,0,0,1,1,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,1,1,0,0,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 299753954214 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_299753954214

theorem no_odd_316268465205 :
    ∀ {f : Pell.Solution₁ (316268465205 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,11,17,19,23,29,31,41]
  let Q : Finset ℕ := {13, 37}
  let H : Finset ℕ := {13, 37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,1,1,1,0,0,0,0],![1,1,0,1,1,0,0,0,1,0],![1,1,0,1,0,0,1,0,0,0],![0,0,1,0,1,0,1,1,1,0],![1,0,0,1,0,1,1,1,1,0],![1,0,1,1,0,1,0,0,1,0],![1,0,0,1,1,0,0,1,1,0],![1,0,1,1,1,0,0,1,0,0],![1,1,0,0,1,1,0,1,1,0],![0,1,0,1,1,0,0,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,1,0,0,0,1,0,1] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 316268465205 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_316268465205

theorem no_odd_339186469930 :
    ∀ {f : Pell.Solution₁ (339186469930 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 13, 23}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,1],![0,1,1,1,0,0,0,1,0,0],![0,0,1,1,0,1,1,0,1,0],![0,1,1,0,0,0,0,0,0,0],![0,0,1,1,1,0,1,1,1,1],![0,1,0,1,1,1,0,1,1,1],![0,1,1,1,1,1,1,0,0,1],![0,1,1,1,1,0,0,1,1,0],![0,1,0,1,1,1,0,1,0,0],![0,1,0,0,1,1,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,0,0,1,1,0,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 339186469930 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_339186469930

theorem no_odd_354604036745 :
    ∀ {f : Pell.Solution₁ (354604036745 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![5,7,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 11, 13}
  let H : Finset ℕ := {3, 11, 13}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,1,1,0,0],![1,0,1,0,1,1,0,0,0],![0,0,0,1,0,1,0,0,0],![1,0,1,0,1,1,1,0,0],![1,1,0,0,0,0,0,0,0],![0,1,0,1,1,0,1,0,0],![0,1,1,1,0,1,0,0,0],![1,1,1,1,1,0,0,0,0],![0,1,1,0,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,0,1,0,1,1,0,1] : Fin 9 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 13 then (![0,0,0,1,1,1,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 354604036745 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_354604036745

theorem no_odd_400856737190 :
    ∀ {f : Pell.Solution₁ (400856737190 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 11, 23}
  let H : Finset ℕ := {3, 11, 23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,0,0,0,0,1],![0,1,1,1,1,1,0,1,1,0],![0,1,1,0,0,0,0,1,0,0],![0,1,1,0,1,1,0,0,1,0],![0,1,1,0,0,0,1,0,0,0],![0,1,1,1,1,1,0,0,0,1],![0,0,0,0,1,0,0,0,1,0],![0,1,0,1,0,1,0,1,0,1],![0,1,0,1,0,0,1,0,0,1],![0,0,0,1,1,0,1,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 11 then (![1,0,1,1,0,1,1,1,1,0] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 400856737190 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_400856737190

theorem no_odd_410594147810 :
    ∀ {f : Pell.Solution₁ (410594147810 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 13, 19}
  let H : Finset ℕ := {3, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,0,0,0,0,0],![0,1,0,0,1,1,1,0,0,1],![0,0,0,0,0,0,1,0,0,1],![0,1,0,1,0,0,1,0,1,0],![0,0,1,1,1,1,1,0,0,0],![0,0,0,0,1,1,1,0,1,0],![0,1,1,0,1,1,1,0,1,0],![0,0,0,0,1,0,0,0,1,1],![0,0,1,0,0,1,0,0,1,0],![0,1,0,1,1,0,1,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,0,0,1,1,1,0,1,1] : Fin 10 → F2) i else if q.1 = 19 then (![1,0,1,0,1,1,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 410594147810 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_410594147810

theorem no_odd_425524844094 :
    ∀ {f : Pell.Solution₁ (425524844094 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,7,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 11, 13}
  let H : Finset ℕ := {5, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,1,1,1,0],![0,1,1,0,1,0,1,0,1,0],![0,1,0,1,1,1,0,0,1,0],![0,0,0,0,1,0,1,0,0,0],![0,0,0,0,1,1,0,1,0,0],![0,0,1,0,0,0,0,0,0,0],![0,0,1,1,1,1,1,0,0,0],![0,1,1,1,1,0,1,0,0,0],![0,1,1,1,1,1,1,1,1,0],![0,0,1,1,0,1,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,0,0,0,1,0,0,1,0] : Fin 10 → F2) i else if q.1 = 13 then (![1,0,1,0,1,1,0,1,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 425524844094 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_425524844094

theorem no_odd_440942410909 :
    ∀ {f : Pell.Solution₁ (440942410909 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![7,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 23}
  let H : Finset ℕ := {5, 23}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,0,1,1,0],![1,0,1,0,0,0,0,0,0],![0,1,0,0,1,0,1,1,0],![1,1,0,1,0,1,1,1,0],![0,1,1,0,0,0,0,1,0],![0,1,0,1,0,0,0,1,0],![1,1,0,0,0,0,1,0,0],![0,1,1,0,1,1,1,1,0],![1,0,1,1,1,1,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,0,0,0,1,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 440942410909 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_440942410909

theorem no_odd_457519193274 :
    ∀ {f : Pell.Solution₁ (457519193274 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {5, 7, 19}
  let H : Finset ℕ := {5, 7, 19}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,0,0,1,1,1],![0,1,1,1,1,1,0,1,1,1],![0,0,1,1,0,1,0,0,0,1],![0,1,0,0,1,0,1,0,0,1],![0,1,1,1,0,1,0,0,1,1],![0,1,1,0,0,0,1,1,1,1],![0,1,0,1,0,0,0,1,0,1],![0,1,1,0,0,1,0,1,0,1],![0,1,0,0,0,1,0,0,1,0],![0,0,1,0,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 7 then (![0,1,1,0,0,0,1,1,1,1] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 457519193274 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_457519193274

theorem no_odd_458899341670 :
    ∀ {f : Pell.Solution₁ (458899341670 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,11,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 13, 17}
  let H : Finset ℕ := {13, 17}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,1,1,1,1,1,1],![0,0,0,0,1,0,0,0,0,1],![0,0,0,0,1,0,1,0,0,1],![0,1,1,1,0,0,1,1,0,0],![0,0,1,0,1,0,0,1,1,1],![0,0,0,1,1,0,0,1,0,1],![0,1,0,1,0,0,0,0,1,1],![0,1,1,0,0,1,1,1,0,1],![0,1,0,1,1,1,0,0,1,1],![0,1,1,0,1,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,0,1,0,0,1,0,0,1] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 458899341670 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_458899341670

theorem no_odd_467358315710 :
    ∀ {f : Pell.Solution₁ (467358315710 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 7, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {3, 7, 31}
  let H : Finset ℕ := {3, 7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,1],![0,0,1,0,0,1,1,0,0,0],![0,1,1,0,0,1,0,0,0,1],![0,0,0,1,0,1,1,0,1,1],![0,0,1,1,0,1,1,1,0,0],![0,1,1,0,1,0,0,0,0,0],![0,1,1,1,1,0,0,0,1,1],![0,0,1,0,1,0,0,0,1,0],![0,0,0,1,1,1,1,1,0,1],![0,0,0,0,0,1,0,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,1,1,0,0,0,0,1,0] : Fin 10 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 467358315710 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_467358315710

theorem no_odd_494715875654 :
    ∀ {f : Pell.Solution₁ (494715875654 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 41} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,11,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {3, 5, 41}
  let H : Finset ℕ := {3, 5, 41}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,1,0,1,1,0],![0,1,1,0,0,0,0,0,1,0],![0,0,1,0,1,0,1,1,1,1],![0,0,0,1,1,0,0,1,1,0],![0,1,1,1,0,0,0,1,1,0],![0,1,1,0,1,1,1,0,1,0],![0,0,0,1,1,0,1,1,0,1],![0,0,1,0,1,0,0,0,0,1],![0,0,1,0,0,1,1,0,0,0],![0,1,0,1,0,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 5 then (![1,1,1,0,1,0,1,0,0,1] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 494715875654 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_494715875654

theorem no_odd_533772392153 :
    ∀ {f : Pell.Solution₁ (533772392153 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![7,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 19}
  let H : Finset ℕ := {3, 19}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,1,0],![0,0,0,0,0,0,1,1,0],![1,1,1,0,1,0,1,1,0],![0,1,0,1,0,0,0,0,0],![1,0,0,0,1,0,0,1,0],![0,0,0,0,0,0,1,0,0],![1,1,0,0,0,0,1,0,0],![1,1,1,1,0,0,1,1,0],![1,1,0,1,1,0,0,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,1,0,1,1,1,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 533772392153 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_533772392153

theorem no_odd_542335585610 :
    ∀ {f : Pell.Solution₁ (542335585610 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,7,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 11, 17}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,1,1,1,1],![0,1,0,0,1,1,1,1,1,0],![0,1,0,0,1,1,0,0,1,1],![0,0,0,0,1,0,1,0,0,0],![0,1,0,1,1,1,0,1,1,1],![0,0,1,1,0,1,0,1,1,0],![0,0,0,1,1,0,1,1,0,1],![0,1,0,0,1,0,1,0,1,1],![0,1,1,0,1,1,1,1,0,0],![0,1,1,1,0,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,1,0,0,0,1,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 542335585610 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_542335585610

theorem no_odd_654301641994 :
    ∀ {f : Pell.Solution₁ (654301641994 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 31} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,11,13,17,19,23,29,37,41]
  let Q : Finset ℕ := {3, 5, 31}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,0,0,0,1,1],![0,0,0,0,0,1,0,1,0,1],![0,0,1,0,0,1,1,0,0,0],![0,0,0,0,1,1,0,0,1,1],![0,0,0,1,0,1,0,0,0,1],![0,0,0,0,1,0,1,1,0,1],![0,1,1,1,0,0,1,1,0,1],![0,0,1,1,0,0,0,0,1,1],![0,0,1,1,1,1,1,0,0,1],![0,1,0,1,0,1,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,0,0,0,1,1,1,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 654301641994 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_654301641994

theorem no_odd_668681897862 :
    ∀ {f : Pell.Solution₁ (668681897862 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,3,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 7, 13}
  let H : Finset ℕ := {7, 13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,0,1,0,0,0],![0,1,0,1,1,1,0,0,1,0],![0,0,0,0,0,1,1,0,1,1],![0,1,0,1,1,1,1,0,1,0],![0,1,0,0,0,1,1,1,1,1],![0,1,1,1,1,1,0,1,1,0],![0,1,0,1,0,0,1,0,0,1],![0,1,0,0,1,1,0,0,0,0],![0,1,1,0,0,1,1,0,0,0],![0,0,0,1,0,0,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 13 then (![1,1,0,0,1,0,0,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 668681897862 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_668681897862

theorem no_odd_727871443845 :
    ∀ {f : Pell.Solution₁ (727871443845 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,7,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {11, 19}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,1,1,0],![1,1,1,1,0,0,0,0,0,0],![0,1,1,0,1,1,1,0,1,0],![0,1,0,0,1,0,1,1,1,0],![1,1,0,0,0,0,0,1,1,0],![0,1,0,1,0,1,0,1,0,0],![1,1,1,1,1,0,0,1,0,0],![1,1,0,1,0,1,1,0,1,0],![0,0,0,0,1,1,1,0,0,0],![0,0,0,1,1,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,1,0,1,1,0,1,0,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 727871443845 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_727871443845

theorem no_odd_747543645030 :
    ∀ {f : Pell.Solution₁ (747543645030 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {11, 37}
  let H : Finset ℕ := {11, 37}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,1,0,1,0,0,0,1],![0,0,1,1,1,0,1,0,1,1,0],![0,0,0,1,0,1,1,1,1,0,0],![0,0,1,1,0,0,1,1,0,0,1],![0,1,1,0,1,1,0,1,0,0,1],![0,0,0,1,0,1,1,0,1,1,1],![0,0,0,0,1,0,1,1,0,1,0],![0,0,1,1,1,0,0,0,0,0,0],![0,1,1,1,1,0,0,1,0,1,0],![0,0,0,1,1,1,0,1,0,0,0],![0,1,0,1,0,0,0,0,1,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,0,0,0,1,0,0,0,1,1,0] : Fin 11 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 747543645030 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_747543645030

theorem no_odd_762531988790 :
    ∀ {f : Pell.Solution₁ (762531988790 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 7, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,5,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 7, 19}
  let H : Finset ℕ := {3, 7}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,0,1,0,1,0,0],![0,1,1,0,1,1,0,1,0,1],![0,0,1,1,1,0,0,1,1,1],![0,0,1,0,1,0,0,0,1,1],![0,1,1,1,1,1,1,1,0,1],![0,1,0,1,1,1,0,0,0,1],![0,1,1,0,1,1,1,0,0,0],![0,0,1,0,1,1,1,0,1,0],![0,1,1,1,0,0,1,1,1,0],![0,1,0,0,1,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,1,0,0,0,1,1,1,0] : Fin 10 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 762531988790 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_762531988790

theorem no_odd_778133666310 :
    ∀ {f : Pell.Solution₁ (778133666310 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,19,29,31,37,41]
  let Q : Finset ℕ := {17, 23}
  let H : Finset ℕ := {17, 23}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,1,0,0,0,0,1,0],![0,1,1,0,0,1,0,0,0,1,0],![0,0,0,0,0,1,1,0,0,0,1],![0,0,1,1,0,1,0,0,1,0,1],![0,0,0,0,0,1,1,0,1,0,0],![0,0,0,0,1,1,1,0,0,1,0],![0,1,1,1,0,1,0,0,1,1,0],![0,0,1,0,1,1,0,0,1,1,0],![0,1,1,0,1,0,0,0,0,1,1],![0,1,0,0,0,0,0,0,1,1,0],![0,1,0,1,0,1,0,0,0,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 17 then (![0,0,0,0,0,1,1,0,0,1,0] : Fin 11 → F2) i else if q.1 = 23 then (![1,0,0,1,1,1,0,1,1,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 778133666310 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_778133666310

theorem no_odd_807029876730 :
    ∀ {f : Pell.Solution₁ (807029876730 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,17,19,23,31,37,41]
  let Q : Finset ℕ := {13, 29}
  let H : Finset ℕ := {13, 29}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,1,1,0,1,0,1,0,0],![0,1,0,1,0,0,0,1,0,0,1],![0,1,1,0,1,1,0,0,1,0,0],![0,1,1,1,1,0,0,1,1,0,0],![0,0,0,0,0,0,1,1,1,0,0],![0,1,0,0,0,1,1,0,1,1,0],![0,1,0,0,0,1,0,1,1,0,1],![0,1,0,0,1,0,1,0,0,0,0],![0,1,1,1,1,1,1,1,0,0,1],![0,1,0,1,1,1,1,0,1,1,1],![0,0,1,0,1,0,0,0,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![0,1,1,1,1,1,1,1,0,0,1] : Fin 11 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 807029876730 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_807029876730

theorem no_odd_822298009533 :
    ∀ {f : Pell.Solution₁ (822298009533 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,7,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {5, 37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,1,0],![1,0,0,1,0,0,0,0,0,0],![1,1,1,1,1,1,0,0,1,0],![0,0,1,0,1,1,0,1,1,0],![0,1,1,1,0,0,1,1,0,0],![0,0,1,0,0,0,1,1,1,0],![0,0,1,1,1,1,1,0,0,0],![1,0,0,0,0,1,0,0,1,0],![1,1,0,0,0,1,1,1,1,0],![1,0,1,1,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,1,0,1,0,1,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 822298009533 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_822298009533

theorem no_odd_881884821818 :
    ∀ {f : Pell.Solution₁ (881884821818 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 23}
  let H : Finset ℕ := {3, 23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,1,1,0,0,0,0],![0,1,1,1,0,1,0,0,1,1],![0,0,1,0,1,1,1,1,1,0],![0,1,0,0,0,1,1,0,1,0],![0,1,1,0,1,1,1,1,0,0],![0,0,1,1,1,1,0,1,1,1],![0,1,0,0,1,1,1,1,0,1],![0,1,1,1,0,1,1,1,1,0],![0,1,0,0,1,0,0,0,0,1],![0,0,1,0,0,0,1,1,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,0,1,1,0,0,1,0,1] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 881884821818 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_881884821818

theorem no_odd_941951280270 :
    ∀ {f : Pell.Solution₁ (941951280270 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({17, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,13,23,29,31,37,41]
  let Q : Finset ℕ := {17, 19}
  let H : Finset ℕ := {19}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,0,0,0,1,1,1,0,0],![0,1,1,0,1,0,0,0,1,1,0],![0,1,0,1,0,0,1,1,0,0,1],![0,1,0,0,0,1,1,1,1,1,1],![0,0,0,0,0,0,1,1,0,1,1],![0,1,1,1,1,0,0,1,0,0,0],![0,1,0,0,1,1,1,0,0,1,1],![0,1,1,1,1,0,1,1,0,1,1],![0,1,1,1,1,1,0,0,1,1,1],![0,1,0,1,1,0,1,1,1,1,0],![0,0,1,0,1,1,1,0,0,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![0,0,0,0,0,0,0,1,1,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 941951280270 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_941951280270

theorem no_odd_944876594805 :
    ∀ {f : Pell.Solution₁ (944876594805 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {7, 23}
  let H : Finset ℕ := {7, 23}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,0,0,0,0,0,0,0],![1,1,0,1,0,0,0,1,0,0],![0,1,0,1,0,0,0,0,0,0],![1,1,1,1,1,0,1,0,0,0],![1,0,1,0,1,1,0,0,0,0],![1,1,0,1,1,0,1,1,0,0],![1,0,0,0,1,1,1,1,0,0],![1,0,0,1,1,1,1,0,0,0],![1,1,1,1,0,1,1,0,0,0],![0,0,1,0,0,0,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,1,1,0,0,0,1,1,1] : Fin 10 → F2) i else if q.1 = 23 then (![1,1,0,0,0,1,0,0,1,1] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 944876594805 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_944876594805

theorem no_odd_1017559409790 :
    ∀ {f : Pell.Solution₁ (1017559409790 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({13, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,17,19,29,31,37,41]
  let Q : Finset ℕ := {13, 23}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,1,1,1,1,0,1,0],![0,0,1,1,1,1,0,1,1,1,0],![0,1,0,0,1,0,1,1,0,0,1],![0,0,0,1,0,1,1,1,1,0,1],![0,1,1,0,1,1,0,0,1,0,0],![0,1,1,0,0,0,0,0,0,1,0],![0,0,1,0,1,0,0,1,0,1,0],![0,0,0,0,1,1,1,1,1,1,0],![0,0,0,1,0,0,1,0,1,1,1],![0,0,1,1,1,1,1,0,0,1,0],![0,0,1,0,1,0,1,0,1,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,0,0,0,1,1,0,0,0,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1017559409790 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1017559409790

theorem no_odd_1049138839749 :
    ∀ {f : Pell.Solution₁ (1049138839749 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,7,11,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {5, 29}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,0,0,0,0,1,0,1,0,0],![1,0,1,0,0,0,1,0,0,0],![0,1,0,0,0,1,1,0,0,0],![1,0,1,1,0,1,1,1,1,0],![1,1,1,0,1,0,1,1,1,0],![1,1,0,0,0,0,1,0,1,0],![1,0,1,1,0,1,0,0,0,0],![1,1,1,0,0,1,0,1,0,0],![1,1,0,0,1,1,1,1,0,0],![0,0,0,1,1,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,1,0,0,0,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1049138839749 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1049138839749

theorem no_odd_1067544784306 :
    ∀ {f : Pell.Solution₁ (1067544784306 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 19}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,1],![0,1,1,0,0,0,0,1,0,0],![0,0,0,0,0,1,1,0,1,1],![0,0,1,0,0,0,1,0,1,0],![0,1,1,1,0,0,1,1,0,0],![0,0,1,1,0,1,1,1,1,1],![0,1,1,1,1,1,0,0,1,0],![0,0,1,1,1,0,1,0,0,0],![0,0,1,0,0,1,1,1,0,0],![0,1,0,0,1,0,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,1,1,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1067544784306 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1067544784306

theorem no_odd_1193138288342 :
    ∀ {f : Pell.Solution₁ (1193138288342 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 17}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,1],![0,1,0,0,0,1,1,0,0,1],![0,0,0,0,0,1,1,0,1,1],![0,1,0,1,0,1,0,0,0,1],![0,1,0,0,1,1,1,1,1,0],![0,1,1,1,1,1,0,1,1,0],![0,1,0,1,1,0,0,0,1,0],![0,0,0,1,1,1,1,0,0,0],![0,1,1,1,0,1,1,0,1,0],![0,0,0,0,0,0,1,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,0,1,1,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1193138288342 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1193138288342

theorem no_odd_1202570211570 :
    ∀ {f : Pell.Solution₁ (1202570211570 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {11, 23}
  let H : Finset ℕ := {11, 23}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,0,1,0,0,0],![0,1,0,1,1,1,1,0,1,0,1],![0,1,0,0,0,1,0,0,0,1,1],![0,1,1,1,0,0,0,1,0,0,1],![0,0,1,1,1,0,0,0,0,0,0],![0,1,1,1,0,1,1,0,0,1,0],![0,1,0,0,1,1,0,1,0,1,0],![0,0,1,0,1,1,0,0,1,0,1],![0,0,1,0,1,0,1,0,0,1,0],![0,0,1,1,1,1,0,0,1,1,0],![0,0,1,0,0,0,1,1,1,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,0,1,0,0,0,0,0,1,1] : Fin 11 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1202570211570 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1202570211570

theorem no_odd_1448810778701 :
    ∀ {f : Pell.Solution₁ (1448810778701 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 7} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 9 → ℕ := ![11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 7}
  let H : Finset ℕ := {3, 5, 7}
  let B : Matrix (Fin 9) (↥H ⊕ Fin 9) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,0,0,1,0,0],![0,1,0,0,1,0,1,0,0],![0,0,0,0,1,1,1,0,0],![1,0,1,1,0,0,0,0,0],![1,0,0,0,1,0,0,0,0],![0,0,0,1,0,0,1,0,0],![1,1,1,0,0,0,1,0,0],![1,1,0,0,1,1,0,0,0],![0,1,1,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,1,1,1,1,1,1,1,0] : Fin 9 → F2) i else if q.1 = 5 then (![0,1,1,0,1,0,1,0,0] : Fin 9 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
  have hprod : primeProd univ p = 1448810778701 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1448810778701

theorem no_odd_1498769771070 :
    ∀ {f : Pell.Solution₁ (1498769771070 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 29} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,11,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {7, 29}
  let H : Finset ℕ := {7, 29}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,0,0,1,0,0,0],![0,1,0,1,0,0,1,0,0,1,1],![0,1,1,0,1,0,1,1,0,0,1],![0,0,1,1,0,0,1,1,0,1,0],![0,1,0,0,0,1,0,0,0,0,1],![0,1,1,1,0,1,0,1,0,1,1],![0,1,1,1,1,0,1,1,1,1,0],![0,1,1,0,0,1,0,1,1,1,1],![0,1,1,0,0,0,1,0,1,1,0],![0,1,0,1,0,1,1,1,1,1,0],![0,0,1,0,1,0,1,1,1,0,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else if q.1 = 29 then (![0,0,0,0,1,0,0,1,0,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1498769771070 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1498769771070

theorem no_odd_1644596019066 :
    ∀ {f : Pell.Solution₁ (1644596019066 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,7,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {5, 37}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,0,0,1,1,1,0,1],![0,1,1,0,1,0,0,1,0,0,1],![0,1,1,0,0,0,1,1,1,1,0],![0,0,1,1,1,0,1,0,1,0,1],![0,1,0,0,0,1,0,0,1,0,1],![0,1,1,1,1,1,0,0,1,0,0],![0,1,0,1,0,1,0,1,1,0,0],![0,1,1,1,0,0,0,1,0,1,1],![0,1,1,1,1,1,1,0,1,1,1],![0,1,1,0,0,1,0,0,0,1,1],![0,0,1,0,0,0,1,1,0,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,1,0,0,0,1,0,1,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1644596019066 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1644596019066

theorem no_odd_1843940991074 :
    ∀ {f : Pell.Solution₁ (1843940991074 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 5, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![2,7,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 11}
  let H : Finset ℕ := {3, 5, 11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,0,0,0,0,1],![0,1,1,1,1,1,0,0,0,0],![0,1,0,0,0,1,0,0,1,0],![0,1,0,1,1,1,1,0,0,0],![0,0,1,0,1,1,0,1,0,0],![0,0,0,0,1,1,0,1,1,1],![0,0,0,1,0,0,0,0,1,0],![0,0,1,0,1,1,0,0,1,1],![0,0,0,0,0,1,1,0,1,1],![0,1,0,1,1,0,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 11 then (![1,0,1,0,0,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1843940991074 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1843940991074

theorem no_odd_1889753189610 :
    ∀ {f : Pell.Solution₁ (1889753189610 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,5,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {7, 23}
  let H : Finset ℕ := {7, 23}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,1,0,1,0],![0,0,0,0,0,0,1,1,0,0,1],![0,1,1,1,1,1,0,0,0,0,1],![0,0,1,1,1,0,1,1,0,1,1],![0,1,0,1,1,1,0,0,1,1,1],![0,0,1,0,1,0,1,0,1,1,1],![0,1,1,1,0,0,1,1,1,1,1],![0,0,1,1,1,1,0,1,1,0,0],![0,1,1,0,1,1,0,1,0,0,0],![0,0,0,1,1,1,1,0,0,1,0],![0,0,1,0,0,1,0,0,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else if q.1 = 23 then (![1,0,1,1,0,1,1,1,0,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 1889753189610 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1889753189610

theorem no_odd_1975651061865 :
    ∀ {f : Pell.Solution₁ (1975651061865 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({7, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,5,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {7, 11}
  let H : Finset ℕ := {7, 11}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,1,1,1,0],![1,0,1,0,0,0,0,0,1,0],![1,1,1,0,0,1,0,1,0,0],![1,0,0,1,1,0,0,0,0,0],![0,1,0,1,1,1,1,0,1,0],![1,0,0,1,1,0,1,1,0,0],![0,1,1,1,0,1,1,1,0,0],![1,0,0,1,0,1,1,0,1,0],![1,1,1,1,1,0,0,1,0,0],![0,1,0,1,0,1,0,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 11 then (![1,0,0,1,1,0,1,1,0,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 1975651061865 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_1975651061865

theorem no_odd_2340386642517 :
    ∀ {f : Pell.Solution₁ (2340386642517 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 10 → ℕ := ![3,7,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 13}
  let H : Finset ℕ := {13}
  let B : Matrix (Fin 10) (↥H ⊕ Fin 10) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,1,1,1,1,0,0,0,0],![1,0,0,0,0,0,0,0,1,0],![0,1,0,0,0,1,0,1,1,0],![1,1,1,1,0,1,1,1,1,0],![1,0,1,1,1,0,0,0,0,0],![1,1,0,1,1,1,0,1,0,0],![1,0,0,0,1,0,0,1,0,0],![1,0,0,1,0,1,0,1,1,0],![1,0,0,0,1,1,1,0,1,0],![0,1,1,0,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl q => if q.1 = 13 then (![1,1,1,1,0,0,0,0,1,0] : Fin 10 → F2) i else 0
  have hprod : primeProd univ p = 2340386642517 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_2340386642517

theorem no_odd_2645654465454 :
    ∀ {f : Pell.Solution₁ (2645654465454 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 23} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,7,11,13,17,19,29,31,37,41]
  let Q : Finset ℕ := {5, 23}
  let H : Finset ℕ := {5, 23}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,1,1,1,0,1,1,0],![0,1,1,0,1,1,1,1,1,0,0],![0,1,0,0,0,0,0,1,0,1,0],![0,0,0,1,1,1,1,0,0,1,0],![0,1,1,1,0,1,1,1,0,0,0],![0,1,0,1,0,0,0,0,1,1,0],![0,1,1,1,1,0,0,0,0,0,0],![0,1,0,0,0,0,1,0,1,0,0],![0,1,1,0,0,0,1,1,1,1,0],![0,1,1,1,0,1,1,1,1,1,0],![0,0,1,1,0,0,1,0,1,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,0,1,0,0,1,1,0,0,1,1] : Fin 11 → F2) i else if q.1 = 23 then (![0,1,0,1,1,0,0,0,1,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 2645654465454 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_2645654465454

theorem no_odd_2740993365110 :
    ∀ {f : Pell.Solution₁ (2740993365110 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,5,7,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {3, 37}
  let H : Finset ℕ := {3, 37}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,0,1,0,0,1,0],![0,1,1,0,0,0,0,1,1,1,1],![0,0,0,0,0,0,1,0,1,0,1],![0,1,0,0,0,1,1,0,0,0,0],![0,0,1,1,0,1,1,1,1,0,0],![0,1,0,1,1,1,0,0,0,1,0],![0,1,1,1,1,0,0,0,0,0,0],![0,1,1,1,1,0,1,0,1,1,0],![0,1,0,1,0,1,1,1,0,1,0],![0,0,1,1,0,1,0,0,1,1,1],![0,1,1,0,0,1,0,0,0,1,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![1,0,0,0,1,1,1,1,1,0,1] : Fin 11 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 2740993365110 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_2740993365110

theorem no_odd_3579414865026 :
    ∀ {f : Pell.Solution₁ (3579414865026 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 17} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,7,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 17}
  let H : Finset ℕ := {5, 17}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,1,0,1,1,1,1,0,0],![0,0,1,1,0,0,0,0,1,0,0],![0,1,1,1,0,0,0,1,0,0,1],![0,1,0,1,0,0,0,0,1,1,0],![0,0,0,0,1,1,0,0,0,0,1],![0,1,0,1,1,0,0,1,1,1,1],![0,1,1,1,0,1,0,0,1,1,1],![0,1,0,0,0,1,0,0,1,0,0],![0,1,0,1,0,0,1,0,0,1,1],![0,0,0,0,1,1,1,0,1,1,1],![0,0,0,1,0,1,1,1,0,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,1,1,0,1,0,0,1,1,1] : Fin 11 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 3579414865026 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_3579414865026

theorem no_odd_5531822973222 :
    ∀ {f : Pell.Solution₁ (5531822973222 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,7,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 11}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,1,0,1,0,1,1,1],![0,1,0,1,1,0,0,0,1,1,1],![0,0,0,1,1,0,0,1,0,1,0],![0,1,1,0,0,0,1,1,1,1,1],![0,0,0,1,0,1,0,0,0,0,1],![0,1,1,1,0,0,1,0,1,1,0],![0,1,0,0,1,0,0,0,0,1,1],![0,1,0,0,0,1,0,0,1,0,0],![0,0,0,1,0,1,1,0,1,0,0],![0,0,1,1,0,1,0,1,1,1,0],![0,1,1,1,0,0,1,0,0,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![0,1,1,1,0,1,0,0,0,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 5531822973222 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_5531822973222

theorem no_odd_7801288808390 :
    ∀ {f : Pell.Solution₁ (7801288808390 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 13} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,5,7,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 13}
  let H : Finset ℕ := {3, 13}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,1,0,0,0,0,0,0,1],![0,0,1,1,0,0,1,0,0,1,0],![0,1,1,1,1,1,0,0,0,0,1],![0,0,0,0,0,1,1,0,1,0,0],![0,1,0,1,0,1,1,1,0,0,1],![0,1,0,1,0,1,0,0,1,0,1],![0,1,0,1,0,1,0,0,1,1,0],![0,0,0,1,1,0,0,0,0,1,0],![0,1,1,1,0,0,0,0,1,0,0],![0,0,0,1,1,1,0,1,1,0,1],![0,1,1,0,0,0,0,1,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else if q.1 = 13 then (![0,0,1,1,0,1,0,0,0,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 7801288808390 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_7801288808390

theorem no_odd_8222980095330 :
    ∀ {f : Pell.Solution₁ (8222980095330 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({37} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 12 → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {37}
  let H : Finset ℕ := {37}
  let B : Matrix (Fin 12) (↥H ⊕ Fin 12) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,0,0,1,0,1,1,0,0,0,0],![0,1,0,1,0,1,1,1,1,0,1,1],![0,1,1,1,1,0,1,1,0,0,1,1],![0,1,1,1,0,1,0,0,0,0,1,1],![0,0,0,1,0,1,0,0,1,0,1,0],![0,1,1,1,1,1,0,1,1,1,0,0],![0,1,1,0,1,0,0,0,0,0,1,0],![0,1,1,1,0,0,1,1,0,0,0,0],![0,1,0,1,1,1,0,1,0,1,1,0],![0,1,0,0,1,0,0,1,0,0,0,1],![0,1,0,0,0,0,1,0,1,0,1,0],![0,0,0,1,1,0,0,0,1,1,0,0]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl q => if q.1 = 37 then (![0,1,0,1,1,0,1,1,1,1,1,0] : Fin 12 → F2) i else 0
  have hprod : primeProd univ p = 8222980095330 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_8222980095330

theorem no_odd_8692864672206 :
    ∀ {f : Pell.Solution₁ (8692864672206 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5, 7} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,3,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5, 7}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,1,1,1,1,0,1,0],![0,0,0,0,0,1,0,1,0,0,1],![0,0,0,1,0,1,1,0,1,0,0],![0,1,1,1,1,0,1,0,0,0,1],![0,0,0,1,0,1,0,0,0,0,1],![0,1,0,0,0,1,0,0,1,1,0],![0,1,0,1,1,0,1,1,1,1,0],![0,0,1,1,1,0,0,1,0,1,0],![0,1,1,1,1,0,0,0,1,1,1],![0,0,0,1,1,1,1,1,1,0,1],![0,0,0,0,1,0,1,0,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![1,0,0,1,0,1,0,0,0,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 8692864672206 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_8692864672206

theorem no_odd_9219704955370 :
    ∀ {f : Pell.Solution₁ (9219704955370 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,5,7,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 11}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,0,0,0,0,0,0,0,0,1],![0,1,0,1,0,1,0,0,1,0,1],![0,1,1,1,1,0,0,0,1,1,0],![0,0,0,0,1,0,1,1,1,0,1],![0,0,1,1,0,1,1,0,1,1,0],![0,0,0,1,1,1,1,0,0,1,0],![0,0,0,0,0,0,1,1,0,1,1],![0,0,1,1,1,0,0,0,0,1,1],![0,1,0,0,1,1,0,0,1,1,1],![0,0,0,0,0,1,1,0,1,1,1],![0,1,1,0,0,0,1,1,1,0,1]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,1,1,1,1,0,0,1,0,0] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 9219704955370 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_9219704955370

theorem no_odd_14488107787010 :
    ∀ {f : Pell.Solution₁ (14488107787010 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({3, 7} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![2,5,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 7}
  let H : Finset ℕ := {3}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,0,0,0,1],![0,1,1,0,1,1,0,0,1,1,1],![0,0,1,0,1,1,1,0,1,1,0],![0,0,0,0,1,0,0,1,0,0,1],![0,0,1,0,0,0,1,0,1,1,1],![0,0,1,1,1,1,1,0,0,1,0],![0,1,1,1,1,0,1,1,1,0,0],![0,1,0,1,0,1,1,0,0,0,1],![0,1,1,1,0,1,0,0,1,0,1],![0,1,0,1,1,1,0,0,1,0,0],![0,1,1,0,1,1,0,1,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 3 then (![0,0,1,1,0,0,0,1,0,1,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 14488107787010 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_14488107787010

theorem no_odd_16013171764590 :
    ∀ {f : Pell.Solution₁ (16013171764590 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({19} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 12 → ℕ := ![2,3,5,7,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {19}
  let H : Finset ℕ := {19}
  let B : Matrix (Fin 12) (↥H ⊕ Fin 12) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,1,1,1,0,1,0,1,0,1,1,0],![0,1,0,1,0,0,0,1,0,0,1,0],![0,1,1,1,1,0,0,0,1,0,0,1],![0,1,0,0,1,0,0,1,1,1,0,1],![0,1,1,1,1,1,0,0,0,0,0,0],![0,0,1,1,1,1,1,1,1,1,1,0],![0,1,0,0,0,0,1,1,0,1,1,0],![0,1,0,0,0,1,1,0,1,0,1,0],![0,0,0,1,1,0,0,0,0,1,1,0],![0,0,1,0,0,0,0,0,1,0,1,1],![0,0,0,0,1,1,1,1,0,0,1,0],![0,0,1,0,1,1,0,0,0,1,0,1]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl q => if q.1 = 19 then (![1,0,0,1,0,1,0,0,0,1,1,1] : Fin 12 → F2) i else 0
  have hprod : primeProd univ p = 16013171764590 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_16013171764590

theorem no_odd_27659114866110 :
    ∀ {f : Pell.Solution₁ (27659114866110 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({11} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 12 → ℕ := ![2,3,5,7,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {11}
  let H : Finset ℕ := {11}
  let B : Matrix (Fin 12) (↥H ⊕ Fin 12) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![0,0,1,0,0,0,0,1,1,1,0,1],![0,0,1,1,0,0,0,0,0,1,0,0],![0,1,0,1,1,1,1,1,0,0,0,0],![0,0,0,1,1,1,1,1,1,1,0,1],![0,1,0,1,1,0,1,0,0,0,1,1],![0,0,0,0,1,1,1,1,0,0,1,0],![0,1,0,1,0,1,1,1,1,0,0,1],![0,0,1,1,1,1,0,1,0,0,1,1],![0,0,1,0,1,1,0,1,0,0,0,0],![0,1,1,0,1,1,0,0,0,1,0,0],![0,0,0,1,1,0,0,1,0,1,1,0],![0,0,0,1,0,0,0,1,1,0,0,0]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl q => if q.1 = 11 then (![1,1,1,1,0,1,1,1,0,1,0,1] : Fin 12 → F2) i else 0
  have hprod : primeProd univ p = 27659114866110 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_27659114866110

theorem no_odd_30425026352721 :
    ∀ {f : Pell.Solution₁ (30425026352721 : ℤ)}, Pell.IsFundamental f →
      ∀ {n : ℕ}, Odd n → Odd (f^n).x → (∀ q ∈ ({5} : Finset ℕ), (q : ℤ) ∣ (f^n).y) → False := by
  let p : Fin 11 → ℕ := ![3,7,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {5}
  let H : Finset ℕ := {5}
  let B : Matrix (Fin 11) (↥H ⊕ Fin 11) F2 :=
    fun i r => match r with
    | Sum.inr j => (![![1,1,0,1,1,1,1,1,1,1,0],![1,1,0,1,0,0,0,1,1,1,0],![1,0,1,0,1,1,0,0,0,0,0],![1,1,0,0,1,0,1,1,0,1,0],![0,1,1,0,0,0,1,0,0,1,0],![1,0,0,1,0,1,1,1,0,1,0],![0,0,1,0,1,1,0,1,1,1,0],![0,1,1,1,1,1,0,1,0,1,0],![0,1,1,0,1,1,1,0,1,0,0],![1,0,0,0,1,0,1,0,1,1,0],![0,0,0,1,1,1,1,0,1,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl q => if q.1 = 5 then (![0,1,0,1,1,0,0,0,0,0,1] : Fin 11 → F2) i else 0
  have hprod : primeProd univ p = 30425026352721 := by decide
  rw [← hprod]
  intro f hf n hn hx hc
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx hc

#print axioms no_odd_30425026352721
end PrimeComplete.Track2.OddOrder13
