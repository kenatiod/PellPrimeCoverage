module

public import PrimeComplete.Track2.AssignmentCoverage
public import OddOrder13

@[expose] public section

namespace PrimeComplete.Track2.Coverage.Order13
open Finset
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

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



theorem no_index_one_8720021310 :
    ∀ {f : Pell.Solution₁ (8720021310 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({23, 37, 41} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 8720021310 f.y {23, 37, 41} → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,13,17,19,29,31]
  let Q : Finset ℕ := {23, 37, 41}
  let E : Finset ℕ := {23, 37, 41}
  let z : Fin 10 → Bool := ![true,true,true,true,false,true,true,true,true,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![0,1,0,1,1,1,0,0,0,0],![0,0,1,0,1,0,1,1,0,1],![0,0,0,1,1,0,1,0,0,0],![0,0,0,0,0,1,0,1,0,1],![0,0,1,1,0,1,1,1,0,0],![0,1,1,1,1,0,1,0,0,1],![0,1,0,0,1,1,1,0,0,1],![0,0,0,1,0,1,0,0,0,1],![0,1,1,1,1,1,1,0,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 23 then (![0,1,1,0,1,0,0,1,0,1] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,1,1,1,0,1,1,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 8720021310 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 341 25571910
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 341 25571910 E W →
        fits 25571910 (E \ W) {11, 31, 37, 41} {13, 17} ∨
        fits 25571910 (E \ W) {11, 23, 31, 37, 41} {13, 29} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {11, 31, 37, 41} {13, 17} h1 OddOrder13.no_support_8720021310_2
  · exact hw.predecessor {11, 23, 31, 37, 41} {13, 29} h2 OddOrder13.no_support_8720021310_3

#print axioms no_index_one_8720021310

theorem no_index_one_26033221830 :
    ∀ {f : Pell.Solution₁ (26033221830 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({13, 29, 31} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 26033221830 f.y {13, 29, 31} → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,11,17,19,23,37,41]
  let Q : Finset ℕ := {13, 29, 31}
  let E : Finset ℕ := {13, 29, 31}
  let z : Fin 10 → Bool := ![true,false,true,false,true,true,true,true,true,true]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![0,1,0,0,1,0,1,0,1,1],![0,0,0,1,0,0,0,1,1,1],![0,1,0,0,0,0,1,1,0,0],![0,1,0,0,0,0,1,0,1,0],![0,0,0,0,0,1,0,0,1,1],![0,0,1,1,1,0,0,0,1,0],![0,0,1,0,1,0,1,0,0,0],![0,0,0,0,0,1,1,1,0,0],![0,1,1,1,0,1,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 13 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,0,1,0,1,1,1,1,1,1] : Fin 10 → F2) i
  have hprod : primeProd univ p = 26033221830 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 21 1239677230
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 21 1239677230 E W →
        fits 1239677230 (E \ W) {3, 7, 13, 29} {5, 17, 37} ∨
        fits 1239677230 (E \ W) {3, 7, 13, 29, 31} {5, 17, 37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {3, 7, 13, 29} {5, 17, 37} h1 OddOrder13.no_support_26033221830_57
  · exact hw.predecessor {3, 7, 13, 29, 31} {5, 17, 37} h2 OddOrder13.no_support_26033221830_58

#print axioms no_index_one_26033221830

theorem no_index_one_42671846217 :
    ∀ {f : Pell.Solution₁ (42671846217 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({5, 23, 31} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 42671846217 f.y {5, 23, 31} → False := by
  let p : Fin 9 → ℕ := ![3,7,11,13,17,19,29,37,41]
  let Q : Finset ℕ := {5, 23, 31}
  let E : Finset ℕ := {2, 5, 23, 31}
  let z : Fin 9 → Bool := ![false,true,false,true,false,false,true,true,true]
  let B : Matrix (Fin 9) ((↥Q ⊕ Fin 9) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![1,1,0,1,1,1,1,1,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,1,1,0],![0,0,0,0,1,0,1,1,0],![1,1,0,0,0,1,1,0,0],![0,1,1,1,0,1,0,0,0],![1,0,1,1,1,0,0,0,0],![0,1,0,0,1,1,1,0,0],![0,0,1,0,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
    | Sum.inr _ => (![0,1,0,1,0,0,1,1,1] : Fin 9 → F2) i
  have hprod : primeProd univ p = 42671846217 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 1 B z 10659 4003363
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 10659 4003363 E W →
        fits 4003363 (E \ W) {3, 11, 17, 19} {29, 41} ∨
        fits 4003363 (E \ W) {3, 11, 17, 19, 23} {29, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {3, 11, 17, 19} {29, 41} h1 OddOrder13.no_support_42671846217_64
  · exact hw.predecessor {3, 11, 17, 19, 23} {29, 41} h2 OddOrder13.no_support_42671846217_65

#print axioms no_index_one_42671846217

theorem no_index_one_43973155590 :
    ∀ {f : Pell.Solution₁ (43973155590 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({11, 17, 37} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 43973155590 f.y {11, 17, 37} → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,19,23,29,31,41]
  let Q : Finset ℕ := {11, 17, 37}
  let E : Finset ℕ := {11, 17, 37}
  let z : Fin 10 → Bool := ![true,true,true,true,false,false,false,true,false,true]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![0,0,0,1,1,1,0,1,0,0],![0,1,0,1,0,0,1,0,1,0],![0,0,1,1,0,0,0,0,1,1],![0,0,0,0,0,1,0,1,0,0],![0,1,1,0,0,0,0,0,0,1],![0,1,0,1,1,0,1,0,0,1],![0,1,1,1,0,1,1,0,0,1],![0,0,1,1,0,1,0,0,1,0],![0,0,1,1,1,1,1,0,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,1,1,1,0,0,0,1,0,1] : Fin 10 → F2) i
  have hprod : primeProd univ p = 43973155590 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 176111 249690
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 176111 249690 E W →
        fits 249690 (E \ W) {11, 13, 19, 23, 31} {17, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.predecessor {11, 13, 19, 23, 31} {17, 37, 41} h1 OddOrder13.no_support_43973155590_45

#print axioms no_index_one_43973155590

theorem no_index_one_48186611265 :
    ∀ {f : Pell.Solution₁ (48186611265 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({7, 11, 41} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 48186611265 f.y {7, 11, 41} → False := by
  let p : Fin 9 → ℕ := ![3,5,13,17,19,23,29,31,37]
  let Q : Finset ℕ := {7, 11, 41}
  let E : Finset ℕ := {2, 7, 11, 41}
  let z : Fin 9 → Bool := ![false,true,true,false,true,false,true,false,false]
  let B : Matrix (Fin 9) ((↥Q ⊕ Fin 9) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![1,1,1,0,0,1,0,1,0],![0,0,0,0,0,0,0,0,0],![1,0,1,1,1,0,1,0,0],![1,0,1,0,1,0,1,1,0],![0,0,0,1,1,0,1,1,0],![1,0,1,0,0,0,1,0,0],![0,1,1,0,1,1,0,0,0],![0,0,1,0,1,1,0,1,0],![0,0,0,1,0,1,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 7 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 41 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
    | Sum.inr _ => (![0,1,1,0,1,0,1,0,0] : Fin 9 → F2) i
  have hprod : primeProd univ p = 48186611265 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 1 B z 1345431 35815
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 1345431 35815 E W →
        fits 35815 (E \ W) {3, 17, 23, 31, 37} {13, 29, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.predecessor {3, 17, 23, 31, 37} {13, 29, 41} h1 OddOrder13.no_support_48186611265_26

#print axioms no_index_one_48186611265

theorem no_index_one_70739424210 :
    ∀ {f : Pell.Solution₁ (70739424210 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({11, 17, 23} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 70739424210 f.y {11, 17, 23} → False := by
  let p : Fin 10 → ℕ := ![2,3,5,7,13,19,29,31,37,41]
  let Q : Finset ℕ := {11, 17, 23}
  let E : Finset ℕ := {11, 17, 23}
  let z : Fin 10 → Bool := ![true,false,true,true,false,true,true,false,true,true]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![0,0,1,1,0,0,1,0,0,0],![0,1,1,0,0,0,0,1,1,1],![0,0,1,1,0,0,0,1,0,1],![0,1,1,0,1,0,0,0,1,0],![0,1,1,1,1,0,0,0,0,1],![0,0,0,1,0,1,1,0,1,1],![0,1,1,0,0,1,1,1,0,1],![0,0,1,0,1,0,1,0,0,0],![0,0,0,0,0,1,0,1,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,0,1,1,0,1,1,0,1,1] : Fin 10 → F2) i
  have hprod : primeProd univ p = 70739424210 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 1209 58510690
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 1209 58510690 E W →
        fits 58510690 (E \ W) {3, 13, 23, 31} {5, 29, 37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.predecessor {3, 13, 23, 31} {5, 29, 37} h1 OddOrder13.no_support_70739424210_94

#print axioms no_index_one_70739424210

theorem no_index_one_86092321315 :
    ∀ {f : Pell.Solution₁ (86092321315 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 19, 31} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 86092321315 f.y {3, 19, 31} → False := by
  let p : Fin 9 → ℕ := ![5,7,11,13,17,23,29,37,41]
  let Q : Finset ℕ := {3, 19, 31}
  let E : Finset ℕ := {2, 3, 19, 31}
  let z : Fin 9 → Bool := ![true,true,false,true,true,true,true,true,false]
  let B : Matrix (Fin 9) ((↥Q ⊕ Fin 9) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0],![0,1,0,1,0,1,0,0,0],![0,0,1,0,0,0,0,0,1],![1,0,0,1,1,0,1,0,1],![1,1,0,1,1,1,0,0,1],![0,0,1,1,1,1,1,0,0],![0,1,1,0,0,0,0,0,0],![1,0,1,0,1,1,0,0,0],![0,1,0,1,0,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
    | Sum.inr _ => (![1,1,0,1,1,1,1,1,0] : Fin 9 → F2) i
  have hprod : primeProd univ p = 86092321315 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 451 190892065
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 451 190892065 E W →
        fits 190892065 (E \ W) {3, 11, 41} {37} ∨
        fits 190892065 (E \ W) {2, 3, 11, 41} {5, 13, 17} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {3, 11, 41} {37} h1 OddOrder13.no_support_86092321315_69
  · exact hw.predecessor {2, 3, 11, 41} {5, 13, 17} h2 OddOrder13.no_support_86092321315_70

#print axioms no_index_one_86092321315

theorem no_index_one_124590607505 :
    ∀ {f : Pell.Solution₁ (124590607505 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 11, 37} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 124590607505 f.y {3, 11, 37} → False := by
  let p : Fin 9 → ℕ := ![5,7,13,17,19,23,29,31,41]
  let Q : Finset ℕ := {3, 11, 37}
  let E : Finset ℕ := {2, 3, 11, 37}
  let z : Fin 9 → Bool := ![true,true,false,false,true,true,false,true,false]
  let B : Matrix (Fin 9) ((↥Q ⊕ Fin 9) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0],![0,0,1,1,1,1,1,0,0],![0,1,1,1,1,1,0,0,0],![0,1,1,0,0,0,0,0,0],![1,1,1,1,1,0,0,0,0],![1,0,1,0,0,0,1,0,0],![0,0,0,1,0,1,1,0,0],![1,0,1,0,1,0,0,1,0],![0,0,1,1,0,0,1,1,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 37 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
    | Sum.inr _ => (![1,1,0,0,1,1,0,1,0] : Fin 9 → F2) i
  have hprod : primeProd univ p = 124590607505 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 262769 474145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 262769 474145 E W →
        fits 262769 W {3, 5, 7, 19, 23, 31} {17, 37, 41} ∨
        fits 262769 W {5, 7, 19, 23, 31} {17, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.successor {3, 5, 7, 19, 23, 31} {17, 37, 41} h1 OddOrder13.no_support_124590607505_50
  · exact hw.successor {5, 7, 19, 23, 31} {17, 37, 41} h2 OddOrder13.no_support_124590607505_51

#print axioms no_index_one_124590607505

theorem no_index_one_203511881958 :
    ∀ {f : Pell.Solution₁ (203511881958 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({5, 13, 23} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 203511881958 f.y {5, 13, 23} → False := by
  let p : Fin 10 → ℕ := ![2,3,7,11,17,19,29,31,37,41]
  let Q : Finset ℕ := {5, 13, 23}
  let E : Finset ℕ := {5, 13, 23}
  let z : Fin 10 → Bool := ![false,false,true,false,false,true,false,true,false,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,1,1,1,0,1,1,1,0],![0,1,0,1,0,1,1,0,0,1],![0,0,0,0,0,0,0,0,0,0],![0,1,0,0,1,0,0,0,1,1],![0,0,1,0,1,1,1,1,0,1],![0,1,0,1,0,0,0,0,0,0],![0,1,1,0,0,0,0,1,1,0],![0,1,1,1,0,1,0,0,1,0],![0,1,0,1,0,0,0,1,0,1],![0,1,1,1,1,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 5 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 13 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 23 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![0,0,1,0,0,1,0,1,0,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 203511881958 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 2 B z 49360146 4123
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 49360146 4123 E W →
        fits 49360146 W {5, 7, 13, 19, 23, 31} {17, 37, 41} ∨
        fits 49360146 W {5, 7, 13, 19, 31} {17, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.successor {5, 7, 13, 19, 23, 31} {17, 37, 41} h1 OddOrder13.no_support_203511881958_98
  · exact hw.successor {5, 7, 13, 19, 31} {17, 37, 41} h2 OddOrder13.no_support_203511881958_99

#print axioms no_index_one_203511881958

theorem no_index_one_485247629230 :
    ∀ {f : Pell.Solution₁ (485247629230 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 11, 19} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 485247629230 f.y {3, 11, 19} → False := by
  let p : Fin 10 → ℕ := ![2,5,7,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 11, 19}
  let E : Finset ℕ := {3, 11, 19}
  let z : Fin 10 → Bool := ![false,true,true,true,true,false,true,true,true,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,1,0,1,0,1,1,0,0,1],![0,0,0,0,0,0,0,0,0,0],![0,0,1,0,1,1,0,0,0,1],![0,0,0,1,0,0,1,0,0,1],![0,0,0,0,0,1,0,1,0,1],![0,1,1,1,0,0,0,0,0,0],![0,0,1,1,1,0,1,1,0,0],![0,1,0,1,0,1,1,1,1,1],![0,1,0,1,1,1,0,1,0,0],![0,1,1,0,0,0,0,0,1,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 11 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![0,1,1,1,1,0,1,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 485247629230 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 1 B z 1886 257289305
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 1886 257289305 E W →
        fits 257289305 (E \ W) {2, 11, 19, 23, 41} {13, 17, 37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.predecessor {2, 11, 19, 23, 41} {13, 17, 37} h1 OddOrder13.no_support_485247629230_111

#print axioms no_index_one_485247629230

theorem no_index_one_596569144171 :
    ∀ {f : Pell.Solution₁ (596569144171 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 5, 17} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 596569144171 f.y {3, 5, 17} → False := by
  let p : Fin 9 → ℕ := ![7,11,13,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 5, 17}
  let E : Finset ℕ := {2, 3, 5, 17}
  let z : Fin 9 → Bool := ![true,false,true,true,true,true,true,true,false]
  let B : Matrix (Fin 9) ((↥Q ⊕ Fin 9) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0],![0,0,1,1,1,0,1,0,0],![1,1,1,1,0,0,1,1,0],![1,1,0,1,1,1,0,1,0],![1,0,0,0,0,1,1,0,0],![0,0,1,0,0,1,0,0,0],![1,1,1,0,0,1,0,0,0],![0,1,1,0,1,0,0,1,0],![0,1,0,0,1,0,1,0,0]] : Fin 9 → Fin 9 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 5 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else if q.1 = 17 then (![0,0,0,0,0,0,0,0,0] : Fin 9 → F2) i else 0
    | Sum.inr _ => (![1,0,1,1,1,1,1,1,0] : Fin 9 → F2) i
  have hprod : primeProd univ p = 596569144171 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 451 1322769721
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 451 1322769721 E W →
        fits 1322769721 (E \ W) {3, 11, 41} {37} ∨
        fits 1322769721 (E \ W) {2, 3, 11, 41} {5, 13, 17} ∨
        fits 1322769721 (E \ W) {3, 5, 11, 41} {17, 29, 37} ∨
        fits 1322769721 (E \ W) {2, 3, 5, 11, 41} {17, 29, 37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2 | h3 | h4
  · exact hw.predecessor {3, 11, 41} {37} h1 OddOrder13.no_support_596569144171_121
  · exact hw.predecessor {2, 3, 11, 41} {5, 13, 17} h2 OddOrder13.no_support_596569144171_122
  · exact hw.predecessor {3, 5, 11, 41} {17, 29, 37} h3 OddOrder13.no_support_596569144171_123
  · exact hw.predecessor {2, 3, 5, 11, 41} {17, 29, 37} h4 OddOrder13.no_support_596569144171_124

#print axioms no_index_one_596569144171

theorem no_index_one_754963433070 :
    ∀ {f : Pell.Solution₁ (754963433070 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({13, 31} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 754963433070 f.y {13, 31} → False := by
  let p : Fin 11 → ℕ := ![2,3,5,7,11,17,19,23,29,37,41]
  let Q : Finset ℕ := {13, 31}
  let E : Finset ℕ := {13, 31}
  let z : Fin 11 → Bool := ![true,false,false,false,true,true,false,false,false,false,true]
  let B : Matrix (Fin 11) ((↥Q ⊕ Fin 11) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,1,0,0,1,1],![0,1,1,0,1,0,0,1,0,1,1],![0,1,1,1,1,0,0,0,1,0,1],![0,1,1,1,0,0,1,1,1,1,0],![0,1,0,0,1,1,0,0,1,0,0],![0,0,1,1,1,1,0,1,1,1,0],![0,1,1,0,0,1,0,0,0,0,0],![0,1,1,1,1,1,0,0,0,1,1],![0,1,1,1,0,1,1,0,0,1,0],![0,0,0,0,1,1,1,0,0,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 13 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else if q.1 = 31 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
    | Sum.inr _ => (![1,0,0,0,1,1,0,0,0,0,1] : Fin 11 → F2) i
  have hprod : primeProd univ p = 754963433070 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 49234605 15334
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 49234605 15334 E W →
        fits 49234605 W {2, 11, 13, 17, 41} {5, 37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.successor {2, 11, 13, 17, 41} {5, 37} h1 OddOrder13.no_support_754963433070_74

#print axioms no_index_one_754963433070

theorem no_index_one_2668861960765 :
    ∀ {f : Pell.Solution₁ (2668861960765 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 19} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 2668861960765 f.y {3, 19} → False := by
  let p : Fin 10 → ℕ := ![5,7,11,13,17,23,29,31,37,41]
  let Q : Finset ℕ := {3, 19}
  let E : Finset ℕ := {2, 3, 19}
  let z : Fin 10 → Bool := ![true,true,false,true,true,true,true,true,true,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![1,0,0,0,1,1,0,0,0,0],![1,1,1,0,0,0,0,1,0,0],![0,1,0,1,0,1,0,0,0,0],![1,0,1,1,0,1,1,1,0,0],![0,0,1,1,0,0,0,1,0,0],![0,0,1,0,1,0,0,1,0,0],![1,1,0,0,0,1,0,1,0,0],![1,1,0,1,1,1,1,0,0,0],![0,1,1,0,0,1,1,0,0,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 19 then (![0,1,0,0,1,0,0,1,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,1,0,1,1,1,1,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 2668861960765 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 451 5917654015
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 451 5917654015 E W →
        fits 5917654015 (E \ W) {3, 11, 41} {37} ∨
        fits 5917654015 (E \ W) {3, 11, 19, 41} {5, 13, 29} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {3, 11, 41} {37} h1 OddOrder13.no_support_2668861960765_113
  · exact hw.predecessor {3, 11, 19, 41} {5, 13, 29} h2 OddOrder13.no_support_2668861960765_114

#print axioms no_index_one_2668861960765

theorem no_index_one_3900644404195 :
    ∀ {f : Pell.Solution₁ (3900644404195 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 13} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 3900644404195 f.y {3, 13} → False := by
  let p : Fin 10 → ℕ := ![5,7,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 13}
  let E : Finset ℕ := {2, 3, 13}
  let z : Fin 10 → Bool := ![true,true,false,true,true,true,true,true,true,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![1,1,1,1,0,1,0,1,0,1],![0,0,1,0,0,0,0,0,0,1],![0,1,1,1,1,1,1,0,0,1],![1,0,1,0,0,1,0,0,0,1],![0,1,1,0,1,0,0,1,0,1],![0,1,0,1,0,1,0,0,0,0],![1,1,0,0,0,0,0,1,0,1],![0,1,1,0,0,0,1,0,0,1],![0,1,0,1,1,0,1,1,0,1]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 13 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,1,0,1,1,1,1,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 3900644404195 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 451 8648878945
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 451 8648878945 E W →
        fits 8648878945 (E \ W) {3, 11, 41} {37} ∨
        fits 8648878945 (E \ W) {2, 3, 11, 41} {5, 13, 17} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.predecessor {3, 11, 41} {37} h1 OddOrder13.no_support_3900644404195_128
  · exact hw.predecessor {2, 3, 11, 41} {5, 13, 17} h2 OddOrder13.no_support_3900644404195_129

#print axioms no_index_one_3900644404195

theorem no_index_one_5245694198745 :
    ∀ {f : Pell.Solution₁ (5245694198745 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({29} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 5245694198745 f.y {29} → False := by
  let p : Fin 11 → ℕ := ![3,5,7,11,13,17,19,23,31,37,41]
  let Q : Finset ℕ := {29}
  let E : Finset ℕ := {2, 29}
  let z : Fin 11 → Bool := ![true,false,false,true,false,false,false,true,true,false,false]
  let B : Matrix (Fin 11) ((↥Q ⊕ Fin 11) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,1,0,1,0,0],![1,1,1,0,1,1,0,0,1,0,0],![1,1,1,1,0,0,1,0,0,0,0],![1,0,1,0,0,1,1,1,1,0,0],![1,1,0,1,0,0,0,0,1,1,0],![1,0,0,1,0,1,1,0,0,0,0],![0,0,1,1,1,1,0,1,1,0,0],![0,1,0,1,1,1,1,0,0,0,0],![1,1,1,0,0,1,1,0,0,1,0],![0,0,0,1,1,1,0,1,1,1,0]] : Fin 11 → Fin 11 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 29 then (![0,0,0,0,0,0,0,0,0,0,0] : Fin 11 → F2) i else 0
    | Sum.inr _ => (![1,0,0,1,0,0,0,1,1,0,0] : Fin 11 → F2) i
  have hprod : primeProd univ p = 5245694198745 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 222945905 23529
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 222945905 23529 E W →
        fits 222945905 W {3, 11, 23, 29, 31} {5, 13, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.successor {3, 11, 23, 29, 31} {5, 13, 37, 41} h1 OddOrder13.no_support_5245694198745_90

#print axioms no_index_one_5245694198745

theorem no_index_one_7244053893505 :
    ∀ {f : Pell.Solution₁ (7244053893505 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3, 7} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 7244053893505 f.y {3, 7} → False := by
  let p : Fin 10 → ℕ := ![5,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3, 7}
  let E : Finset ℕ := {2, 3, 7}
  let z : Fin 10 → Bool := ![true,false,true,true,true,true,true,true,true,false]
  let B : Matrix (Fin 10) ((↥Q ⊕ Fin 10) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,0,0,0,0,0,0,0,0],![1,0,1,1,1,1,1,1,1,0],![1,1,1,0,0,1,0,0,1,0],![0,0,1,0,0,0,1,0,0,0],![1,0,1,1,1,1,1,0,0,0],![0,1,1,0,0,0,0,1,0,0],![1,1,0,0,1,1,0,1,0,0],![1,1,1,1,0,0,1,1,1,0],![0,0,1,0,0,1,1,1,1,0],![1,1,1,1,0,1,0,1,1,0]] : Fin 10 → Fin 10 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else if q.1 = 7 then (![0,0,0,0,0,0,0,0,0,0] : Fin 10 → F2) i else 0
    | Sum.inr _ => (![1,0,1,1,1,1,1,1,1,0] : Fin 10 → F2) i
  have hprod : primeProd univ p = 7244053893505 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 0 B z 451 16062203755
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 451 16062203755 E W →
        fits 16062203755 (E \ W) {3, 11, 41} {37} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1
  exact hw.predecessor {3, 11, 41} {37} h1 OddOrder13.no_support_7244053893505_134

#print axioms no_index_one_7244053893505

theorem no_index_one_23403866425170 :
    ∀ {f : Pell.Solution₁ (23403866425170 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({13} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 23403866425170 f.y {13} → False := by
  let p : Fin 12 → ℕ := ![2,3,5,7,11,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {13}
  let E : Finset ℕ := {13}
  let z : Fin 12 → Bool := ![false,false,true,true,false,false,true,true,false,true,false,false]
  let B : Matrix (Fin 12) ((↥Q ⊕ Fin 12) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,0,1,1,0,1,0,0,0,0,0,1],![0,1,1,0,1,1,0,1,0,0,0,1],![0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,1,0,1,0,1,0,1,0,1],![0,1,0,0,0,0,1,0,1,1,0,1],![0,0,1,1,1,0,0,0,1,1,0,0],![0,0,1,1,1,0,1,0,1,1,0,1],![0,0,1,0,0,1,1,1,1,0,0,0],![0,1,1,1,1,0,0,0,1,0,0,1],![0,1,1,1,1,0,1,1,0,1,0,0],![0,0,1,1,0,0,1,1,0,0,0,1],![0,1,0,1,0,0,0,1,0,0,0,1]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 13 then (![0,1,0,1,1,1,0,1,0,0,0,1] : Fin 12 → F2) i else 0
    | Sum.inr _ => (![0,0,1,1,0,0,1,1,0,1,0,0] : Fin 12 → F2) i
  have hprod : primeProd univ p = 23403866425170 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 2 B z 49360146 474145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 49360146 474145 E W →
        fits 49360146 W {5, 7, 13, 19, 23, 31} {17, 37, 41} ∨
        fits 49360146 W {5, 7, 19, 23, 31} {17, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.successor {5, 7, 13, 19, 23, 31} {17, 37, 41} h1 OddOrder13.no_support_23403866425170_130
  · exact hw.successor {5, 7, 19, 23, 31} {17, 37, 41} h2 OddOrder13.no_support_23403866425170_131

#print axioms no_index_one_23403866425170

theorem no_index_one_101416754509070 :
    ∀ {f : Pell.Solution₁ (101416754509070 : ℤ)}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({3} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth 101416754509070 f.y {3} → False := by
  let p : Fin 12 → ℕ := ![2,5,7,11,13,17,19,23,29,31,37,41]
  let Q : Finset ℕ := {3}
  let E : Finset ℕ := {3}
  let z : Fin 12 → Bool := ![false,true,true,false,false,false,true,true,false,true,false,false]
  let B : Matrix (Fin 12) ((↥Q ⊕ Fin 12) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => (![![0,1,0,0,1,0,0,1,1,0,0,1],![0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,1,1,1,1,1,0,1,0,0],![0,0,1,0,1,1,1,1,0,0,0,0],![0,0,1,0,0,0,1,0,0,1,1,1],![0,0,0,0,1,1,1,1,1,1,1,1],![0,0,0,0,0,1,0,1,1,1,1,0],![0,0,0,1,1,0,0,0,0,1,0,0],![0,1,0,1,1,0,0,0,0,0,1,1],![0,0,1,0,0,0,0,1,1,0,1,0],![0,1,1,0,0,0,1,1,0,0,0,1],![0,1,1,1,0,1,1,0,1,0,0,0]] : Fin 12 → Fin 12 → F2) i j
    | Sum.inl (Sum.inl q) => if q.1 = 3 then (![0,0,0,0,0,0,0,0,0,0,0,0] : Fin 12 → F2) i else 0
    | Sum.inr _ => (![0,1,1,0,0,0,1,1,0,1,0,0] : Fin 12 → F2) i
  have hprod : primeProd univ p = 101416754509070 := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E 1 B z 213893966 474145
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable 213893966 474145 E W →
        fits 213893966 W {3, 5, 7, 19, 23, 31} {17, 37, 41} ∨
        fits 213893966 W {5, 7, 19, 23, 31} {17, 37, 41} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with h1 | h2
  · exact hw.successor {3, 5, 7, 19, 23, 31} {17, 37, 41} h1 OddOrder13.no_support_101416754509070_137
  · exact hw.successor {5, 7, 19, 23, 31} {17, 37, 41} h2 OddOrder13.no_support_101416754509070_138

#print axioms no_index_one_101416754509070
end PrimeComplete.Track2.Coverage.Order13
