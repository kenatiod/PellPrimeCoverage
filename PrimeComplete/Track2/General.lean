module

public import PrimeComplete.Track2.OddIndexCharacters

@[expose] public section

namespace PrimeComplete.PalomarPell
open Finset Track2
open scoped BigOperators

/-- Carmichael specialization. The prime occurs for the first time at n. -/
theorem primitive {D : ℤ} (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x) (n : ℕ) (hn : 1 < n) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ ¬ ((q : ℤ) ∣ D) ∧
      (q : ℤ) ∣ (f^n).y ∧
      ∀ j : ℕ, 0 < j → j < n → ¬ ((q : ℤ) ∣ (f^j).y) := by
  obtain ⟨q, _, hq⟩ := unramified_primitive_every_index f hx hy ho n hn
  exact ⟨q, hq⟩

/-- Lehmer normalization. S contains 2 and P bounds its elements. -/
theorem smooth_neighbors_iff (S : Finset ℕ) (P m : ℕ)
    (h2 : 2 ∈ S) (hP : ∀ q ∈ S, q ≤ P) :
    (m ∈ Nat.factoredNumbers S ∧ m+1 ∈ Nat.factoredNumbers S) ↔
    ∃ δ : ℕ, Squarefree δ ∧ δ ≠ 2 ∧ δ ∈ Nat.factoredNumbers S ∧
      ∃ f : Pell.Solution₁ (2 * (δ : ℤ)), Pell.IsFundamental f ∧
        ∃ n : ℕ, 0 < n ∧ n ≤ (P+1)/2 ∧
          (f^n).x = 2*(m : ℤ)+1 ∧ (f^n).y.natAbs ∈ Nat.factoredNumbers S := by
  exact lehmer_smooth_neighbors_iff S P m h2 hP

/-- Each image is an odd prime outside D whose first positive occurrence is d.
Q may also contain other elements. -/
theorem divisor_matching {D : ℤ} (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
      (q : ℤ) ∣ (f^n).y → q ∈ Q) :
    ∃ g : ↥(n.divisors.erase 1) → ↥Q, Function.Injective g ∧
      ∀ d, (g d).val.Prime ∧ (g d).val ≠ 2 ∧ ¬ (((g d).val : ℤ) ∣ D) ∧
        ((g d).val : ℤ) ∣ (f^d.val).y ∧
        (∀ e : ℕ, 0 < e → e < d.val → ¬ (((g d).val : ℤ) ∣ (f^e).y)) ∧
        d.val ∣ (((g d).val : ℤ) - jacobiSym D (g d).val).toNat / 2 := by
  have hprim : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q := by
    intro d hd
    have hmem := Finset.mem_erase.mp hd
    have hpos := Nat.pos_of_mem_divisors hmem.2
    exact unramified_primitive_every_index f hx hy ho d (by omega)
  obtain ⟨g, hg, hw⟩ := IndexBounds.divisor_prime_assignment f n Q hs hprim
  refine ⟨g, hg, ?_⟩
  intro d
  have hhalf := primitive_rank_dvd_half_order f (hw d)
  obtain ⟨_, hp, h2, hD, hd, hfirst⟩ := hw d
  exact ⟨hp, h2, hD, hd, hfirst, hhalf⟩

theorem divisor_count {D : ℤ} (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
      (q : ℤ) ∣ (f^n).y → q ∈ Q) :
    n.divisors.card - 1 ≤ Q.card := by
  exact unconditional_divisor_count_bound f hx hy ho n hn.ne' Q hs

theorem index_bound {D : ℤ} (f : Pell.Solution₁ D)
    (hx : 1 < f.x) (hy : 0 < f.y) (ho : Odd f.x)
    (n : ℕ) (hn : 1 < n) (P : ℕ) (Q : Finset ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ D) →
      (q : ℤ) ∣ (f^n).y → q ∈ Q) (hP : ∀ q ∈ Q, q ≤ P) :
    n ≤ (P+1)/2 := by
  exact lehmer_index_bound f hx hy ho n hn P Q hs hP

/-- A positive rank characterized by its multiples, including index zero. -/
theorem rank_of_apparition {D : ℤ} (f : Pell.Solution₁ D)
    (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hD : ¬ ((q : ℤ) ∣ D)) :
    ∃ r : ℕ, 0 < r ∧ r ∣ ((q : ℤ) - jacobiSym D q).toNat / 2 ∧
      ∀ n : ℕ, (q : ℤ) ∣ (f^n).y ↔ r ∣ n := by
  letI : Fact q.Prime := ⟨hp⟩
  have hr := pell_rank_dvd_half_order q h2 hD f
  refine ⟨pellRank f q, Nat.pos_of_dvd_of_pos hr ?_, hr, pell_y_dvd_iff_rank_dvd q h2 f⟩
  have hq := hp.two_le
  unfold normOneOrder
  rcases jacobiSym.trichotomy D q with e | e | e <;> rw [e] <;> omega

/-- In the quadratic algebra with generator squared equal to ab,
the half-order power has scalar coordinate (b/q) and second coordinate zero. -/
theorem half_order (a b u v : ℤ) (h : a*u^2 + 1 = b*v^2)
    (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2)
    (hd : jacobiSym (a*b) q ≠ 0) (hb : jacobiSym b q ≠ 0) :
    (⟨((b*v^2 + a*u^2 : ℤ) : ZMod q), ((2*u*v : ℤ) : ZMod q)⟩ :
      QuadraticAlgebra (ZMod q) ((a*b : ℤ) : ZMod q) 0) ^
        (((q : ℤ) - jacobiSym (a*b) q).toNat / 2) =
      ⟨(jacobiSym b q : ZMod q), 0⟩ := by
  letI : Fact q.Prime := ⟨hp⟩
  rcases (jacobiSym.trichotomy b q).resolve_left hb with hpos | hneg
  · rw [hpos, Int.cast_one]
    exact reducedSplitUnit_half_order_residue q h2 h hd hpos
  · rw [hneg, Int.cast_neg, Int.cast_one]
    have he := reducedSplitUnit_half_order q h2 h hd hneg
    refine he.trans ?_
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Every power of two dividing half the norm-one order divides a covered
index when the successor character is negative. -/
theorem two_adic_index (a b u v : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*u^2 + 1 = b*v^2) (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2)
    (hd : jacobiSym (a*b) q ≠ 0) (hs : jacobiSym b q = -1)
    (f : Pell.Solution₁ (a*b)) (hx : 0 < f.x) (hy : f.y = 2*u*v)
    (s n : ℕ) (hpow : 2^(s+1) ∣ ((q : ℤ) - jacobiSym (a*b) q).toNat)
    (hc : (q : ℤ) ∣ (f^n).y) : 2^s ∣ n := by
  letI : Fact q.Prime := ⟨hp⟩
  exact forced_two_power_of_pell_split q h2 (a := a) (b := b) (u := u) (v := v) rfl ha hb h hd hs f hx hy s n hpow hc

/-- Both parity implications apply to the original base unit. -/
theorem parity {D : ℤ} (f : Pell.Solution₁ D) (n : ℕ) :
    (Odd n → Odd (f^n).x → Odd f.x) ∧
    (∀ m : ℤ, Even f.x → (f^n).x = 2*m+1 →
      ∃ k : ℕ, n = 2*k ∧ m+1 = (f^k).x ^ 2) := by
  exact ⟨fun hn hx => odd_x_of_odd_pell_index f hn hx,
    fun m he hx => even_x_pair_square_successor f he hx⟩

theorem even_index_iff_square (d m n : ℕ) (hsf : Squarefree d)
    (f : Pell.Solution₁ (d : ℤ)) (hf : Pell.IsFundamental f)
    (hn : 0 < n) (hx : (f^n).x = 2*(m : ℤ)+1) :
    Even n ↔ IsSquare (m+1) := by
  exact squarefree_pell_even_index_iff_square_successor d m n hsf f hf hn hx

theorem smooth_triple_iff (S : Finset ℕ) (t : ℕ) (ht : 1 < t) :
    (t^2-1 ∈ Nat.factoredNumbers S ∧ t^2 ∈ Nat.factoredNumbers S) ↔
    (t-1 ∈ Nat.factoredNumbers S ∧ t ∈ Nat.factoredNumbers S ∧
      t+1 ∈ Nat.factoredNumbers S) := by
  exact smooth_square_successor_iff_triple S t ht

/-- The same nonzero vector satisfies internal rows and every required
external row whose norm-one order is divisible by four. -/
theorem odd_index_characters {k : ℕ} (p : Fin k → ℕ) (Q : Finset ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hq : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (hd : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (f : Pell.Solution₁ (∏ i, (p i : ℤ))) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) :
    let bit := fun (q : ℕ) (a : ℤ) => if jacobiSym a q = -1 then (1 : ZMod 2) else 0
    ∃ w : Fin k → ZMod 2, w ≠ 0 ∧
      (∀ i, (∑ j, (if p i = 2 then 0 else
        if j = i then bit (p i) (-1) + ∑ l ∈ univ.erase i, bit (p i) (p l : ℤ)
        else bit (p i) (p j : ℤ)) * w j) = 0) ∧
      ∀ q ∈ Q, 4 ∣ ((q : ℤ) - jacobiSym (∏ i, (p i : ℤ)) q).toNat →
        (∑ j, bit q (p j : ℤ) * w j) = 0 := by
  exact odd_index_character_necessary p Q hp hi (fun q h => (hq q h).1)
    (fun q h => (hq q h).2) hd hf hn hx hc

/-- Each side uses its own common exponent vector over all opposite rows. -/
theorem split_characters (a b : ℤ) (u v : ℕ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : a * (u : ℤ)^2 + 1 = b * (v : ℤ)^2)
    (A B TA TB : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hsu : u.primeFactors ⊆ A) (hsv : v.primeFactors ⊆ B)
    (ha : ∀ q ∈ TA, q.Prime ∧ q % 4 = 1 ∧ (q : ℤ) ∣ a * (u : ℤ)^2)
    (hb : ∀ q ∈ TB, q.Prime ∧ q % 4 = 1 ∧ (q : ℤ) ∣ b * (v : ℤ)^2)
    (hda : ∀ q ∈ TA, ∀ p ∈ B, q ≠ p)
    (hdb : ∀ q ∈ TB, ∀ p ∈ A, q ≠ p) :
    let bit := fun (q p : ℕ) => if jacobiSym (p : ℤ) q = -1 then (1 : ZMod 2) else 0
    let target := fun (c : ℤ) (q : ℕ) =>
      if (c : ZMod q) ^ (q / 4) = -1 then (1 : ZMod 2) else 0
    (∀ q ∈ TA, (∑ p ∈ B, bit q p * (v.factorization p : ZMod 2)) = target b q) ∧
    (∀ q ∈ TB, (∑ p ∈ A, bit q p * (u.factorization p : ZMod 2)) = target (-a) q) := by
  exact Simultaneous.split_character_constraints a b u v hu hv h A B TA TB hA hB hsu hsv ha hb hda hdb

/-- Summing selected rows can contradict every exponent assignment. -/
theorem row_obstruction (S T : Finset ℕ) (c : ℤ)
    (hp : ∀ p ∈ S, p.Prime) (hq : ∀ q ∈ T, q.Prime ∧ q % 4 = 1)
    (hd : ∀ q ∈ T, ∀ p ∈ S, q ≠ p)
    (hz : ∀ p ∈ S, (∑ q ∈ T, if jacobiSym (p : ℤ) q = -1 then (1 : ZMod 2) else 0) = 0)
    (ho : (∑ q ∈ T, if (c : ZMod q) ^ (q / 4) = -1 then (1 : ZMod 2) else 0) = 1)
    (v : ℕ) (hv : v ≠ 0) (hs : v.primeFactors ⊆ S)
    (hc : ∀ q ∈ T, (q : ℤ) ∣ c * (v : ℤ)^2 - 1) : False := by
  refine Simultaneous.no_solution_of_row_sum S T c hp hq hd hz ho v v.factorization
    (Simultaneous.supported_product S v hv hs) ?_
  intro q h
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q h)
  push_cast at he ⊢
  exact sub_eq_zero.mp he

end PrimeComplete.PalomarPell
