module

public import PrimeComplete.Track2.CarmichaelPell
public import PrimeComplete.Track2.BranchExclusion
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.SmoothNumbers

@[expose] public section

/-!
# Lehmer's 1964 Theorem 1, in its even-parameter normalization

D. H. Lehmer, "On a problem of Størmer", Illinois J. Math. 8 (1964),
57–79, Theorem 1, DOI 10.1215/ijm/1256067456.

The classical parameter is 2Δ, where Δ is squarefree and Δ ≠ 2.
Every positive solution has odd first coordinate, so the specialized
Carmichael theorem applies to the actual fundamental unit. The sharper
index bound below has no exceptional indices greater than one in this
odd-x family. This is a formalization of classical mathematics, not a
claim of discovery of Lehmer's theorem.
-/

namespace PrimeComplete.Track2

/-- An even Pell parameter forces an odd first coordinate. -/
theorem even_parameter_odd_x (δ : ℕ) (f : Pell.Solution₁ (2 * (δ : ℤ))) :
    Odd f.x :=
  odd_x_of_mod_four_ne_three f (by omega)

/-- Index bound in Lehmer's parameter convention, including index one. -/
theorem lehmer_even_parameter_index_bound (δ : ℕ)
    (f : Pell.Solution₁ (2 * (δ : ℤ))) (hx : 1 < f.x) (hy : 0 < f.y)
    (P n : ℕ) (hP : 2 ≤ P) (hn : 0 < n) (S : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth (2 * (δ : ℤ)) (f^n).y S)
    (hS : ∀ q ∈ S, q ≤ P) :
    n ≤ (P+1)/2 := by
  by_cases h : n = 1
  · omega
  · exact lehmer_index_bound f hx hy (even_parameter_odd_x δ f) n
      (by omega) P S hs hS

/-- A divisor of a smooth number is smooth; the natural square factor
in the normalized Pell representation can be taken from m(m+1)/2. -/
theorem lehmer_parameter_decomposition (S : Finset ℕ) (m : ℕ)
    (hm : m ∈ Nat.factoredNumbers S)
    (hm1 : m+1 ∈ Nat.factoredNumbers S) :
    ∃ δ b : ℕ, 0 < δ ∧ 0 < b ∧ Squarefree δ ∧
      m*(m+1) = 2*δ*b^2 ∧ δ ∈ Nat.factoredNumbers S ∧
      2*b ∈ Nat.factoredNumbers S := by
  have hmp : 0 < m := Nat.pos_of_ne_zero hm.1
  have hp : 0 < m*(m+1) := Nat.mul_pos hmp (by omega)
  obtain ⟨a,ha⟩ := Nat.two_dvd_mul_add_one m
  have ha0 : 0 < a := by omega
  obtain ⟨δ,b,hδ,hb,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos ha0
  have heq : m*(m+1) = 2*δ*b^2 := by
    rw [ha, ← he]
    ring
  have hs := Nat.mul_mem_factoredNumbers hm hm1
  have hδdvd : δ ∣ m*(m+1) := ⟨2*b^2, by rw [heq]; ring⟩
  have hbdvd : 2*b ∣ m*(m+1) := ⟨δ*b, by rw [heq]; ring⟩
  exact ⟨δ,b,hδ,hb,hsq,heq,Nat.mem_factoredNumbers_of_dvd hs hδdvd,
    Nat.mem_factoredNumbers_of_dvd hs hbdvd⟩

/-- The forward direction of Lehmer's theorem with the actual Mathlib
fundamental solution, the classical squarefree parameter Δ, and the
sharper index bound floor((P+1)/2). -/
theorem lehmer_smooth_neighbors_forward (S : Finset ℕ) (P m : ℕ)
    (h2 : 2 ∈ S) (hP : ∀ q ∈ S, q ≤ P)
    (hm : m ∈ Nat.factoredNumbers S)
    (hm1 : m+1 ∈ Nat.factoredNumbers S) :
    ∃ δ : ℕ, Squarefree δ ∧ δ ≠ 2 ∧ δ ∈ Nat.factoredNumbers S ∧
      ∃ f : Pell.Solution₁ (2*(δ : ℤ)), Pell.IsFundamental f ∧
        ∃ n : ℕ, 0 < n ∧ n ≤ (P+1)/2 ∧
          (f^n).x = 2*(m : ℤ)+1 ∧ (f^n).y.natAbs ∈ Nat.factoredNumbers S := by
  obtain ⟨δ,b,hδ,hb,hsq,heq,hδs,hbs⟩ := lehmer_parameter_decomposition S m hm hm1
  have heqZ : (m : ℤ)*((m : ℤ)+1) = 2*(δ : ℤ)*(b : ℤ)^2 := by exact_mod_cast heq
  let u : Pell.Solution₁ (2*(δ : ℤ)) :=
    Pell.Solution₁.mk (2*(m : ℤ)+1) (2*(b : ℤ)) (by nlinarith only [heqZ])
  have hux : u.x = 2*(m : ℤ)+1 := rfl
  have huy : u.y = 2*(b : ℤ) := rfl
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.1
  have hux1 : 1 < u.x := by rw [hux]; omega
  have huyp : 0 < u.y := by rw [huy]; omega
  have hDpos := Pell.Solution₁.d_pos_of_one_lt_x hux1
  have hDnon := Pell.Solution₁.d_nonsquare_of_one_lt_x hux1
  have hδne : δ ≠ 2 := by
    intro he
    apply hDnon
    exact ⟨(2 : ℤ), by norm_num [he]⟩
  have hus : u.y.natAbs ∈ Nat.factoredNumbers S := by
    rw [huy, show (2 : ℤ)*(b : ℤ) = ((2*b : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
    exact hbs
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hDpos hDnon
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg (by omega : 0 < u.x) huyp.le
  have hnpos : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    rw [hn,h0] at huyp
    simpa using huyp
  have hys : (f^n).y.natAbs ∈ Nat.factoredNumbers S := by rwa [hn] at hus
  have hs : IndexBounds.OddExternalSmooth (2*(δ : ℤ)) (f^n).y S := by
    intro q hq _ _ hqy
    exact (Nat.mem_factoredNumbers'.mp hys) q hq (Int.natCast_dvd.mp hqy)
  have hnle := lehmer_even_parameter_index_bound δ f hf.1 hf.2.1 P n
    (hP 2 h2) hnpos S hs hP
  exact ⟨δ,hsq,hδne,hδs,f,hf,n,hnpos,hnle,hn ▸ hux,hys⟩

/-- Conversely a positive Pell power in the normalized parameter with
smooth Δ and smooth y yields a smooth consecutive pair. -/
theorem lehmer_smooth_neighbors_backward (S : Finset ℕ) (m δ n : ℕ)
    (h2 : 2 ∈ S) (hδ : δ ∈ Nat.factoredNumbers S)
    (f : Pell.Solution₁ (2*(δ : ℤ))) (hf : Pell.IsFundamental f)
    (hn : 0 < n) (hx : (f^n).x = 2*(m : ℤ)+1)
    (hy : (f^n).y.natAbs ∈ Nat.factoredNumbers S) :
    m ∈ Nat.factoredNumbers S ∧ m+1 ∈ Nat.factoredNumbers S := by
  have hpos := positive_pell_power f hf.1 hf.2.1 n hn
  have hycast : ((f^n).y.natAbs : ℤ) = (f^n).y := Int.natAbs_of_nonneg hpos.2.le
  have hnumZ : 4*(m : ℤ)*((m : ℤ)+1) =
      2*(δ : ℤ)*((f^n).y.natAbs : ℤ)^2 := by
    rw [hycast]
    have he := (f^n).prop
    rw [hx] at he
    nlinarith only [he]
  have hnum : 4*m*(m+1) = 2*δ*(f^n).y.natAbs^2 := by exact_mod_cast hnumZ
  have h2s : 2 ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers'.mpr
    intro q hq hqd
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqd
    simpa [he] using h2
  have hysq : (f^n).y.natAbs^2 ∈ Nat.factoredNumbers S := by
    simpa [pow_two] using Nat.mul_mem_factoredNumbers hy hy
  have hs := Nat.mul_mem_factoredNumbers (Nat.mul_mem_factoredNumbers h2s hδ) hysq
  have hm : m ∣ 2*δ*(f^n).y.natAbs^2 := ⟨4*(m+1),by rw [← hnum]; ring⟩
  have hm1 : m+1 ∣ 2*δ*(f^n).y.natAbs^2 := ⟨4*m,by rw [← hnum]; ring⟩
  exact ⟨Nat.mem_factoredNumbers_of_dvd hs hm,Nat.mem_factoredNumbers_of_dvd hs hm1⟩

/-- Classical Lehmer Theorem 1, with a sharpened index cutoff in the
even-parameter family and arbitrary finite allowed prime support.
The bound P may be chosen as the largest allowed prime. -/
theorem lehmer_smooth_neighbors_iff (S : Finset ℕ) (P m : ℕ)
    (h2 : 2 ∈ S) (hP : ∀ q ∈ S, q ≤ P) :
    (m ∈ Nat.factoredNumbers S ∧ m+1 ∈ Nat.factoredNumbers S) ↔
    ∃ δ : ℕ, Squarefree δ ∧ δ ≠ 2 ∧ δ ∈ Nat.factoredNumbers S ∧
      ∃ f : Pell.Solution₁ (2*(δ : ℤ)), Pell.IsFundamental f ∧
        ∃ n : ℕ, 0 < n ∧ n ≤ (P+1)/2 ∧
          (f^n).x = 2*(m : ℤ)+1 ∧ (f^n).y.natAbs ∈ Nat.factoredNumbers S := by
  constructor
  · rintro ⟨hm,hm1⟩
    exact lehmer_smooth_neighbors_forward S P m h2 hP hm hm1
  · rintro ⟨δ,_,_,hδ,f,hf,n,hn,_,hx,hy⟩
    exact lehmer_smooth_neighbors_backward S m δ n h2 hδ f hf hn hx hy

#print axioms even_parameter_odd_x
#print axioms lehmer_even_parameter_index_bound
#print axioms lehmer_parameter_decomposition
#print axioms lehmer_smooth_neighbors_forward
#print axioms lehmer_smooth_neighbors_backward
#print axioms lehmer_smooth_neighbors_iff

/-- The finite candidate index set is constructed without evaluating a
fundamental unit. Q should be the odd external allowed-prime set. -/
def normalizedCapacityIndices (δ : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  insert 1 (Q.biUnion fun q => (normOneOrder (2*(δ : ℤ)) q / 2).divisors)

/-- In the normalized even parameter, smoothness alone gives the
finite union of local divisor lists, the divisor count, and matching. -/
theorem normalized_smooth_index_filters (δ : ℕ)
    (f : Pell.Solution₁ (2*(δ : ℤ))) (hx : 1 < f.x) (hy : 0 < f.y)
    (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth (2*(δ : ℤ)) (f^n).y Q) :
    n ∈ normalizedCapacityIndices δ Q ∧
      n.divisors.card-1 ≤ Q.card ∧
      (∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
        ∀ d, d.1 ∣ normOneOrder (2*(δ : ℤ)) (g d).1 / 2) := by
  have ho := even_parameter_odd_x δ f
  refine ⟨?_, unconditional_divisor_count_bound f hx hy ho n hn.ne' Q hs,
    unconditional_divisor_capacity_matching f hx hy ho n Q hs⟩
  by_cases he : n = 1
  · simp [he, normalizedCapacityIndices]
  · obtain ⟨q,hq⟩ := unramified_primitive_every_index f hx hy ho n (by omega)
    have hqQ := hs q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
    have hqge := hq.2.1.two_le
    have hqne : q ≠ 2 := hq.2.2.1
    have hq3 : 3 ≤ q := by omega
    have hcap : 0 < normOneOrder (2*(δ : ℤ)) q / 2 := by
      unfold normOneOrder
      rcases jacobiSym.trichotomy (2*(δ : ℤ)) q with h | h | h <;>
        rw [h] <;> omega
    have hd := primitive_rank_dvd_half_order f hq
    exact Finset.mem_insert.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨q,hqQ,Nat.mem_divisors.mpr ⟨hd,hcap.ne'⟩⟩))

/-- The exact, elementary smooth-triple equivalence for square-successor
pairs. This statement makes no reference to any Pell normalization. -/
theorem smooth_square_successor_iff_triple (S : Finset ℕ) (t : ℕ)
    (ht : 1 < t) :
    (t^2-1 ∈ Nat.factoredNumbers S ∧ t^2 ∈ Nat.factoredNumbers S) ↔
      (t-1 ∈ Nat.factoredNumbers S ∧ t ∈ Nat.factoredNumbers S ∧
        t+1 ∈ Nat.factoredNumbers S) := by
  have hh : t^2 = (t-1)*(t+1)+1 := by
    have he : t = (t-1)+1 := by omega
    have hplus : t+1 = (t-1)+2 := by omega
    conv_lhs => rw [he]
    rw [hplus]
    ring
  have hfact : t^2-1 = (t-1)*(t+1) := by omega
  constructor
  · rintro ⟨hm,hm1⟩
    refine ⟨Nat.mem_factoredNumbers_of_dvd hm ⟨t+1,hfact⟩,
      Nat.mem_factoredNumbers_of_dvd hm1 ⟨t,by ring⟩,
      Nat.mem_factoredNumbers_of_dvd hm ⟨t-1,by rw [hfact]; ring⟩⟩
  · rintro ⟨ha,hb,hc⟩
    rw [hfact]
    exact ⟨Nat.mul_mem_factoredNumbers ha hc,by
      simpa [pow_two] using Nat.mul_mem_factoredNumbers hb hb⟩

/-- The doubling identity in the original Pell parameter. -/
theorem pell_x_at_double_index {D : ℤ} (f : Pell.Solution₁ D) (k : ℕ) :
    (f^(2*k)).x = 2*(f^k).x^2-1 := by
  rw [Nat.mul_comm 2 k,pow_mul,pow_two,Pell.Solution₁.x_mul]
  have h := (f^k).prop
  nlinarith only [h]

/-- Squarefree parts of nonzero squares times squarefree numbers are
unique (parity of prime valuations). -/
private theorem squarefree_part_eq_aux {a b u v : ℕ}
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

/-- A smooth-neighbor Pell representation in its original squarefree
parameter has even index iff its successor is a square. No smoothness
assumption is necessary. The squarefree hypothesis matters: the parity
of the index need not be preserved under Lehmer's even-parameter
renormalization. -/
theorem squarefree_pell_even_index_iff_square_successor (d m n : ℕ)
    (hsf : Squarefree d) (f : Pell.Solution₁ (d : ℤ))
    (hf : Pell.IsFundamental f) (hn : 0 < n) (hx : (f^n).x = 2*(m : ℤ)+1) :
    Even n ↔ IsSquare (m+1) := by
  have hp := positive_pell_power f hf.1 hf.2.1 n hn
  constructor
  · rintro ⟨k,hk⟩
    have hnk : n = 2*k := by omega
    have hkpos : 0 < k := by omega
    have hkP := positive_pell_power f hf.1 hf.2.1 k hkpos
    have hdoub := pell_x_at_double_index f k
    rw [← hnk] at hdoub
    have hcast : ((f^k).x.natAbs : ℤ) = (f^k).x :=
      Int.natAbs_of_nonneg (by omega : 0 ≤ (f^k).x)
    refine ⟨(f^k).x.natAbs, ?_⟩
    have hi : (m : ℤ)+1 = ((f^k).x.natAbs : ℤ)*((f^k).x.natAbs : ℤ) := by
      rw [hcast]
      nlinarith only [hdoub,hx]
    exact_mod_cast hi
  · rintro ⟨t,ht⟩
    have hmpos : 0 < m := by omega
    have htpos : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at ht)
    have htI : (m : ℤ)+1 = (t : ℤ)*(t : ℤ) := by exact_mod_cast ht
    have h4 : ¬ (4 : ℤ) ∣ (d : ℤ) := by
      intro hd
      have hd' : (4 : ℕ) ∣ d := by exact_mod_cast hd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two) (by simpa using hd')
    have hodd : Odd (f^n).x := ⟨(m : ℤ), hx⟩
    obtain ⟨z,hz⟩ := even_y_of_odd_x_of_not_four_dvd (f^n) h4 hodd
    have hzp : 0 < z := by omega
    have hzc : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hzp.le
    have hzn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzp.ne'
    have hmul : m*(m+1) = d*z.natAbs^2 := by
      have he := (f^n).prop
      rw [hx,hz] at he
      have hi : (m : ℤ)*((m : ℤ)+1) = (d : ℤ)*(z.natAbs : ℤ)^2 := by
        rw [hzc]
        nlinarith only [he]
      exact_mod_cast hi
    obtain ⟨a,b,ha,hb,hmu,hasf⟩ := Nat.sq_mul_squarefree_of_pos hmpos
    have hprod : (b*t)^2*a = z.natAbs^2*d := by
      calc
        (b*t)^2*a = (b^2*a)*(t*t) := by ring
        _ = m*(m+1) := by rw [hmu, ← ht]
        _ = z.natAbs^2*d := by rw [hmul, mul_comm d]
    have had := squarefree_part_eq_aux hasf hsf (mul_ne_zero hb.ne' htpos.ne') hzn hprod
    have hmuD : b^2*d = m := by rwa [had] at hmu
    have hmuI : (b : ℤ)^2*(d : ℤ) = (m : ℤ) := by exact_mod_cast hmuD
    let u : Pell.Solution₁ (d : ℤ) :=
      Pell.Solution₁.mk (t : ℤ) (b : ℤ) (by nlinarith only [hmuI,htI])
    have hux : u.x = (t : ℤ) := rfl
    have huy : u.y = (b : ℤ) := rfl
    have huxp : 0 < u.x := by rw [hux]; omega
    have huyp : 0 < u.y := by rw [huy]; omega
    obtain ⟨k,hk⟩ := hf.eq_pow_of_nonneg huxp huyp.le
    have hkpos : 0 < k := by
      by_contra! h
      have h0 : k = 0 := by omega
      rw [hk,h0] at huyp
      simpa using huyp
    have hxk : (f^k).x = (t : ℤ) := by rwa [hk] at hux
    have hxx : (f^n).x = (f^(2*k)).x := by
      rw [hx,pell_x_at_double_index,hxk]
      nlinarith only [htI]
    have hp2 := positive_pell_power f hf.1 hf.2.1 (2*k) (by omega)
    have hysq : (d : ℤ)*(f^n).y^2 = (d : ℤ)*(f^(2*k)).y^2 := by
      rw [(f^n).prop_y,(f^(2*k)).prop_y,hxx]
    have hyy : (f^n).y = (f^(2*k)).y :=
      (sq_eq_sq₀ hp.2.le hp2.2.le).mp (Int.eq_of_mul_eq_mul_left hf.d_pos.ne' hysq)
    have hi : (n : ℤ) = ((2*k : ℕ) : ℤ) :=
      hf.y_strictMono.injective (by simpa only [zpow_natCast] using hyy)
    exact ⟨k, by omega⟩

#print axioms normalized_smooth_index_filters
#print axioms smooth_square_successor_iff_triple
#print axioms pell_x_at_double_index
#print axioms squarefree_pell_even_index_iff_square_successor



/-! ## Coverage-aware finite index lists in the squarefree parameter

Unlike the normalized smoothness-only theorem, the character matrix
uses the squarefree parameter and full complement coverage. The
odd-fundamental hypothesis may be discharged by the mod-four test.
-/

section CoverageFilters

open Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A trivial filtered character kernel and complete complement
coverage force a power of two in the index. Smoothness independently
restricts that same index to the finite union of local divisor lists
and requires divisor matching. No fundamental-unit evaluation is
needed to construct any of these necessary tests. -/
theorem coverage_filtered_index_necessary
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) (n : ℕ) (hn : 0 < n)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y)
    (hs : IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q) :
    2^s ∣ n ∧
      n ∈ insert 1 (Q.biUnion fun q => (normOneOrder (primeProd univ p) q / 2).divisors) ∧
      n.divisors.card-1 ≤ Q.card ∧
      (∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
        ∀ d, d.1 ∣ normOneOrder (primeProd univ p) (g d).1 / 2) := by
  obtain ⟨q, hq, _, _, _, hforced⟩ :=
    exists_forced_prime_of_odd_fundamental p Q s hp hinj hQ hdisj hker hf ho
  refine ⟨hforced n (hc q hq), ?_,
    unconditional_divisor_count_bound f hf.1 hf.2.1 ho n hn.ne' Q hs,
    unconditional_divisor_capacity_matching f hf.1 hf.2.1 ho n Q hs⟩
  by_cases he : n = 1
  · simp [he]
  · obtain ⟨t,ht⟩ := unramified_primitive_every_index f hf.1 hf.2.1 ho n (by omega)
    have htQ := hs t ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1
    have htge := ht.2.1.two_le
    have htne : t ≠ 2 := ht.2.2.1
    have ht3 : 3 ≤ t := by omega
    have hcap : 0 < normOneOrder (primeProd univ p) t / 2 := by
      unfold normOneOrder
      rcases jacobiSym.trichotomy (primeProd univ p) t with h | h | h <;>
        rw [h] <;> omega
    have hd := primitive_rank_dvd_half_order f ht
    exact Finset.mem_insert.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨t,htQ,Nat.mem_divisors.mpr ⟨hd,hcap.ne'⟩⟩))

/-- All-index exclusion by an empty coverage-aware finite candidate
list. The hypothesis must certify every element of that finite list,
not just a count of candidates produced by an external program. -/
theorem no_prime_complete_branch_of_empty_covered_indices
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x)
    (hempty : ∀ n ∈ insert 1 (Q.biUnion fun q => (normOneOrder (primeProd univ p) q / 2).divisors),
      0 < n → 2^s ∣ n → n.divisors.card-1 ≤ Q.card →
      ¬ (∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
        ∀ d, d.1 ∣ normOneOrder (primeProd univ p) (g d).1 / 2)) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  rintro ⟨n,hn,hc,hs⟩
  obtain ⟨hd,hm,hcount,hmatch⟩ :=
    coverage_filtered_index_necessary p Q s hp hinj hQ hdisj hker hf ho n hn hc hs
  exact hempty n hm hn hd hcount hmatch

#print axioms coverage_filtered_index_necessary
#print axioms no_prime_complete_branch_of_empty_covered_indices

end CoverageFilters


/-! ## Character-signature-conditioned matching -/

section SignatureFilters

open Finset
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An external prime can be primitive at d only if d divides its
capacity. At an even capacity, the split signature specifies exactly
whether d also divides half that capacity. -/
def signatureEligible (p : ι → ℕ) (w : ι → F2) (d q : ℕ) : Prop :=
  d ∣ normOneOrder (primeProd univ p) q / 2 ∧
    (2 ∣ normOneOrder (primeProd univ p) q / 2 →
      (d ∣ (normOneOrder (primeProd univ p) q / 2) / 2 ↔
        (∑ j, charBit q (p j : ℤ) * w j) = 0))

/-- Smoothness supplies an injection of nontrivial divisors to their
actual primitive primes. The same nonzero internal-kernel vector
constrains every edge of that injection and every covered prime. -/
theorem signature_conditioned_index_necessary
    (p : ι → ℕ) (Q : Finset ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hQ2 : ∀ q ∈ Q, q ≠ 2)
    (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) (n : ℕ) (hn : 0 < n)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y)
    (hs : IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q) :
    ∃ w : ι → F2, w ≠ 0 ∧
      (∀ i, (∑ j, internalEntry p i j * w j) = 0) ∧
      (∀ q ∈ Q, ∀ s : ℕ, 2^(s+1) ∣ normOneOrder (primeProd univ p) q →
        (∑ j, charBit q (p j : ℤ) * w j) ≠ 0 → 2^s ∣ n) ∧
      (∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
        ∀ d, signatureEligible p w d.1 (g d).1) := by
  obtain ⟨w,hw,hi,hsig⟩ := fundamental_split_signature_data p hp hinj hf ho
  have hprimitive : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q := by
    intro d hd
    have hmem := Finset.mem_erase.mp hd
    have hpos := Nat.pos_of_mem_divisors hmem.2
    exact unramified_primitive_every_index f hf.1 hf.2.1 ho d (by omega)
  obtain ⟨g,hg,hprim⟩ := IndexBounds.divisor_prime_assignment f n Q hs hprimitive
  refine ⟨w,hw,hi,?_,g,hg,?_⟩
  · intro q hq s hd hb
    exact (hsig q (hQ q hq) (hQ2 q hq) (hdisj q hq)).2 s n hd hb (hc q hq)
  · intro d
    have hq := (g d).2
    have he := (hsig (g d).1 (hQ _ hq) (hQ2 _ hq) (hdisj _ hq)).1
    refine ⟨primitive_rank_dvd_half_order f (hprim d), ?_⟩
    intro hEven
    have hceq : 2*((normOneOrder (primeProd univ p) (g d).1 / 2)/2) =
        normOneOrder (primeProd univ p) (g d).1 / 2 := by omega
    rw [← pell_rank_eq_of_primitive f (hprim d), pellRank,
      orderOf_dvd_iff_pow_eq_one, ← pow_mul, hceq]
    exact he

/-- An all-index exclusion interface: every admissible internal-kernel
signature must fail coverage or injective primitive-divisor matching.
The finite list can be restricted independently by Lehmer's bound. -/
theorem no_prime_complete_branch_of_signature_obstruction
    (p : ι → ℕ) (Q : Finset ℕ) (P : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hQ2 : ∀ q ∈ Q, q ≠ 2)
    (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hP : ∀ q ∈ Q, q ≤ P) (hP2 : 2 ≤ P)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f) (ho : Odd f.x)
    (hno : ∀ n : ℕ, 0 < n → n ≤ (P+1)/2 →
      ∀ w : ι → F2, w ≠ 0 →
      (∀ i, (∑ j, internalEntry p i j * w j) = 0) →
      (∀ q ∈ Q, ∀ s : ℕ, 2^(s+1) ∣ normOneOrder (primeProd univ p) q →
        (∑ j, charBit q (p j : ℤ) * w j) ≠ 0 → 2^s ∣ n) →
      ¬ (∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
        ∀ d, signatureEligible p w d.1 (g d).1)) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  rintro ⟨n,hn,hc,hs⟩
  have hb : n ≤ (P+1)/2 := by
    by_cases he : n = 1
    · omega
    · exact lehmer_index_bound f hf.1 hf.2.1 ho n (by omega) P Q hs hP
  obtain ⟨w,hw,hi,hcover,hmatch⟩ :=
    signature_conditioned_index_necessary p Q hp hinj hQ hQ2 hdisj hf ho n hn hc hs
  exact hno n hn hb w hw hi hcover hmatch

#print axioms signature_conditioned_index_necessary
#print axioms no_prime_complete_branch_of_signature_obstruction

end SignatureFilters

end PrimeComplete.Track2
