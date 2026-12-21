module

public import PrimeComplete.Track2.OddIndexCharacters

@[expose] public section

/-! # Assignment coverage at original Pell index one

An augmented left inverse recovers the actual split. The set W of
complement primes on the predecessor side ranges over the whole
powerset, including the place 2 when the parameter is odd.
-/

namespace PrimeComplete.Track2.Coverage
open Finset
open scoped BigOperators Matrix

def allowed : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41}

/-- Test for a square root after moving the sign to the coefficient. -/
def possible (c : ℤ) (q : ℕ) : Prop :=
  ∃ t ∈ Finset.range q, (c : ZMod q) * (t : ZMod q)^2 = 1

def modulus (q : ℕ) := if q = 2 then 4 else q

def viable (a b : ℕ) (E W : Finset ℕ) : Prop :=
  ∀ q ∈ E, if q ∈ W then possible b (modulus q) else possible (-(a : ℤ)) (modulus q)

/-- Every omitted allowed prime and every test prime is on the opposite side. -/
def fits (c : ℕ) (O S T : Finset ℕ) : Prop :=
  (∀ p ∈ allowed, p ∈ S ∨ p ∣ c ∨ p ∈ O) ∧
  (∀ q ∈ T, q ∣ c ∨ q ∈ O)

private theorem residue {q : ℕ} (hq : 0 < q) (c : ℤ) (v : ℕ)
    (h : (q : ℤ) ∣ c * (v : ℤ)^2 - 1) : possible c q := by
  letI : NeZero q := ⟨hq.ne'⟩
  refine ⟨(v : ZMod q).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
  rw [ZMod.natCast_zmod_val]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hz
  exact sub_eq_zero.mp hz

private theorem sq_dvd_of_factor {p n : ℕ} (h : p ∣ n) : p ∣ n^2 := by
  rw [pow_two]
  exact dvd_mul_of_dvd_left h _

private theorem modulus_dvd {q u a : ℕ} (h : q ∣ u) : modulus q ∣ a*u^2 := by
  unfold modulus
  split
  next he =>
    subst q
    exact dvd_mul_of_dvd_right (show 2^2 ∣ u^2 from pow_dvd_pow_of_dvd h 2) _
  next => exact dvd_mul_of_dvd_right (sq_dvd_of_factor h) _

structure Assignment (a b u v : ℕ) (E W : Finset ℕ) : Prop where
  posU : 0 < u
  posV : 0 < v
  split : a*u^2 + 1 = b*v^2
  suppU : u.primeFactors ⊆ allowed
  suppV : v.primeFactors ⊆ allowed
  left : ∀ q ∈ W, q ∣ u
  right : ∀ q ∈ E \ W, q ∣ v

variable {a b u v : ℕ} {E W : Finset ℕ}

theorem Assignment.viable (h : Assignment a b u v E W)
    (hp : ∀ q ∈ E, q.Prime) : Coverage.viable a b E W := by
  intro q hq
  have hpos : 0 < modulus q := by
    have := (hp q hq).pos
    unfold modulus
    split <;> omega
  have hs : (a : ℤ)*u^2 + 1 = (b : ℤ)*v^2 := by exact_mod_cast h.split
  split
  next hw =>
    apply residue hpos _ v
    rw [← hs, add_sub_cancel_right]
    exact_mod_cast (modulus_dvd (a := a) (h.left q hw))
  next hw =>
    apply residue hpos _ u
    rw [show -(a : ℤ) * (u : ℤ)^2 - 1 = -((b : ℤ)*v^2) by rw [← hs]; ring]
    apply dvd_neg.mpr
    exact_mod_cast (modulus_dvd (a := b) (h.right q (mem_sdiff.mpr ⟨hq,hw⟩)))

private theorem side_dvd {q c w : ℕ} {O : Finset ℕ}
    (h : q ∣ c ∨ q ∈ O) (ho : ∀ r ∈ O, r ∣ w) : q ∣ c*w^2 := by
  rcases h with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (sq_dvd_of_factor (ho q h)) _

private theorem separate {x y p : ℕ} (hs : x+1 = y) (hp : p.Prime)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  rw [← hs] at hy
  have h1 := Nat.dvd_sub hy hx
  exact hp.not_dvd_one (by simpa using h1)

theorem Assignment.predecessor (h : Assignment a b u v E W)
    (S T : Finset ℕ) (hf : fits b (E \ W) S T)
    (bad : ∀ w : ℕ, w ≠ 0 → w.primeFactors ⊆ S →
      (∀ q ∈ T, (q : ℤ) ∣ -(a : ℤ) * (w : ℤ)^2 - 1) → False) : False := by
  apply bad u h.posU.ne'
  · intro p hp
    rcases hf.1 p (h.suppU hp) with hm | hm
    · exact hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact False.elim (separate h.split hpr
      (dvd_mul_of_dvd_right (sq_dvd_of_factor hd) _)
      (side_dvd hm h.right))
  · intro q hq
    have hs : (a : ℤ)*u^2 + 1 = (b : ℤ)*v^2 := by exact_mod_cast h.split
    rw [show -(a : ℤ) * (u : ℤ)^2 - 1 = -((b : ℤ)*v^2) by rw [← hs]; ring]
    apply dvd_neg.mpr
    exact_mod_cast (side_dvd (hf.2 q hq) h.right)

theorem Assignment.successor (h : Assignment a b u v E W)
    (S T : Finset ℕ) (hf : fits a W S T)
    (bad : ∀ w : ℕ, w ≠ 0 → w.primeFactors ⊆ S →
      (∀ q ∈ T, (q : ℤ) ∣ (b : ℤ) * (w : ℤ)^2 - 1) → False) : False := by
  apply bad v h.posV.ne'
  · intro p hp
    rcases hf.1 p (h.suppV hp) with hm | hm
    · exact hm
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact False.elim (separate h.split hpr (side_dvd hm h.left)
      (dvd_mul_of_dvd_right (sq_dvd_of_factor hd) _))
  · intro q hq
    have hs : (a : ℤ)*u^2 + 1 = (b : ℤ)*v^2 := by exact_mod_cast h.split
    rw [← hs, add_sub_cancel_right]
    exact_mod_cast (side_dvd (hf.2 q hq) h.left)

section Recovery
variable {m : ℕ}

def augmented (p : Fin m → ℕ) (Q : Finset ℕ) (k : Fin m) :
    Matrix ((↥Q ⊕ Fin m) ⊕ Unit) (Fin m) F2 :=
  fun r j => match r with
    | Sum.inl i => combinedMatrix p Q i j
    | Sum.inr _ => if j = k then 1 else 0

/-- Recover the actual Boolean split from its coordinate in an augmented
matrix. Only the last column of the left inverse can contribute. -/
theorem recover (p : Fin m → ℕ) (Q : Finset ℕ) (k : Fin m)
    (B : Matrix (Fin m) ((↥Q ⊕ Fin m) ⊕ Unit) F2)
    (hl : ∀ i j, (B * augmented p Q k) i j = (1 : Matrix (Fin m) (Fin m) F2) i j)
    (z₀ : Fin m → Bool) (hz : ∀ i, B i (Sum.inr ()) = splitBit (z₀ i))
    (z : Fin m → Bool) (hn : (fun i => splitBit (z i)) ≠ (0 : Fin m → F2))
    (hc : combinedMatrix p Q *ᵥ (fun i => splitBit (z i)) = 0) : z = z₀ := by
  let w := fun i => splitBit (z i)
  have hmat : B * augmented p Q k = 1 := by
    ext i j
    exact hl i j
  have hmul : augmented p Q k *ᵥ w = fun r =>
      if r = Sum.inr () then w k else 0 := by
    funext r
    cases r with
    | inl i =>
      rw [if_neg (by simp)]
      exact congrFun hc i
    | inr u =>
      cases u
      change (∑ j, (if j = k then (1 : F2) else 0) * w j) = _
      simp [ite_mul]
  have hrec : ∀ i, w i = B i (Sum.inr ()) * w k := by
    intro i
    have hh := congrArg (fun x => B *ᵥ x) hmul
    rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] at hh
    have hi := congrFun hh i
    change w i = ∑ r, B i r * (if r = Sum.inr () then w k else 0) at hi
    simpa [mul_ite] using hi
  have hk : w k ≠ 0 := by
    intro he
    apply hn
    funext i
    change w i = 0
    rw [hrec i, he, mul_zero]
  have hk1 := (by decide : ∀ x : F2, x ≠ 0 → x = 1) _ hk
  funext i
  have hi := hrec i
  rw [hk1, mul_one, hz] at hi
  exact (by decide : ∀ x y : Bool, splitBit x = splitBit y → x = y) _ _ hi

private theorem prod_support (p : Fin m → ℕ) (hp : ∀ i, (p i).Prime)
    (ha : ∀ i, p i ∈ allowed) (q : ℕ) (hq : q.Prime)
    (hd : (q : ℤ) ∣ primeProd univ p) : q ∈ allowed := by
  have hnat : q ∣ ∏ i, p i := by unfold primeProd at hd; exact_mod_cast hd
  have aux : ∀ s : Finset (Fin m), q ∣ ∏ i ∈ s, p i → q ∈ allowed := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hq.not_dvd_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      intro h
      rcases hq.dvd_mul.mp h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq (hp i)).mp h]
        exact ha i
      · exact ih h
  exact aux univ hnat

end Recovery

/-- At index one, every actual covered smooth solution selects one
of the viable assignments. No assumptions about the uniqueness of
the split or the enumeration of assignments enter the conclusion. -/
theorem assemble {m : ℕ} (p : Fin m → ℕ) (Q E : Finset ℕ) (k : Fin m)
    (B : Matrix (Fin m) ((↥Q ⊕ Fin m) ⊕ Unit) F2)
    (z₀ : Fin m → Bool) (a b : ℕ)
    (hp : ∀ i, (p i).Prime) (hi : ∀ i j, p i = p j → i = j)
    (ha : ∀ i, p i ∈ allowed)
    (hq : ∀ q : ↥Q, q.1.Prime ∧ q.1 ≠ 2 ∧ q.1 ∈ allowed)
    (hd : ∀ q : ↥Q, ∀ i, q.1 ≠ p i)
    (he : ∀ q : ↥E, q.1.Prime ∧ (q.1 ∈ Q ∨ (q.1 = 2 ∧ (¬ 2 ∣ a) ∧ (¬ 2 ∣ b))))
    (hl : ∀ i j, (B * augmented p Q k) i j = (1 : Matrix (Fin m) (Fin m) F2) i j)
    (hz : ∀ i, B i (Sum.inr ()) = splitBit (z₀ i))
    (hA : splitProd univ p z₀ false = (a : ℤ))
    (hB : splitProd univ p z₀ true = (b : ℤ))
    (cases_ok : ∀ W ∈ E.powerset, viable a b E W →
      ∀ u v : ℕ, Assignment a b u v E W → False)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) (hc : ∀ q ∈ Q, (q : ℤ) ∣ f.y)
    (hs : IndexBounds.OddExternalSmooth (primeProd univ p) f.y Q) : False := by
  have inj : Function.Injective p := fun {i j} h => hi i j h
  obtain ⟨z,x,y,hx,hy,hxy,hfy⟩ := exists_positive_pell_split p hp inj f hf.1 hf.2.1 ho
  let u := x.toNat
  let v := y.toNat
  have ux : (u : ℤ) = x := Int.toNat_of_nonneg hx.le
  have vy : (v : ℤ) = y := Int.toNat_of_nonneg hy.le
  have hprod : f.y = ((2*u*v : ℕ) : ℤ) := by push_cast; rw [ux,vy,hfy]
  have divs : ∀ q ∈ Q, q ∣ u ∨ q ∣ v := by
    intro q h
    obtain ⟨hpr,h2,_⟩ := hq ⟨q,h⟩
    have hdiv := hc q h
    rw [hprod] at hdiv
    have hn : q ∣ 2*u*v := by exact_mod_cast hdiv
    rcases hpr.dvd_mul.mp hn with hqu | hqv
    · rcases hpr.dvd_mul.mp hqu with hqt | hqu'
      · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hqt))
      · exact Or.inl hqu'
    · exact Or.inr hqv
  have hkernel := combinedMatrix_mulVec_eq_zero p Q z hp inj
    (fun q h => (hq ⟨q,h⟩).1) (fun q h => hd ⟨q,h⟩) hxy (by
      intro q h
      rcases divs q h with hqu | hqv
      · have hxq : (q : ℤ) ∣ x^2 := by rw [← ux]; exact_mod_cast sq_dvd_of_factor hqu
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxq _) _
      · have hyq : (q : ℤ) ∣ y^2 := by rw [← vy]; exact_mod_cast sq_dvd_of_factor hqv
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyq _) _)
  have hn : (fun i => splitBit (z i)) ≠ (0 : Fin m → F2) := by
    intro hw
    have hz' : ∀ i, z i = false := by
      intro i
      have hh := congrFun hw i
      cases hh' : z i
      · rfl
      · simp [splitBit, hh'] at hh
    have hb : splitProd univ p z true = 1 := by simp [splitProd, hz']
    have hh := even_index_of_true_split_eq_one p z hx hy hb hxy hf 1 (by simpa using hfy)
    exact (by decide : ¬ Even (1 : ℕ)) hh
  have hz' := recover p Q k B hl z₀ hz z hn hkernel
  rw [hz', hA, hB, ← ux, ← vy] at hxy
  have hsplit : a*u^2 + 1 = b*v^2 := by exact_mod_cast hxy
  have support : ∀ q : ℕ, q.Prime → q ∣ 2*u*v → q ∈ allowed := by
    intro q hpr hdiv
    by_cases h2 : q = 2
    · subst q; decide
    by_cases hD : (q : ℤ) ∣ primeProd univ p
    · exact prod_support p hp ha q hpr hD
    have hY : (q : ℤ) ∣ f.y := by rw [hprod]; exact_mod_cast hdiv
    exact (hq ⟨q,hs q hpr h2 hD hY⟩).2.2
  let W := E.filter fun q => q ∣ u
  have hw : Assignment a b u v E W := by
    refine ⟨by dsimp [u]; omega, by dsimp [v]; omega, hsplit, ?_, ?_, ?_, ?_⟩
    · intro q h
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      exact support q hpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _)
    · intro q h
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      exact support q hpr (dvd_mul_of_dvd_right hdiv _)
    · intro q h
      exact (mem_filter.mp h).2
    · intro q h
      obtain ⟨hE,hw'⟩ := mem_sdiff.mp h
      have hnu : ¬ q ∣ u := fun hu => hw' (mem_filter.mpr ⟨hE,hu⟩)
      rcases (he ⟨q,hE⟩).2 with hQ | ⟨h2,hna,hnb⟩
      · exact (divs q hQ).resolve_left hnu
      · change q = 2 at h2
        subst q
        have hodd : ¬ 2 ∣ a*u^2 := by
          intro hd'
          rcases Nat.prime_two.dvd_mul.mp hd' with h | h
          · exact hna h
          · exact hnu (Nat.prime_two.dvd_of_dvd_pow h)
        have hside : 2 ∣ b*v^2 := by rw [← hsplit]; omega
        exact Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp hside).resolve_left hnb)
  exact cases_ok W (mem_powerset.mpr (filter_subset _ _))
    (hw.viable (fun q h => (he ⟨q,h⟩).1)) u v hw

#print axioms assemble
#print axioms Assignment.viable
#print axioms Assignment.predecessor
#print axioms Assignment.successor
#print axioms recover

end PrimeComplete.Track2.Coverage
