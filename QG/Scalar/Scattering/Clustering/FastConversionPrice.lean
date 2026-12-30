import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorOperator

/-! The scalar-to-tensor conversion kernel vanishes with its angular distance. -/

noncomputable section
open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

open private boostSpin_scalar_iff boostSpin_of_allScalar
  from QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair
open private norm_componentTransport_le_one
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpinCoefficients
open private regular_cosine from QG.Scalar.Scattering.Collision.Angular.SubleadingTensorGram

private theorem born_angular_bound (c : Constants) (l a : Angle)
    (ha : subleadingAngle a l ∈ Ioo (0 : ℝ) 1) (i j : Hel) :
    ‖subleadingTensorBorn c l a i j‖ ≤
      (2 * Real.pi) * (1 - ⟪a.val, l.val⟫_ℝ ^ 2) := by
  obtain ⟨hlo, hhi, hd⟩ := regular_cosine ha
  obtain ⟨x, y, hxy, _, hFormula⟩ := subleadingTensorBorn_common_plane c l a hlo hhi
  let f (p : Bool) (i : Hel) := mixedRestSpinMatrix p x y i.1 i.2
  have horth (p : Bool) : ∑ i, f p i ^ 2 = 1 := by
    have h := mixedRestBorn_spin_orthonormal x y l.val hxy
    cases p
    · exact h.2.1
    · exact h.1
  have hEntry (p : Bool) (k : Hel) : |f p k| ≤ 1 := by
    have hSq : f p k ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => f p i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq (horth p)
    nlinarith [sq_abs (f p k)]
  have hProd (p : Bool) : |f p i * f p j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hEntry p i) (hEntry p j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hDiff : |f true i * f true j - f false i * f false j| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hProd true) (hProd false)).trans_eq (by norm_num))
  rw [hFormula, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos Real.pi_pos hd)]
  change Real.pi * (1 - ⟪a.val, l.val⟫_ℝ ^ 2) *
    |f true i * f true j - f false i * f false j| ≤ _
  convert mul_le_mul_of_nonneg_left hDiff (mul_nonneg Real.pi_pos.le hd.le) using 1
  ring

private theorem outgoing_tensor_labels {j : Spins 2} (hj : ∀ l, j l ≠ sc) :
    ∃ a b : Hel, j = ![.inl a, .inl b] := by
  have h (l : Fin 2) : ∃ a : Hel, j l = .inl a := by
    cases hSlot : j l with
    | inl a => exact ⟨a, rfl⟩
    | inr u => cases u; exact (hj l hSlot).elim
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  refine ⟨a, b, ?_⟩
  funext l
  fin_cases l
  · exact ha
  · exact hb

private theorem rest_conversion_bound (A : CollisionData) (c : Constants) {W : ℝ}
    (hW : ∀ ξ > 0, ∀ r ∈ Ioo (0 : ℝ) 1, |subleadingTensorWeight A ξ r| ≤ W)
    {m : ℝ} (hm : 0 < m) (a l : Angle) (hr : subleadingAngle l a ∈ Ioo (0 : ℝ) 1)
    (i j : Spins 2) (hi : allScalar i) (hj : ∀ n, j n ≠ sc) :
    ‖pairKernel A c true (opposite m a.val) (opposite m l.val) i j‖ ≤
      (W * (2 * Real.pi) / c.mass ^ 2) * m ^ 2 * (1 - ⟪a.val, l.val⟫_ℝ ^ 2) := by
  let ξ := (m / c.mass) ^ 2
  have hMass := planck_pos c
  have hξ : 0 < ξ := pow_pos (div_pos hm hMass) _
  have hmξ : c.mass * Real.sqrt ξ = m := by
    dsimp only [ξ]
    rw [Real.sqrt_sq (div_nonneg hm.le hMass.le)]
    field_simp [hMass.ne']
  have hr' : subleadingAngle a l ∈ Ioo (0 : ℝ) 1 := by
    unfold subleadingAngle at hr ⊢
    rwa [real_inner_comm a.val l.val] at hr
  obtain ⟨u, v, hj'⟩ := outgoing_tensor_labels hj
  have hi' : i = fun _ => sc := funext hi
  have hKernel := pairKernel_eq_subleadingTensorWeight_smul A c true hξ l a hr u v
  dsimp only at hKernel
  rw [hmξ] at hKernel
  rw [hi', hj', hKernel, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hξ]
  calc
    _ ≤ ξ * W * ((2 * Real.pi) * (1 - ⟪a.val, l.val⟫_ℝ ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hW ξ hξ _ hr) hξ.le)
        (born_angular_bound c l a hr' u v) (norm_nonneg _)
        (mul_nonneg hξ.le ((abs_nonneg _).trans (hW ξ hξ _ hr)))
    _ = _ := by
      dsimp only [ξ]
      rw [div_pow]
      ring

private theorem boostSpin_entry_le_one (L : Lorentz) (q : Shell 2) (hq : ∀ l, q l ≠ 0)
    (i j : Spins 2) : ‖boostSpin L q i j‖ ≤ 1 := by
  rw [boostSpin, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ =>
    norm_componentTransport_le_one L (hq l) (i l) (j l)

/-- At positive invariant mass and off the pair poles the actual adjusted
conversion carries a full factor of the squared angular separation. -/
theorem fastConversion_price (A : CollisionData) (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Shell 2), total p = total q →
      0 < invariantMass (total p) → (∀ l, p l ≠ 0) → (∀ l, q l ≠ 0) →
      ∀ (i j : Spins 2), allScalar i → (∀ l, j l ≠ sc) →
      0 < Canonical.ActiveBands.pairDistance p q i j →
      ‖pairKernel A c true p q i j‖ ≤
        C * invariantMass (total p) ^ 2 * Canonical.ActiveBands.pairDistance p q i j := by
  obtain ⟨W, hW₀, hW⟩ := subleadingTensorWeight_bound A
  let B := W * (2 * Real.pi) / c.mass ^ 2
  let N : ℝ := Fintype.card (Spins 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨N * B, mul_nonneg (by positivity) hB, ?_⟩
  intro p q hc hm _ hq i j hi hj hd
  let P := total p
  let m := invariantMass P
  have hP : P ∈ futureCone := ordinary_total_future_of_mass_pos p hm
  let L := inverseBoost (pairBoost P hP)
  obtain ⟨a, ha⟩ := pair_has_restAngle p hP
  obtain ⟨b, hb₀⟩ := pair_has_restAngle q (hc ▸ hP)
  have hb : q = boostedRestPair P b := by simpa only [P, ← hc] using hb₀
  let d := 1 - ⟪a.val, b.val⟫_ℝ ^ 2
  have hDistance (u v : Spins 2) : pairDistance p q u v = d := by
    rw [ha, hb, pairDistance_boostedRestPair P hP]
    dsimp only [d, pairFraction]
    ring
  have hd' : 0 < d := by rwa [← hDistance i j]
  have hreg : OffPairPoles 2 2 p q := fun u v => (hDistance u v).symm ▸ hd'
  have hrestP : momentumMap L ∘ p = opposite m a.val := by
    rw [ha]
    funext l
    exact momentum_inverse (pairBoost P hP) _
  have hrestQ : momentumMap L ∘ q = opposite m b.val := by
    rw [hb]
    funext l
    exact momentum_inverse (pairBoost P hP) _
  have hr : subleadingAngle b a ∈ Ioo (0 : ℝ) 1 := by
    have hAbs : |⟪a.val, b.val⟫_ℝ| < 1 := by
      have hSq : ⟪a.val, b.val⟫_ℝ ^ 2 < (1 : ℝ) ^ 2 := by dsimp [d] at hd'; linarith
      simpa only [abs_one] using sq_lt_sq.mp hSq
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hAbs
    unfold subleadingAngle
    rw [real_inner_comm a.val b.val]
    exact ⟨by linarith, by linarith⟩
  have hPull := pairKernel_boost A c true L p q hP hc hreg i j
  rw [hrestP, hrestQ] at hPull
  let f (v : Spins 2) : ℂ :=
    conj (boostSpin L q j v) * pairKernel A c true (opposite m a.val) (opposite m b.val) i v
  have hSum : pairKernel A c true p q i j = ∑ v : Spins 2, f v := by
    rw [hPull, Finset.sum_eq_single i]
    · simp [f, boostSpin_of_allScalar hi]
    · intro u _ hu
      simp only [boostSpin_of_allScalar hi, ite_eq_right hu, mul_zero, Finset.sum_const_zero]
    · simp
  have hTerm (v : Spins 2) : ‖f v‖ ≤ B * m ^ 2 * d := by
    by_cases h : boostSpin L q j v = 0
    · simp only [f, h, map_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hB (sq_nonneg m)) hd'.le
    have hv (l : Fin 2) : v l ≠ sc := fun hl => hj l ((boostSpin_scalar_iff h l).mp hl)
    have hEntry := rest_conversion_bound A c hW (m := m) hm a b hr i v hi hv
    simp only [f, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (boostSpin_entry_le_one L q hq j v)).trans hEntry
  calc
    _ ≤ ∑ v : Spins 2, ‖f v‖ := by rw [hSum]; exact norm_sum_le _ _
    _ ≤ ∑ _v : Spins 2, B * m ^ 2 * d := Finset.sum_le_sum fun v _ => hTerm v
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hDistance]
      change N * (B * m ^ 2 * d) = N * B * m ^ 2 * d
      ring

end QG.Scalar.Scattering
