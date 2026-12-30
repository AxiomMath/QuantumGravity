import QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Exact dilation of the ordered shear opening kernel. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair

private theorem project_scale (k : Space3) {L : ℝ} (hL : 0 < L) : Project (L • k) = Project k := by
  ext i j
  simp only [Project, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hL.le, mul_pow]
  congr 1
  by_cases hk : k = 0
  · simp [hk]
  field_simp [hL.ne', norm_ne_zero_iff.mpr hk]

private theorem tensor_scale {L : ℝ} (hL : 0 < L) (k l : Space3) :
    TTproject (L • k) (Matrix.of fun a b => (L • l) a * (L • l) b) =
      L ^ 2 • TTproject k (Matrix.of fun a b => l a * l b) := by
  have hx : (Matrix.of fun a b => (L • l) a * (L • l) b) =
      L ^ 2 • (Matrix.of fun a b => l a * l b) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hx]
  simp only [TTproject, project_scale k hL, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← mul_div_assoc, smul_sub, smul_smul]

private theorem rarePairPrefactor_scale (c : Constants) {L : ℝ} (hL : 0 < L)
    (p : Space3 × Space3) (i j : Axis) :
    rarePairPrefactor c (L • p) i j = (L ^ (1/2 : ℝ) : ℝ) * rarePairPrefactor c p i j := by
  let R := ‖p.1‖ * ‖p.2‖ * ‖p.1+p.2‖
  have hR : 0 ≤ R := by positivity
  let D := (2 : ℝ) ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let N := -c.kappa * Real.sqrt c.hbar * TTproject p.1 (Matrix.of fun a b => (p.1+p.2) a * (p.1+p.2) b) i j
  have hS : ‖L • p.1‖ * ‖L • p.2‖ * ‖(L • p.1) + (L • p.2)‖ = L^3 * R := by
    rw [← smul_add]
    simp only [norm_smul, Real.norm_of_nonneg hL.le, R]
    ring
  have hs : Real.sqrt (L ^ 3) = L ^ (3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hL.le]
    norm_num
  simp only [rarePairPrefactor, Prod.smul_fst, Prod.smul_snd, ← smul_add, tensor_scale hL,
    Matrix.smul_apply, smul_eq_mul]
  rw [show ‖L • p.1‖ * ‖L • p.2‖ * ‖L • (p.1 + p.2)‖ = L^3 * R from
    (by rw [smul_add]; exact hS), Real.sqrt_mul (by positivity : 0 ≤ L ^ 3), hs,
    ← Complex.ofReal_mul]
  rw [show -c.kappa * Real.sqrt c.hbar * (L ^ 2 * TTproject p.1
    (Matrix.of fun a b => (p.1+p.2) a * (p.1+p.2) b) i j) = L ^ 2 * N by dsimp [N]; ring]
  congr 1
  change (L ^ 2 * N) / (D * (L ^ (3/2 : ℝ) * Real.sqrt R)) =
    L ^ (1/2 : ℝ) * (N / (D * Real.sqrt R))
  have hpow : L ^ 2 = L ^ (1/2 : ℝ) * L ^ (3/2 : ℝ) := by
    rw [← Real.rpow_add hL, show (1/2 : ℝ) + 3/2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hpos : 0 < L ^ (3/2 : ℝ) := Real.rpow_pos_of_pos hL _
  rw [hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (L ^ (3/2 : ℝ) * (L ^ (3/2 : ℝ))⁻¹) *
        (L ^ (1/2 : ℝ) * (N * ((Real.sqrt R)⁻¹ * D⁻¹))) := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ hpos.ne', one_mul]
      rw [show (1 / 2 : ℝ) = 1 * 2⁻¹ by ring]

/-- A laboratory opening pair from the lab-scaled single becomes the
canonical shear-filtered opening pair under the two-leg dilation. -/
theorem rareReturn_bare_opening_scale (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (f : Amp) (p : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 (L • dilate L f) p i j =
      (L ^ 3 : ℝ) * rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f (L • p) i j := by
  let l := p.1 + p.2
  let S := ‖p.1‖ + ‖p.2‖ + ‖l‖
  have hl : (L • p).1 + (L • p).2 = L • l := by simp only [Prod.smul_fst, Prod.smul_snd, l, smul_add]
  have hS : ‖(L • p).1‖ + ‖(L • p).2‖ + ‖(L • p).1 + (L • p).2‖ = L * S := by
    rw [hl]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hL.le, S]
    ring
  have hCut : rareShearFilter cut L (L • p) = rareShearFilter cut 1 p := by
    rw [rareShearFilter, rareShearFilter, inv_one, one_smul, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  simp only [rareReturn_openingPairKernel, hCut, rarePairPrefactor_scale c hL,
    Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
  rw [hS, hl]
  simp only [Pi.smul_apply, Complex.real_smul, dilate, ← smul_neg, map_mul, Complex.conj_ofReal]
  let a := rarePairPrefactor c p i j
  let A := (rareShearFilter cut 1 p : ℂ)
  let B := f (L • l) sc + conj (f (L • -l) sc)
  let r := (L ^ (3/2 : ℝ) : ℝ)
  let u := (L ^ (1/2 : ℝ) : ℝ)
  have hCoeff : ((L ^ 3 : ℝ) : ℂ) * (u : ℂ) * (L : ℂ)⁻¹ = (L : ℂ) * (r : ℂ) := by
    have ht : L ^ 3 * u = (L * r) * L := by
      have h₃ : (L ^ 3 : ℝ) = L ^ (3 : ℝ) := by norm_num
      have h₁ : (L : ℝ) = L ^ (1 : ℝ) := by norm_num
      calc
        L ^ 3 * u = L ^ (7/2 : ℝ) := by
          rw [h₃, show u = L ^ (1/2 : ℝ) from rfl, ← Real.rpow_add hL]
          norm_num
        _ = L ^ (1 : ℝ) * L ^ (3/2 : ℝ) * L ^ (1 : ℝ) := by
          rw [← Real.rpow_add hL, ← Real.rpow_add hL]
          norm_num
        _ = _ := by rw [← h₁, show r = L ^ (3/2 : ℝ) from rfl]
    have htC : ((L ^ 3 : ℝ) : ℂ) * (u : ℂ) = ((L : ℂ) * (r : ℂ)) * (L : ℂ) := by
      exact_mod_cast ht
    rw [htC, mul_assoc ((L : ℂ) * (r : ℂ)),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), mul_one]
  change a * (A * (((L : ℂ) * ((r : ℂ) * f (L • l) sc) +
      (L : ℂ) * ((r : ℂ) * conj (f (L • -l) sc))) / (S : ℂ))) = _
  rw [Complex.ofReal_mul]
  change _ = ((L ^ 3 : ℝ) : ℂ) * ((u : ℂ) * a *
    (A * (B / ((L : ℂ) * (S : ℂ)))))
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = a * A * B * (S : ℂ)⁻¹ * ((L : ℂ) * (r : ℂ)) := by dsimp [B]; ring
    _ = a * A * B * (S : ℂ)⁻¹ * (((L ^ 3 : ℝ) : ℂ) * (u : ℂ) * (L : ℂ)⁻¹) := by rw [hCoeff]
    _ = _ := by ring

/-- For one lab-scaled scalar input, exactly the six-dimensional Jacobian
converts the coherent laboratory pairing into the comoving opening kernel. -/
theorem rareReturn_bare_pair_integral_scale (c : Constants) (cut : ShearCut) {L : ℝ}
    (hL : 0 < L) (f : Amp) (u : realFrameSpace) :
    (∫ p, orderedPairTest (configuration (dilationFrame hL u))
      (rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 (L • dilate L f)) p) =
      ∫ p, orderedPairTest (configuration u)
        (rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f) p := by
  let F := orderedPairTest (configuration u)
    (rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f)
  let _ : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hpow : L ^ (3/2 : ℝ) * L ^ (3/2 : ℝ) = L ^ 3 := by
    rw [← Real.rpow_add hL, show (3/2 : ℝ) + 3/2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    _ = ∫ p, (L ^ 6 : ℝ) • F (L • p) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (dilationFrame_configuration hL u),
        Measure.quasiMeasurePreserving_snd.ae (dilationFrame_configuration hL u)] with p hp hq
      simp only [F, orderedPairTest, hp, hq, dilate, rareReturn_bare_opening_scale c cut hL,
        map_mul, Complex.conj_ofReal, Complex.real_smul, Finset.mul_sum, Prod.smul_fst, Prod.smul_snd]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show L ^ 6 = L ^ 3 * L ^ 3 by ring, ← hpow, Complex.ofReal_mul, Complex.ofReal_mul]
      push_cast
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume F L (hR := hL.le),
        hDim, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_smul]

end QG.Scalar.Fields
