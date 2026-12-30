import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedFluxTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

/-! A common tame Fourier estimate for the divided and undivided quadratic rows. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private normL1_finite rateProduct_eval rateEval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

private theorem rateProduct_cylinder_L1 (s : ℕ) (v : RateSource) :
    MemLp (⇑(accelerationToCylinder s v)) 1 phaseFrequencyMeasure := by
  refine (MemLp.ae_eq (accelerationToCylinder_ae s v).symm ?_)
  change eLpNorm (fun p : PhaseFrequency => intersectionDensity s v p.1 p.2) 1 phaseFrequencyMeasure < ∞
  rw [eLpNorm_cylinderMode_L1_eq _ (intersectionDensity_measurable s v)]
  exact (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_lt (normL1_finite s v.val.1)

/-- A quadratic pair with an explicit normalized coefficient tail has high
price `O(B*E)` for its flat part and `O(Ba*B*E + Ha*B²)` for its
reached analytic tail. Here `B` bounds the physical rate factors, `Ba`
bounds the physical normalized coefficient, and `E,Ha` are the high
rescaled Fourier L² bounds. The quantified constant is independent of
the Galerkin cutoff and the carrier. -/
theorem exists_eLpNorm_cylinderQuadratic_le (r : ℕ) (hr : 3 ≤ r) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {c : Constants} (C : CylinderL1) (s n : ℕ) {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
        (u : CylinderReducedState)
        (j : ReducedComponent) (k l : ReducedRate) {B E Ba Ha : ℝ},
      0 ≤ B → 0 ≤ E → 0 ≤ Ba → 0 ≤ Ha →
      let v := u (.inr k)
      let w := u (.inr l)
      let T := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
      let F := (reducedQuadratic c 0 j k l : ℂ) • T + cylinderConvolution C T
      (∀ t x, ‖(evalMode 0 (fun j ξ => cylinderCut n v (j,ξ)) t x).re‖ ≤ B) →
      (∀ t x, ‖(evalMode 0 (fun j ξ => cylinderCut n w (j,ξ)) t x).re‖ ≤ B) →
      ModeConjugateSymmetric (carrierCutJetDensity n v) →
      ModeConjugateSymmetric (carrierCutJetDensity n w) →
      (carrierRescaledNorm ε r (fun j ξ => cylinderCut n v (j,ξ))).toReal ≤ E →
      (carrierRescaledNorm ε r (fun j ξ => cylinderCut n w (j,ξ))).toReal ≤ E →
      (∀ t x, ‖(evalMode 0 (fun j ξ => C (j,ξ)) t x).re‖ ≤ Ba) →
      ModeConjugateSymmetric (fun j ξ => C (j,ξ)) →
      carrierRescaledNorm ε r (fun j ξ => C (j,ξ)) ≤ ENNReal.ofReal Ha →
      carrierRescaledNorm ε r (fun j ξ => F (j,ξ)) ≤
        K * ENNReal.ofReal ((‖reducedQuadratic c 0 j k l‖ + Ba) * B * E + Ha * B^2) := by
  let J : ℝ≥0∞ := (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r)
  let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
  let G := J * ENNReal.ofReal L
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hG : G < ∞ := by dsimp [G, J]; finiteness
  have hN₀ : 0 < ‖(auxFourierNormalization : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real]
    apply ENNReal.ofReal_pos.mpr
    rw [Real.norm_eq_abs, abs_pos]
    exact (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _).ne'
  have hN : N < ∞ := ENNReal.inv_lt_top.mpr hN₀
  let K := max (G * 2) (max (N * G * (G * 2)) (N * G))
  refine ⟨K, ?_, ?_⟩
  · dsimp [K]
    exact max_lt (ENNReal.mul_lt_top hG (by norm_num))
      (max_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hN hG) (ENNReal.mul_lt_top hG (by norm_num)))
        (ENNReal.mul_lt_top hN hG))
  intro c C s n ε hε hε₁ u j k l B E Ba Ha hB hE hBa hHa v w T F hv hw hvr hwr hEv hEw hC hCr hCH
  let R (x : CylinderL2) := carrierRescaledNorm ε r (fun j ξ => x (j,ξ))
  let p := rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)
  have hPrice : R T ≤ G * ENNReal.ofReal (2 * (B * E)) := by
    refine (eLpNorm_cylinderRescaledMode_reachedRateProduct_le s n v w ε r hB hB hv hw hvr hwr).trans ?_
    change J * ENNReal.ofReal (L * (B * (R (cylinderCut n w)).toReal +
      (R (cylinderCut n v)).toReal * B)) ≤ _
    rw [show G = J * ENNReal.ofReal L from rfl, mul_assoc J, ← ENNReal.ofReal_mul hL]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL)) _
    linarith only [mul_le_mul_of_nonneg_left hEw hB, mul_le_mul_of_nonneg_right hEv hB]
  have hTH : R T < ∞ := hPrice.trans_lt (ENNReal.mul_lt_top hG ENNReal.ofReal_lt_top)
  have hCL : carrierRescaledNorm ε r (fun j ξ => C (j,ξ)) < ∞ := hCH.trans_lt ENNReal.ofReal_lt_top
  have hRead₁ (t : ℝ) (x : Space3) : rateEval s 0 t x (sourceRate s n u k) =
      ((evalMode 0 (fun j ξ => cylinderCut n v (j,ξ)) t x).re : ℂ) := by
    change evalMode 0 (intersectionDensity s (cylinderCutToRate s n v)) t x = _
    rw [evalMode_congr_ae 0 t x (cylinderCutToRate_density s n v)]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_congr
      (cylinder_ae_section (carrierCutJetDensity_ae n v).symm) hvr) t x
  have hRead₂ (t : ℝ) (x : Space3) : rateEval s 0 t x (sourceRate s n u l) =
      ((evalMode 0 (fun j ξ => cylinderCut n w (j,ξ)) t x).re : ℂ) := by
    change evalMode 0 (intersectionDensity s (cylinderCutToRate s n w)) t x = _
    rw [evalMode_congr_ae 0 t x (cylinderCutToRate_density s n w)]
    exact evalMode_eq_ofReal_re (modeConjugateSymmetric_congr
      (cylinder_ae_section (carrierCutJetDensity_ae n w).symm) hwr) t x
  have hRead (t : ℝ) (x : Space3) : evalMode 0 (fun j ξ => T (j,ξ)) t x =
      (((evalMode 0 (fun j ξ => cylinderCut n v (j,ξ)) t x).re *
        (evalMode 0 (fun j ξ => cylinderCut n w (j,ξ)) t x).re : ℝ) : ℂ) := by
    rw [evalMode_congr_ae 0 t x (cylinder_ae_section (accelerationToCylinder_ae s p))]
    change rateEval s 0 t x (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)) = _
    rw [rateProduct_eval, hRead₁, hRead₂, Complex.ofReal_mul]
  have hTS (t : ℝ) (x : Space3) : ‖(evalMode 0 (fun j ξ => T (j,ξ)) t x).re‖ ≤ B^2 := by
    rw [hRead, Complex.ofReal_re, norm_mul, pow_two]
    exact mul_le_mul (hv t x) (hw t x) (norm_nonneg _) hB
  have hTL : MemLp (⇑T) 1 phaseFrequencyMeasure := rateProduct_cylinder_L1 s p
  have hTm (l : ℤ) : Measurable (fun ξ => T (l,ξ)) :=
    (Lp.stronglyMeasurable T).measurable.comp (measurable_const.prodMk measurable_id)
  have hTr : ModeConjugateSymmetric (fun j ξ => T (j,ξ)) := by
    apply modeConjugateSymmetric_of_real_evalMode 0 hTm
    · rw [← eLpNorm_cylinderMode_L1_eq _ hTm]
      exact hTL.eLpNorm_lt_top
    · intro t x
      rw [hRead, Complex.star_def, Complex.conj_ofReal]
  have hConv := eLpNorm_cylinderRescaledMode_convolution_physical_tame_le C T hε hε₁ hr hBa
    (sq_nonneg B) hTL hC hTS hCr hTr hCL hTH
  let qFlat : ℂ := reducedQuadratic c 0 j k l
  have hSmul : R (qFlat • T) = ‖qFlat‖ₑ * R T := by
    refine (eLpNorm_congr_ae ((Lp.coeFn_smul qFlat T).mono fun p hp => ?_)).trans
      (carrierRescaledNorm_const_mul ε r qFlat _)
    simp only [cylinderRescaledMode, hp, Pi.smul_apply, smul_eq_mul]
  have hNT : (R T).toReal ≤ G.toReal * (2 * (B * E)) := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (B * E))]
      using ENNReal.toReal_mono (ENNReal.mul_ne_top hG.ne ENNReal.ofReal_ne_top) hPrice
  have hNH : (carrierRescaledNorm ε r (fun j ξ => C (j,ξ))).toReal ≤ Ha := by
    simpa only [ENNReal.toReal_ofReal hHa] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hCH
  have hPriceConv : R (cylinderConvolution C T) ≤
      N * G * ENNReal.ofReal (Ba * (G.toReal * (2 * (B * E))) + Ha * B^2) := by
    refine hConv.trans ?_
    rw [show N * G = N * (J * ENNReal.ofReal L) from rfl,
      mul_assoc N, mul_assoc J, ← ENNReal.ofReal_mul hL]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hNT hBa) (mul_le_mul_of_nonneg_right hNH (sq_nonneg B))) hL)) J) N
  have hPriceFlat : R (qFlat • T) ≤ (G * 2) * ENNReal.ofReal (‖reducedQuadratic c 0 j k l‖ * B * E) := by
    rw [hSmul]
    refine (mul_le_mul_right hPrice _).trans_eq ?_
    rw [show ‖qFlat‖ₑ = ENNReal.ofReal ‖reducedQuadratic c 0 j k l‖ by rw [← ofReal_norm, Complex.norm_real],
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [show ‖reducedQuadratic c 0 j k l‖ * B * E = ‖reducedQuadratic c 0 j k l‖ * (B * E) by ring,
      ENNReal.ofReal_mul (norm_nonneg _)]
    ac_rfl
  refine (carrierRescaledNorm_add_le ε r _ _).trans ((add_le_add hPriceFlat hPriceConv).trans ?_)
  have hKflat : G * 2 ≤ K := le_max_left _ _
  have hKmixed : N * G * (G * 2) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKtail : N * G ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  rw [show Ba * (G.toReal * (2 * (B * E))) = (G.toReal * 2) * (Ba * (B * E)) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add,
    ENNReal.ofReal_mul (by positivity : 0 ≤ G.toReal * 2),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hG.ne, ENNReal.ofReal_ofNat,
    ← mul_assoc]
  refine (add_le_add (mul_le_mul_left hKflat _)
    (add_le_add (mul_le_mul_left hKmixed _) (mul_le_mul_left hKtail _))).trans_eq ?_
  rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg (fun price : ℝ => K * ENNReal.ofReal price) (by ring)


/-- The divided Duhamel row uses the original coefficient tail and the
same quadratic rate product as the compressed acceleration. -/
theorem accelerationToCylinder_applyCoefficient_eq {c : Constants} (P : ReducedTaylorData c)
    (s : ℕ) (A : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) (v : RateSource) :
    accelerationToCylinder s (applyCoefficient P s A i v) =
      (reducedCoefficient c i 0 : ℂ) • accelerationToCylinder s v +
        cylinderConvolution (normalizedCylinderCoefficient s (coefficientTail P s A i))
          (accelerationToCylinder s v) := by
  simp only [applyCoefficient, map_add, map_smul, accelerationToCylinder_multiplyCoefficient]

end QG.Scalar.Geometry.AuxiliaryPrice
