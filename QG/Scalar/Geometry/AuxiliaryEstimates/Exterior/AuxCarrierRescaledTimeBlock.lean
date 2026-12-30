import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

/-! The same mass smallness used in the divided configuration equation
also bounds the actual inverse on the undivided rescaled rate norm. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierCutRescaledNorm_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval

private theorem carrierRescaledNorm_add_le (ε : ℝ) (r : ℕ) (v w : CylinderL2) :
    carrierRescaledNorm ε r (fun l k => (v + w) (l,k)) ≤
      carrierRescaledNorm ε r (fun l k => v (l,k)) + carrierRescaledNorm ε r (fun l k => w (l,k)) := by
  unfold carrierRescaledNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_add v w).mono fun p hp => ?_)).le.trans
    (eLpNorm_add_le (by norm_num))
  simp only [cylinderRescaledMode, hp, Pi.add_apply, mul_add]

private theorem carrierRescaledNorm_neg (ε : ℝ) (r : ℕ) (v : CylinderL2) :
    carrierRescaledNorm ε r (fun l k => (-v) (l,k)) = carrierRescaledNorm ε r (fun l k => v (l,k)) := by
  unfold carrierRescaledNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_neg v).mono fun p hp => ?_)).trans (eLpNorm_neg _ _ _)
  simp only [cylinderRescaledMode, hp, Pi.neg_apply, mul_neg]

private theorem carrierRescaled_mass_convolution_le (ε Q : ℝ) (r : ℕ)
    (a : CylinderL1) (v : CylinderL2) :
    carrierRescaledNorm ε r (fun l k => cylinderConvolution a v (l,k)) ≤
      carrierDividedCoefficientPrice ε Q r a * carrierRescaledNorm ε r (fun l k => v (l,k)) := by
  let F := cylinderRescaledMode ε r (fun l k => a (l,k))
  let B (p : PhaseFrequency) := bracket (shiftedFrequency Q p.1 p.2)
  have hF : Measurable F := cylinderRescaledMode_measurable ε r (fun l =>
    (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id))
  have hb : eLpNorm F 1 phaseFrequencyMeasure ≤
      eLpNorm (fun p => (B p : ℂ) * F p) 1 phaseFrequencyMeasure := by
    apply eLpNorm_mono hF.aestronglyMeasurable
    intro p
    have h := QG.Geometry.one_le_bracket (shiftedFrequency Q p.1 p.2)
    change 1 ≤ B p at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h)]
    exact le_mul_of_one_le_left (norm_nonneg _) h
  refine (eLpNorm_cylinderRescaledMode_convolution_le ε r a v).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul' _ le_rfl
  unfold carrierDividedCoefficientPrice
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hb
  have hn : 0 ≤ (2 : ℝ)^r := by positivity
  linarith

/-- At every carrier and cutoff, the inverse that advances the velocity
is bounded on the undivided rescaled Sobolev norm by twice the reached
forcing norm. The divided mass hypothesis also supplies invertibility. -/
theorem carrierRescaledNorm_timeBlock_inverse_le (ε Q : ℝ) (r n : ℕ)
    (a : CylinderL1) (f : CylinderL2) (hprice : carrierDividedCoefficientPrice ε Q r a ≤ 1/2) :
    carrierRescaledNorm ε r (fun l k => Ring.inverse (cylinderTimeBlock n a) (cylinderCut n f) (l,k)) ≤
      2 * carrierRescaledNorm ε r (fun l k => cylinderCut n f (l,k)) := by
  let P := cylinderCut n
  let u := Ring.inverse (cylinderTimeBlock n a) (P f)
  let N (v : CylinderL2) := carrierRescaledNorm ε r (fun l k => v (l,k))
  have ha : ‖a‖ < 1 := by
    have h := (enorm_le_carrierDividedCoefficientPrice ε Q r a).trans hprice
    have h' := ENNReal.toReal_mono (by simp : (1/2 : ℝ≥0∞) ≠ ∞) h
    rw [toReal_enorm, ENNReal.toReal_div] at h'
    norm_num at h'
    linarith
  obtain ⟨hP, hB⟩ := cylinderTimeBlock_inverse_projected n a ha f
  have he : u = P f + -(P (cylinderConvolution a u)) := by
    rw [cylinderTimeBlock_apply, hP] at hB
    exact eq_add_neg_of_add_eq hB
  have hC : N (P (cylinderConvolution a u)) ≤ (1/2 : ℝ≥0∞) * N u :=
    (carrierRescaledNorm_cut_le ε r n _).trans ((carrierRescaled_mass_convolution_le ε Q r a u).trans
      (mul_le_mul' hprice le_rfl))
  have hU : N u < ∞ := by
    rw [← show P u = u from hP]
    exact carrierCutRescaledNorm_lt_top n u ε r
  have hF : N (P f) < ∞ := carrierCutRescaledNorm_lt_top n f ε r
  have hMain : N u ≤ N (P f) + (1/2 : ℝ≥0∞) * N u := calc
    N u ≤ N (P f) + N (-(P (cylinderConvolution a u))) :=
      (le_of_eq (congrArg N he)).trans (carrierRescaledNorm_add_le ε r _ _)
    _ ≤ _ := by
      have hneg : N (-(P (cylinderConvolution a u))) = N (P (cylinderConvolution a u)) :=
        carrierRescaledNorm_neg ε r _
      rw [hneg]
      exact add_le_add le_rfl hC
  have hS : (1/2 : ℝ≥0∞) * N u ≠ ∞ := ENNReal.mul_ne_top (by simp) hU.ne
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF.ne,hS⟩) hMain
  rw [ENNReal.toReal_add hF.ne hS, ENNReal.toReal_mul, ENNReal.toReal_div] at hReal
  norm_num at hReal
  have hResult : (N u).toReal ≤ 2 * (N (P f)).toReal := by linarith
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal hU.ne, ENNReal.ofReal_toReal hF.ne] using ENNReal.ofReal_le_ofReal hResult

/-- The actual projected velocity derivative on either side of the
entrance is bounded by three times the unprojected acceleration norm. -/
theorem carrierRescaledNorm_compressedVelocityDerivative_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (ε Q : ℝ) (r : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (hprice : carrierDividedCoefficientPrice ε Q r (cylinderMassSource M s (configurationSources s n a u)) ≤ 1/2) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    carrierRescaledNorm ε r (fun l k => cylinderCompressedField P M s n Q a u (.inr (0,j)) (l,k)) ≤
      3 * carrierRescaledNorm ε r (fun l k => f (l,k)) := by
  intro f
  let A := cylinderMassSource M s (configurationSources s n a u)
  let N (v : CylinderL2) := carrierRescaledNorm ε r (fun l k => v (l,k))
  let g := f + cylinderConvolution A f
  change N (Ring.inverse (cylinderTimeBlock n A) (cylinderCut n g)) ≤ 3 * N f
  refine (carrierRescaledNorm_timeBlock_inverse_le ε Q r n A g hprice).trans ?_
  calc
    _ ≤ 2 * N g := mul_le_mul' le_rfl (carrierRescaledNorm_cut_le ε r n g)
    _ ≤ 2 * (N f + carrierDividedCoefficientPrice ε Q r A * N f) :=
      mul_le_mul' le_rfl ((carrierRescaledNorm_add_le ε r _ _).trans
        (add_le_add le_rfl (carrierRescaled_mass_convolution_le ε Q r A f)))
    _ ≤ 2 * (N f + (1/2 : ℝ≥0∞) * N f) := mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' hprice le_rfl))
    _ = _ := by
      rw [mul_add, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ← two_add_one_eq_three, add_mul, one_mul]

private theorem carrierRescaledNorm_le_ordinary {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (r : ℕ) (v : CylinderL2) : carrierRescaledNorm ε r (fun l k => v (l,k)) ≤
      eLpNorm (cylinderWeightedMode r (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε r (f := fun l k => v (l,k)) (fun l =>
    (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable fun p => ?_
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  let B : ℝ := 1 + (p.1 : ℝ)^2 + ‖p.2‖^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B := by
    dsimp [A, B]
    have h : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖p.2‖)]
  change ‖(↑(A^r) : ℂ) * v p‖ ≤ ‖(↑(B^r) : ℂ) * v p‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hA _),
    Real.norm_of_nonneg (pow_nonneg hB _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAB r) (norm_nonneg _)

/-- A common order-`2*(s+3)` reached rate bound supplies the actual
projected velocity derivative at order `2*r`, uniformly in the cutoff.
The scale loss is explicit and is paid only in this higher-rate price. -/
theorem exists_carrierRescaledNorm_compressedVelocityDerivative_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s r : ℕ} (hsr : 2*r ≤ s) :
    ∃ δ L K : ℝ, 0 < δ ∧ 0 ≤ L ∧ 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q B : ℝ), 0 ≤ B →
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let A := configurationSources s n a u
      ‖A‖ < δ → carrierDividedCoefficientPrice ε Q r (cylinderMassSource M s A) ≤ 1/2 →
      (∀ k, carrierRescaledNorm ε (s+3) (fun l ξ => u (.inr k) (l,ξ)) ≤ ENNReal.ofReal B) →
      let E := K * (ε ^ (2*(s+2)))⁻¹ * B
      carrierRescaledNorm ε r (fun l k => cylinderCompressedField P M s n Q a u (.inr (0,j)) (l,k)) ≤
        3 * ENNReal.ofReal (L * ((ε⁻¹ + |Q|)*E + E^2)) := by
  obtain ⟨δ,L,K,hδ,hL,hK,hF⟩ :=
    exists_carrierOrdinaryWeightedNorm_flatForcing_rescaled_le P (s := s) (m := r) hsr
  refine ⟨δ,L,K,hδ,hL,hK,?_⟩
  intro ε hε hε₁ Q B hB n a u j A hfit hprice hRate E
  exact (carrierRescaledNorm_compressedVelocityDerivative_le P M s n ε Q r a u j hprice).trans
    (mul_le_mul' le_rfl ((carrierRescaledNorm_le_ordinary hε hε₁ r _).trans
      (hF hε hε₁ Q B hB n a u j hfit hRate).1))

end QG.Scalar.Geometry.AuxiliaryPrice
