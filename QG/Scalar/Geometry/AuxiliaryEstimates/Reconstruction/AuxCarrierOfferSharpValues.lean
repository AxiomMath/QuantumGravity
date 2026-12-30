import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferNewtonEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpDecay

/-! Sharp inverse-distance values from the changed physical Newton equation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_scalarVacuumPotential
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceScalarGreen
open private vectorBlockCoeff partialD_vectorVacuumPotential longitudinal_vectorVacuumPotential
  vectorVacuumPotential_smooth norm_vector_linearCombination_le
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSharpDecay
open private radialConstant from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail
open private partialD_add_smooth
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVectorGreenCurrent

private theorem scalarVacuumPotential_green {c : Constants} {a : Aux}
    {V : AuxiliarySlot → Function3} {F : AuxiliarySlot → Vector3}
    (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    (hend : ∀ j, Tendsto (auxiliarySlot a j) (Bornology.cobounded Space3) (𝓝 0))
    (hV : ∀ j, Continuous (V j)) (hVi : ∀ j, Integrable (V j))
    (hF : ∀ j i, ContDiff ℝ 1 (F j i))
    (hFlux : ∀ j i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F j i y‖ ≤ M * (‖y‖ ^ 2)⁻¹)
    (hEq : ∀ j y, divergence (fun i z => physicalVacuumFlux c a z i j + F j i z) y = V j y)
    (j : Bool) (x : Space3) (hx : 0 < ‖x‖) :
    scalarVacuumPotential c a j x =
      -(∫ y, V (j,none) y / (4 * Real.pi * ‖x-y‖)) +
      (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F (j,none) i y) / (4 * Real.pi) := by
  let v := scalarVacuumPotential c a j
  have hs₀ : ContDiff ℝ 2 a.1.1 := ha (false,none)
  have hs₁ : ContDiff ℝ 2 a.2.1 := ha (true,none)
  have he₀ : Tendsto a.1.1 (Bornology.cobounded Space3) (𝓝 0) := hend (false,none)
  have he₁ : Tendsto a.2.1 (Bornology.cobounded Space3) (𝓝 0) := hend (true,none)
  have hv : ContDiff ℝ 2 v := by
    cases j
    · exact (contDiff_const.mul hs₀).add (contDiff_const.mul hs₁)
    · exact contDiff_const.mul hs₀
  have hEnd : Tendsto v (Bornology.cobounded Space3) (𝓝 0) := by
    cases j
    · have h₀ := (tendsto_const_nhds (x := -c.gamma⁻¹)).mul he₀
      have h₁ := (tendsto_const_nhds (x := -2 / c.gamma)).mul he₁
      simpa only [v, scalarVacuumPotential, mul_zero, zero_add] using h₀.add h₁
    · have h := (tendsto_const_nhds (x := -2 / c.gamma)).mul he₀
      simpa only [v, scalarVacuumPotential, mul_zero] using h
  have he (i : Axis) : partialD v i = fun y => physicalVacuumFlux c a y i (j,none) :=
    funext (partialD_scalarVacuumPotential (hs₀.of_le (by decide)) (hs₁.of_le (by decide)) j i)
  exact scalar_newton_with_flux hv hEnd (hF (j,none)) (hV (j,none)) (hVi (j,none))
    (hFlux (j,none)) (fun y => by simpa only [he] using hEq (j,none) y) x hx

private theorem vectorVacuumPotential_green {c : Constants} {a : Aux}
    {V : AuxiliarySlot → Function3} {F : AuxiliarySlot → Vector3}
    {R A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    (hFirst : ∀ y : Space3, R ≤ ‖y‖ → ∀ j,
      ‖auxiliarySlot a j y‖ ≤ A * ‖y‖ ^ (-1 / 2 : ℝ) ∧
        ∀ k, ‖partialD (auxiliarySlot a j) k y‖ ≤ A * ‖y‖ ^ (-3 / 2 : ℝ))
    (hV : ∀ j, Continuous (V j)) (hVi : ∀ j, Integrable (V j))
    (hF : ∀ j i, ContDiff ℝ 1 (F j i))
    (hFlux : ∀ j i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F j i y‖ ≤ M * (‖y‖ ^ 2)⁻¹)
    (hFE : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖F j k y‖ ≤ C * (‖y‖ ^ 2)⁻¹)
    (hEq : ∀ j y, divergence (fun i z => physicalVacuumFlux c a z i j + F j i z) y = V j y)
    (b : Bool) (x : Space3) (hx : 0 < ‖x‖) (i : Axis) :
    vectorVacuumPotential c a b i x =
      -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) * V (b,some j) y) +
      ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) * F (b,some j) k y := by
  let U := vectorVacuumPotential c a b
  have ha₁ (j : AuxiliarySlot) : ContDiff ℝ 1 (auxiliarySlot a j) := (ha j).of_le (by decide)
  have hU : ∀ j, ContDiff ℝ 2 (U j) := vectorVacuumPotential_smooth ha b
  have hLong (y : Space3) (j : Axis) : vectorLap U j y + divergence (F (b,some j)) y = V (b,some j) y := by
    have hSplit (k : Axis) : partialD (fun z => physicalVacuumFlux c a z k (b,some j) + F (b,some j) k z) k y =
        partialD (longitudinal U j k) k y + partialD (F (b,some j) k) k y := by
      simp_rw [← longitudinal_vectorVacuumPotential ha₁ b j k]
      have hLt : ContDiff ℝ 1 (longitudinal U j k) := by
        unfold longitudinal
        exact ((partialD_smooth (m := 1) (hU k) j).add (partialD_smooth (m := 1) (hU j) k)).sub
          (contDiff_const.mul (divergence_smooth hU))
      exact partialD_add_smooth hLt (hF (b,some j) k) k y
    have he := hEq (b,some j) y
    change divergence (fun k z => physicalVacuumFlux c a z k (b,some j) + F (b,some j) k z) y = V (b,some j) y at he
    simp only [divergence, hSplit, Finset.sum_add_distrib] at he
    rw [← longitudinal_div hU]
    exact he
  let L := ‖(vectorBlockCoeff c b).1‖ + ‖(vectorBlockCoeff c b).2‖
  let P := L * A + C
  have hL : 0 ≤ L := by unfold L; positivity
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hL hA) hC
  have hUE (y : Space3) (hy : R ≤ ‖y‖) (j : Axis) :
      ‖U j y‖ ≤ P * ‖y‖ ^ (-1 / 2 : ℝ) ∧
        ∀ k, ‖partialD (U j) k y‖ ≤ P * ‖y‖ ^ (-3 / 2 : ℝ) := by
    have h₀ := hFirst y hy (false,some j)
    have h₁ := hFirst y hy (true,some j)
    refine ⟨?_, fun k => ?_⟩
    · change ‖(vectorBlockCoeff c b).1 * a.1.2 j y +
        (vectorBlockCoeff c b).2 * a.2.2 j y‖ ≤ _
      exact ((norm_vector_linearCombination_le h₀.1 h₁.1).trans_eq (mul_assoc L A _).symm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
    · rw [partialD_vectorVacuumPotential ha₁]
      exact ((norm_vector_linearCombination_le (h₀.2 k) (h₁.2 k)).trans_eq (mul_assoc L A _).symm).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  have hFluxEnd (y : Space3) (hy : R ≤ ‖y‖) (j k : Axis) :
      ‖F (b,some j) k y‖ ≤ P * ‖y‖ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two]
    exact (hFE y hy (b,some j) k).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hL hA)) (by positivity))
  exact longitudinal_newton_with_flux hU (fun j => hV (b,some j)) (fun j => hVi (b,some j))
    (fun j => hF (b,some j)) hLong hP hUE hFluxEnd (fun j => hFlux (b,some j)) x hx i

private theorem scalarVacuum_sharpValues {c : Constants} {a : Aux}
    {f : Bool → Function3} {F : Bool → Vector3} {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hf : ∀ j, Integrable (f j))
    (hTail : ∀ (j : Bool) (x : Space3), T ≤ ‖x‖ → ‖f j x‖ ≤ C / ‖x‖ ^ 3)
    (hF : ∀ j i, Measurable (F j i))
    (hFlux : ∀ j i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F j i y‖ ≤ M * (‖y‖ ^ 2)⁻¹)
    (hGreen : ∀ (j : Bool) (x : Space3), 0 < ‖x‖ →
      scalarVacuumPotential c a j x = -(∫ y, f j y / (4 * Real.pi * ‖x-y‖)) +
        (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F j i y) / (4 * Real.pi)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (x : Space3), 2 * T ≤ ‖x‖ → ∀ j : Bool,
      ‖auxiliarySlot a (j,none) x‖ ≤ C' / ‖x‖ := by
  choose M hM hEnv using hFlux
  let N := 4 * Real.pi
  have hN : 0 < N := by dsimp [N]; positivity
  let V (j : Bool) := N⁻¹ * (2 * (∫ y, ‖f j y‖) + 2 * newtonBallConstant * C)
  let W (j : Bool) (i : Axis) := 6 * radialConstant * M j i
  let L (j : Bool) := V j + (∑ i, W j i) / N
  have hV (j : Bool) : 0 ≤ V j := by dsimp only [V, newtonBallConstant]; positivity
  have hW (j : Bool) (i : Axis) : 0 ≤ W j i := by
    dsimp only [W, radialConstant]
    exact mul_nonneg (by positivity) (hM j i)
  have hL (j : Bool) : 0 ≤ L j :=
    add_nonneg (hV j) (div_nonneg (Finset.sum_nonneg fun i _ => hW j i) hN.le)
  have hP (x : Space3) (hx : 2 * T ≤ ‖x‖) (j : Bool) :
      ‖scalarVacuumPotential c a j x‖ ≤ L j / ‖x‖ := by
    have hp : 0 < ‖x‖ := by linarith
    have hf' : ‖∫ y, f j y / (N * ‖x-y‖)‖ ≤ V j / ‖x‖ := by
      have hv := (scalar_newton_tail hC (hf j)
        (Eventually.of_forall (hTail j)) x hp (by linarith)).2
      have he : newton (f j) x = ∫ y, f j y / (N * ‖x-y‖) := rfl
      rwa [he] at hv
    have hF' (i : Axis) :
        ‖∫ y, scalarFluxKernel i (x-y) * F j i y‖ ≤ W j i / ‖x‖ := by
      have h := (derivative_newton_tail zero_le_one (hM j i) (scalarFluxKernel_measurable i)
        (hF j i) (fun y => by simpa only [one_mul] using norm_scalarFluxKernel_le i y)
        (hEnv j i) x hp).2
      simpa only [mul_one, W] using h
    have hSum : ‖∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F j i y‖ ≤
        (∑ i, W j i) / ‖x‖ := by
      rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hF' i)
    have he : scalarVacuumPotential c a j x = -(∫ y, f j y / (N * ‖x-y‖)) +
        (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F j i y) / N :=
      hGreen j x hp
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_div, Real.norm_of_nonneg hN.le]
    exact (add_le_add hf' (div_le_div_of_nonneg_right hSum hN.le)).trans_eq (by dsimp [L]; ring)
  let C₀ := (c.gamma / 2) * L true
  let C₁ := (c.gamma / 2) * (L false + c.gamma⁻¹ * C₀)
  have hγ : 0 < c.gamma := gamma_pos c
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (hL true)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by positivity)
    (add_nonneg (hL false) (mul_nonneg (inv_nonneg.mpr hγ.le) hC₀))
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun x hx j => ?_⟩
  have hx₀ : 0 < ‖x‖ := by linarith
  have he₀ : a.1.1 x = -(c.gamma / 2) * scalarVacuumPotential c a true x := by
    rw [scalarVacuumPotential]
    field_simp [hγ.ne']
  have he₁ : a.2.1 x = -(c.gamma / 2) *
      (scalarVacuumPotential c a false x + c.gamma⁻¹ * a.1.1 x) := by
    rw [scalarVacuumPotential]
    field_simp [hγ.ne']
    ring
  have ha₀ : ‖a.1.1 x‖ ≤ C₀ / ‖x‖ := by
    rw [he₀, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ c.gamma / 2)]
    exact (mul_le_mul_of_nonneg_left (hP x hx true) (by positivity)).trans_eq (by dsimp [C₀]; ring)
  have ha₁ : ‖a.2.1 x‖ ≤ C₁ / ‖x‖ := by
    rw [he₁, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ c.gamma / 2)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hP x hx false)
      (mul_le_mul_of_nonneg_left ha₀ (inv_nonneg.mpr hγ.le))) (by positivity)).trans_eq
        (by dsimp [C₁]; ring)
  cases j
  · exact ha₀.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₁) hx₀.le)
  · exact ha₁.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀) hx₀.le)

private theorem vectorVacuum_sharpValues {c : Constants} {a : Aux}
    {V : Bool → Axis → Function3} {F : Bool → Axis → Vector3}
    {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hVi : ∀ b j, Integrable (V b j))
    (hTail : ∀ (b : Bool) (j : Axis) (x : Space3), T ≤ ‖x‖ → ‖V b j x‖ ≤ C / ‖x‖ ^ 3)
    (hFlux : ∀ b j k, Measurable (F b j k))
    (hBound : ∀ b j k, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F b j k y‖ ≤ M * (‖y‖ ^ 2)⁻¹)
    (hGreen : ∀ (b : Bool) (x : Space3), 0 < ‖x‖ → ∀ i,
      vectorVacuumPotential c a b i x =
      -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) * V b j y) +
      ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) * F b j k y) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (x : Space3), 2 * T ≤ ‖x‖ → ∀ b i,
      ‖auxiliarySlot a (b,some i) x‖ ≤ C' / ‖x‖ := by
  choose M hM hEnv using hBound
  let C₀ : ℝ := 8 / (32 * Real.pi)
  let C₁ : ℝ := 12 / (32 * Real.pi)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  let L₀ (b : Bool) (j : Axis) := C₀ * (2 * (∫ y, ‖V b j y‖) + 2 * newtonBallConstant * C)
  let L₁ (b : Bool) (j k : Axis) := 6 * radialConstant * C₁ * M b j k
  let L (b : Bool) := (∑ j, L₀ b j) + ∑ j, ∑ k, L₁ b j k
  have hL₀ (b : Bool) (j : Axis) : 0 ≤ L₀ b j := by
    dsimp only [L₀, newtonBallConstant]
    positivity
  have hL₁ (b : Bool) (j k : Axis) : 0 ≤ L₁ b j k := by
    dsimp only [L₁, radialConstant]
    exact mul_nonneg (by positivity) (hM b j k)
  have hL (b : Bool) : 0 ≤ L b :=
    add_nonneg (Finset.sum_nonneg fun j _ => hL₀ b j)
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hL₁ b j k)
  have hP (x : Space3) (hx : 2 * T ≤ ‖x‖) (b : Bool) (i : Axis) :
      ‖vectorVacuumPotential c a b i x‖ ≤ L b / ‖x‖ := by
    have hxp : 0 < ‖x‖ := by linarith
    have hV (j : Axis) : ‖∫ y, longitudinalGreen j i (x-y) * V b j y‖ ≤ L₀ b j / ‖x‖ :=
      (newton_tail hC₀ hC (hVi b j)
      (longitudinalGreen_measurable j i) (norm_longitudinalGreen_le j i)
      (Eventually.of_forall (hTail b j)) x hxp (by linarith)).2
    have hF (j k : Axis) : ‖∫ y, longitudinalGreenGradient j i k (x-y) * F b j k y‖ ≤ L₁ b j k / ‖x‖ :=
      (derivative_newton_tail hC₁ (hM b j k)
      (longitudinalGreenGradient_measurable j i k) (hFlux b j k)
      (norm_longitudinalGreenGradient_le j i k) (hEnv b j k) x hxp).2
    have he : vectorVacuumPotential c a b i x = -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) * V b j y) +
        ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) * F b j k y :=
      hGreen b x hxp i
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hV j))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hF j k)))).trans_eq
      (by simp only [L, Finset.sum_div, add_div])
  let P := L true / 2
  let W := L false / 2 + ‖2 * c.gamma‖ * P
  have hP₀ : 0 ≤ P := div_nonneg (hL true) (by norm_num)
  have hW : 0 ≤ W := add_nonneg (div_nonneg (hL false) (by norm_num)) (mul_nonneg (norm_nonneg _) hP₀)
  refine ⟨P + W,add_nonneg hP₀ hW,fun x hx b i => ?_⟩
  have hxp : 0 < ‖x‖ := by linarith
  have he₀ : a.1.2 i x = (1 / 2 : ℝ) * vectorVacuumPotential c a true i x := by
    simp only [vectorVacuumPotential, vectorBlockCoeff]
    ring
  have he₁ : a.2.2 i x = (1 / 2 : ℝ) * vectorVacuumPotential c a false i x -
      (2 * c.gamma) * a.1.2 i x := by
    simp only [vectorVacuumPotential, vectorBlockCoeff]
    ring
  have hp : ‖a.1.2 i x‖ ≤ P / ‖x‖ := by
    rw [he₀, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (hP x hx true i) (by positivity)).trans_eq (by unfold P; ring)
  cases b
  · exact hp.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hW) hxp.le)
  · change ‖a.2.2 i x‖ ≤ _
    rw [he₁]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hP x hx false i) (by positivity : 0 ≤ (1 / 2 : ℝ)))
      (mul_le_mul_of_nonneg_left hp (norm_nonneg (2 * c.gamma)))
    exact (h.trans_eq (by unfold W; ring)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hP₀) hxp.le)

/-- The physical restarted Newton correction has inverse-distance values
once its first annular estimate prices the old-to-new value and flux
sources on the same slice. The source integrability is spatial Lebesgue. -/
theorem reopenedOffer_sharpValueDecay {c : Constants} {S ξ t : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {A : ℝ → Aux}
    (hv : RestartInput S ξ v) (hAux : ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j))
    (hWeak : CarrierOfferWeakResidual c v Z t A) (θ : ℝ)
    (hOld : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) :
    let a := A θ
    let H₀ := fun x => offerDensityValues (Z θ) (t,x)
    let D₀ := fun x => offerDensityRates c (Z θ) (t,x)
    let H₁ := reopenedOfferValues c v (Z θ) t a
    let D₁ := reopenedOfferRates c v (Z θ) t a
    let V : AuxiliarySlot → Function3 := fun j x =>
      valueSource c (H₁ x) (D₁ x) (D₁ x) j - valueSource c (H₀ x) (D₀ x) (D₀ x) j
    let F : AuxiliarySlot → Vector3 := fun j i x =>
      fluxSource c (H₁ x) (D₁ x) (j,i) - fluxSource c (H₀ x) (D₀ x) (j,i)
    ∀ {R P C : ℝ}, 1 ≤ R → 0 ≤ P → 0 ≤ C →
    (∀ j, Tendsto (auxiliarySlot a j) (Bornology.cobounded Space3) (𝓝 0)) →
    (∀ y : Space3, R ≤ ‖y‖ → ∀ j, ‖auxiliarySlot a j y‖ ≤ P * ‖y‖ ^ (-1 / 2 : ℝ) ∧
      ∀ i, ‖partialD (auxiliarySlot a j) i y‖ ≤ P * ‖y‖ ^ (-3 / 2 : ℝ)) →
    (∀ j, Integrable (V j)) →
    (∀ y : Space3, R ≤ ‖y‖ → ∀ j i,
       ‖V j y‖ ≤ C / ‖y‖ ^ 3 ∧ ‖F j i y‖ ≤ C * (‖y‖ ^ 2)⁻¹) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : Space3), 2 * R ≤ ‖x‖ → ∀ j,
      ‖auxiliarySlot a j x‖ ≤ D / ‖x‖ := by
  intro a H₀ D₀ H₁ D₁ V F R P C hR hP hC hend hFirst hVi hTail
  have hNew := reopenedOfferDensity_regular hOld hv (hAux θ) (hWeak θ).1
  have ha (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot a j) :=
    (hAux θ j).of_le (by decide)
  have hV (j : AuxiliarySlot) : Continuous (V j) :=
    (hNew.newtonSources_regular j).1.sub (hOld.newtonSources_regular j).1
  have hF (j : AuxiliarySlot) (i : Axis) : ContDiff ℝ 1 (F j i) :=
    ((hNew.newtonSources_regular j).2 i).sub ((hOld.newtonSources_regular j).2 i)
  have hEnv (j : AuxiliarySlot) (i : Axis) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F j i y‖ ≤ M * (‖y‖ ^ 2)⁻¹ :=
    exists_ae_inverse_square_majorant (hF j i).continuous hC hR
      (fun y hy => (hTail y hy j i).2)
  have hEq (j : AuxiliarySlot) (y : Space3) :
      divergence (fun i z => physicalVacuumFlux c a z i j + F j i z) y = V j y :=
    reopenedOffer_newtonEquation hv hAux hWeak θ hOld j y
  obtain ⟨Cs,hCs,hs⟩ := scalarVacuum_sharpValues hR hC (fun b => hVi (b,none))
    (fun b y hy => (hTail y hy (b,none) 0).1) (fun b i => (hF (b,none) i).continuous.measurable)
    (fun b => hEnv (b,none)) (scalarVacuumPotential_green ha hend hV hVi hF hEnv hEq)
  obtain ⟨Cv,hCv,hw⟩ := vectorVacuum_sharpValues hR hC (fun b j => hVi (b,some j))
    (fun b j y hy => (hTail y hy (b,some j) 0).1)
    (fun b j k => (hF (b,some j) k).continuous.measurable) (fun b j => hEnv (b,some j))
    (vectorVacuumPotential_green hP hC ha hFirst hV hVi hF hEnv
      (fun y hy j k => (hTail y hy j k).2) hEq)
  refine ⟨max Cs Cv,le_max_of_le_left hCs, fun x hx j => ?_⟩
  have hx₀ : 0 ≤ ‖x‖ := norm_nonneg x
  rcases j with ⟨b, (_ | i)⟩
  · exact (hs x hx b).trans (div_le_div_of_nonneg_right (le_max_left _ _) hx₀)
  · exact (hw x hx b i).trans (div_le_div_of_nonneg_right (le_max_right _ _) hx₀)

end QG.Scalar.Geometry.AuxiliaryPrice
