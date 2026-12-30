import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! The translated cubic on labels with positive energy weights. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Dilation preserves the required positive weight of the laboratory label. -/
theorem broad_cubic_soft (c : Constants) {L : ℝ} (hL : 1 ≤ L) {y : Amp}
    (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • toAmp c y))) := by
  let W := softConcentrationWeight c 255
  let q (k : Space3) := W (L⁻¹ • k)
  have hL₀ := zero_lt_one.trans_le hL
  have hW : Measurable W := by
    change Measurable (softConcentrationWeight c 255)
    unfold softConcentrationWeight
    fun_prop
  have hW₀ (k : Space3) : 0 ≤ W k := by dsimp only [W, softConcentrationWeight]; positivity
  have hDom (k : Space3) : |q k| ≤ 1 * |W k| := by
    rw [abs_of_nonneg (hW₀ (L⁻¹ • k)), abs_of_nonneg (hW₀ k), one_mul]
    have hNorm : ‖L⁻¹ • k‖ ≤ ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hL)
    dsimp only [q, W, softConcentrationWeight]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hNorm) _)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hNorm c.quantum.le))
      (Real.sqrt_nonneg _) (by positivity)
  have hPull : Amplitude (weightAmp q (toAmp c y)) :=
    (weightAmp_budget hf (hW.comp (measurable_const_smul L⁻¹))
      (softLabel_unscaled c hy 255).1 zero_le_one hDom).1
  have hScaled : Amplitude (weightAmp q (L • toAmp c y)) := by
    rw [weightAmp_real_smul]
    exact line_valid hPull L
  have hEq : weightAmp W (dilate L (L • toAmp c y)) =
      dilate L (weightAmp q (L • toAmp c y)) := by
    funext k j
    have hk : L⁻¹ • (L • k) = k := by rw [smul_smul, inv_mul_cancel₀ hL₀.ne', one_smul]
    simp only [weightAmp, dilate, Pi.smul_apply, smul_eq_mul, q, hk]
    ring
  rw [hEq]
  exact dilate_valid hL₀ hScaled

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f)

/-- The translation identity uses the positive laboratory weight to put
the displaced vector in the domain of the cubic graph. -/
theorem broad_cubic_translation
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))))
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy)
    {G : Spectrum completedHilbert}
    (hG : Stone G (fun t => completedSectors.displacement (t • newtonCubicVelocity C w i hL hf)))
    {z : completedHilbert.E} (hz : Graph G.operator v.val z) :
    let S := completedSectors
    let D := S.scaling L
    let U := (S.displacement (L • f)).trans D
    let u := newtonCubicScaled c hL v
    let T := newtonCubicShell C w i
    let Q := newtonCubicQuadratic C w i hL hf
    ∃ h : U v.val ∈ (idealColourEnergyPower S c).domain,
      T ⟨U v.val,h⟩ = U (D.symm (T u) + newtonCubicScalar C w i L f • v.val +
        (D.symm (Q u) - c.hbar • z)) := by
  intro S D U u T Q
  obtain ⟨_, _, bands⟩ := newton_cubic_bands C w
  obtain ⟨graph, self, symbol, _⟩ := bands i
  have hL₀ := zero_lt_one.trans_le hL
  let X := dilate L (L • f)
  have hX : Amplitude X := dilate_valid hL₀ (line_valid hf L)
  let g := idealColourVelocity S c (newtonCubicBlock C w i) hX
  have hg : Amplitude g := idealColourVelocity_amplitude S c _ hX
  obtain ⟨F, hF⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  have hScaled := newton_cubic_stone_scale S hL₀ hg hF hG hz
  have hU (y : completedHilbert.E) : U y = S.displacement X (D y) :=
    S.scaling_displacement hL₀ (line_valid hf L) y
  obtain ⟨_, _, hDomain⟩ := idealColourDisplacement_graph S c hX hW 1
  obtain ⟨hShift, _⟩ := hDomain u
  have hMem : U v.val ∈ (idealColourEnergyPower S c).domain := by
    rw [hU, ← one_smul ℝ X]
    exact hShift
  obtain ⟨a, ha, hEq⟩ := idealColourQuadratic_cancel S c T hX hW graph symbol hg hF
    (idealColourSymbol_self_real S self X) (fun ha hb => idealColourVelocity_symbol S c self hX ha hb) u
  rw [graphUnique ha hScaled, idealColourConjugated_apply S c T hX hW 1 u hShift,
    ← newton_cubic_quadratic_eq C w i hL hf hW,
    show (-1/c.hbar : ℝ)⁻¹ = -c.hbar by rw [inv_div]; ring] at hEq
  have hInput : (⟨U v.val, hMem⟩ : (idealColourEnergyPower S c).domain) =
      ⟨S.displacement ((1 : ℝ) • X) (u : completedHilbert.E), hShift⟩ :=
    Subtype.ext ((hU v.val).trans (congrArg (fun g => S.displacement g (u : completedHilbert.E))
      (one_smul ℝ X).symm))
  refine ⟨hMem, ?_⟩
  rw [hInput, hU]
  apply (S.displacement ((1 : ℝ) • X)).symm.injective
  rw [hEq, one_smul, LinearIsometryEquiv.symm_apply_apply, map_add, map_add, map_sub,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    map_real_smul D D.continuous, map_real_smul D D.continuous, neg_smul]
  change T u + newtonCubicScalar C w i L f • D v.val + -(c.hbar • D z) + Q u = _
  abel

end QG.Scalar.Dynamics.Radiation
