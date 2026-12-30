import QG.Scalar.Fields.Energy.Traces.RegularCoherentFit
import QG.Scalar.Geometry.CalibrationNative.NativeAntiWickJets

/-! The coherent middle of the installed seed uses the same normalized
Lebesgue measure and Fock columns as the physical anti-Wick contract. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix ContDiff NNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Scalar.Geometry
open PriorGaussian NativeAntiWickCoherent NativeAntiWickBias

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open private regularCoherentColumn_integrable from QG.Scalar.Fields.Energy.Traces.RegularCoherentIntegral

private def regularComplexLabelIsometry (m : ℕ) :
    EuclideanSpace ℝ (PhaseIndex m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) where
  toFun z := complexLabel (WithLp.ofLp z)
  invFun z := WithLp.toLp 2 (realLabel z)
  left_inv z := by
    apply WithLp.ofLp_injective
    funext i
    cases i <;> rfl
  right_inv := complexLabel_realLabel
  map_add' z w := by ext i; rfl
  map_smul' t z := by
    ext i; simp [complexLabel, Complex.ext_iff, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  norm_map' z := by
    have h := complexLabel_norm_sq (WithLp.ofLp z)
    have hz : ‖z‖ ^ 2 = (WithLp.ofLp z) ⬝ᵥ (WithLp.ofLp z) := by
      rw [PiLp.norm_sq_eq_of_L2, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.norm_eq_abs, sq_abs, pow_two]
    rw [← hz] at h
    change ‖complexLabel (WithLp.ofLp z)‖ = ‖z‖
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using congrArg Real.sqrt h

private def regularComplexLabelMeasurableEquiv (m : ℕ) :
    PhaseLabel m ≃ᵐ EuclideanSpace ℂ (Fin m) :=
  (MeasurableEquiv.toLp 2 (PhaseLabel m)).trans (regularComplexLabelIsometry m).toMeasurableEquiv

/-- The real label integral and the intrinsic Lebesgue integral use the
same volume. The change of coordinates has Jacobian one. -/
theorem regularComplexLabel_measurePreserving (m : ℕ) :
    MeasurePreserving (complexLabel (m := m)) :=
  (regularComplexLabelIsometry m).measurePreserving.comp (PiLp.volume_preserving_toLp _)

/-- The actual bounded middle integral satisfies the physical anti-Wick
contract, with the same spectator factor on all exponential columns. -/
theorem regularCoherentIntegral_antiWick {H : Hilbert} (S : Sectors H) (P : DS.Modes)
    (scale : ℝ) (b : MeshSpace P → ℝ)
    (hb : Integrable (regularCoherentWeight P scale (regularFitLocalSymbol P scale b))) :
    DS.antiWick (S.fock 1) P
      (fun w => b (scale⁻¹ • label P w) -
        (scale⁻¹) ^ 2 * regularModeLaplacian P b (scale⁻¹ • label P w))
      (regularCoherentIntegral S P _ hb) := by
  refine ⟨regularCoherentIntegral_selfAdjoint S P hb, ?_⟩
  intro f g hf hg
  let a := Complex.exp (pairAmp f (g - P.project g))
  let k (z : MeshSpace P) :=
    (regularFitLocalSymbol P scale b (scale⁻¹ • z) : ℂ) *
      Complex.exp (pairAmp f (P.vector z) + pairAmp (P.vector z) g -
        (‖z‖ ^ 2 : ℝ)) / (Real.pi : ℂ) ^ P.d
  have hPoint (z : PhaseLabel P.d) :
      regularCoherentWeight P scale (regularFitLocalSymbol P scale b) z •
        ⟪S.expVec f, regularCoherentProjection S P (complexLabel z) (S.expVec g)⟫_ℂ =
      a * k (complexLabel z) := by
    rw [regularCoherentProjection_entry S P _ hf hg]
    simp only [regularCoherentWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, a, k]
    ring
  have hCol :=
    ((innerSL ℂ (S.expVec f)).restrictScalars ℝ).integrable_comp
      (regularCoherentColumn_integrable S P hb (S.expVec g))
  simp only [map_smul] at hCol
  have hAk : Integrable (fun z : PhaseLabel P.d => a * k (complexLabel z)) := by
    exact hCol.congr (ae_of_all _ hPoint)
  have hA : a ≠ 0 := Complex.exp_ne_zero _
  have hK' : Integrable (fun z : PhaseLabel P.d => k (complexLabel z)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hA, one_mul] using hAk.const_mul a⁻¹
  have hPres : MeasurePreserving (regularComplexLabelMeasurableEquiv P.d) :=
    regularComplexLabel_measurePreserving P.d
  have hK : Integrable k :=
    (hPres.integrable_comp_emb (regularComplexLabelMeasurableEquiv P.d).measurableEmbedding).mp hK'
  have hEntry :
      ⟪S.expVec f, regularCoherentIntegral S P _ hb (S.expVec g)⟫_ℂ = a * ∫ z, k z := by
    rw [regularCoherentIntegral_pair S P hb]
    calc
      _ = ∫ z : PhaseLabel P.d, a * k (complexLabel z) :=
        integral_congr_ae (ae_of_all _ hPoint)
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (a * ·) (hPres.integral_comp' k)
  simpa only [k, a, regularFitLocalSymbol, inv_pow, label_vector, Sectors.fock] using
    And.intro hK hEntry


/-- The prescribed heat correction loses exactly two orders of
regularity in the finite coefficient chart. -/
theorem regularModeLaplacian_contDiff (P : DS.Modes) {k : ℕ} {b : MeshSpace P → ℝ}
    (hb : ContDiff ℝ ((k : ℕ∞ω) + 2) b) : ContDiff ℝ k (regularModeLaplacian P b) := by
  have hFirst : ContDiff ℝ ((k : ℕ∞ω) + 1) (fderiv ℝ b) :=
    hb.fderiv_right (by rw [add_assoc, one_add_one_eq_two])
  have hDir (a : MeshSpace P) :
      ContDiff ℝ k (fun z => fderiv ℝ (fun q => fderiv ℝ b q a) z a) :=
    (((hFirst.clm_apply contDiff_const).fderiv_right le_rfl).clm_apply contDiff_const)
  exact contDiff_const.mul (ContDiff.sum fun _ _ => (hDir _).add (hDir _))

/-- Compact supported symbols keep compact support under the actual
ordinary-mode Laplacian. -/
theorem regularModeLaplacian_hasCompactSupport (P : DS.Modes) {b : MeshSpace P → ℝ}
    (hb : HasCompactSupport b) : HasCompactSupport (regularModeLaplacian P b) := by
  apply hb.mono'
  intro z
  contrapose!
  intro hz
  have hZero (a : MeshSpace P) :
      fderiv ℝ (fun q => fderiv ℝ b q a) z a = 0 := by
    have ha : z ∉ tsupport (fun q => fderiv ℝ b q a) :=
      fun h => hz (tsupport_fderiv_apply_subset ℝ a h)
    rw [fderiv_of_notMem_tsupport ℝ ha]
    rfl
  simp [regularModeLaplacian, hZero]

end QG.Scalar.Fields
