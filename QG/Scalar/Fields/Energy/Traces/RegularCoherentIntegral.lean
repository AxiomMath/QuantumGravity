import QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection
import QG.Scalar.Geometry.Normalization.PriorGaussianCoordinates

/-! Exact coherent integration in ordinary complex mode coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry.PriorGaussian

variable {H : Hilbert} (S : Sectors H) (P : DS.Modes)

private theorem regularComplexLabel_continuous :
    Continuous (complexLabel (m := P.d)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin P.d => ℂ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun z : PhaseLabel P.d =>
    Complex.equivRealProdCLM.symm (z (.inl i), z (.inr i)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply (Sum.inl i : PhaseIndex P.d)).prodMk
      (continuous_apply (Sum.inr i : PhaseIndex P.d)))


private def regularComplexLabelHomeomorph : PhaseLabel P.d ≃ₜ EuclideanSpace ℂ (Fin P.d) where
  toFun := complexLabel
  invFun := realLabel
  left_inv z := by
    funext i
    cases i <;> rfl
  right_inv := complexLabel_realLabel
  continuous_toFun := regularComplexLabel_continuous P
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases i with
    | inl j => exact Complex.continuous_re.comp (PiLp.continuous_apply 2 _ j)
    | inr j => exact Complex.continuous_im.comp (PiLp.continuous_apply 2 _ j)

/-- The weight in the exact coherent operator, with real product Lebesgue measure
on the real and imaginary parts of each complex mode. -/
def regularCoherentWeight (scale : ℝ) (f : EuclideanSpace ℂ (Fin P.d) → ℝ)
    (z : PhaseLabel P.d) : ℝ :=
  f (scale⁻¹ • complexLabel z) / Real.pi ^ P.d


/-- Compact support of the local symbol yields integrability in the exact
scaled phase-space measure. -/
theorem regularCoherentWeight_integrable {scale : ℝ} (hs : scale ≠ 0)
    {f : EuclideanSpace ℂ (Fin P.d) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (regularCoherentWeight P scale f) := by
  let a := (regularComplexLabelHomeomorph P).trans
    (Homeomorph.smulOfNeZero scale⁻¹ (inv_ne_zero hs))
  have hI : Integrable (fun z => f (a z)) :=
    (hf.comp a.continuous).integrable_of_hasCompactSupport (hc.comp_homeomorph a)
  exact hI.div_const _

private theorem regularCoherentColumn_integrable {w : PhaseLabel P.d → ℝ}
    (hw : Integrable w) (v : H.E) :
    Integrable (fun z => w z • regularCoherentProjection S P (complexLabel z) v) := by
  apply (hw.norm.mul_const ‖v‖).mono'
  · exact hw.aestronglyMeasurable.smul
      (((regularCoherentProjection_continuous S P v).comp
        (regularComplexLabel_continuous P)).aestronglyMeasurable)
  · exact ae_of_all _ fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (regularCoherentProjection_norm_apply S P _ v) (norm_nonneg _)

private def regularCoherentIntegralLinear (w : PhaseLabel P.d → ℝ)
    (hw : Integrable w) : H.E →ₗ[ℂ] H.E where
  toFun v := ∫ z, w z • regularCoherentProjection S P (complexLabel z) v
  map_add' v t := by
    simp_rw [map_add, smul_add]
    exact integral_add (regularCoherentColumn_integrable S P hw v)
      (regularCoherentColumn_integrable S P hw t)
  map_smul' c v := by
    change (∫ z, w z • regularCoherentProjection S P (complexLabel z) (c • v)) = _
    simp_rw [map_smul, smul_comm (w _) c]
    exact integral_smul _ _

/-- An ordinary coherent integral on the completed sectors. The hypothesis applies
to the normalized, scaled real-coordinate symbol. -/
def regularCoherentIntegral (w : PhaseLabel P.d → ℝ) (hw : Integrable w) : Op H :=
  (regularCoherentIntegralLinear S P w hw).mkContinuous (∫ z, ‖w z‖) fun v => by
    change ‖∫ z, w z • regularCoherentProjection S P (complexLabel z) v‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono (regularCoherentColumn_integrable S P hw v).norm
      (hw.norm.mul_const ‖v‖) fun z => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (regularCoherentProjection_norm_apply S P _ v) (norm_nonneg _)


theorem regularCoherentIntegral_norm_le_l1 {w : PhaseLabel P.d → ℝ} (hw : Integrable w) :
    ‖regularCoherentIntegral S P w hw‖ ≤ ∫ z, ‖w z‖ := by
  apply LinearMap.mkContinuous_norm_le
  exact integral_nonneg fun _ => norm_nonneg _

theorem regularCoherentIntegral_pair {w : PhaseLabel P.d → ℝ}
    (hw : Integrable w) (u v : H.E) :
    ⟪u, regularCoherentIntegral S P w hw v⟫_ℂ =
      ∫ z, w z • ⟪u, regularCoherentProjection S P (complexLabel z) v⟫_ℂ := by
  change ((innerSL ℂ u).restrictScalars ℝ) (∫ z,
    w z • regularCoherentProjection S P (complexLabel z) v) = _
  rw [← ((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm
    (regularCoherentColumn_integrable S P hw v)]
  simp only [map_smul]
  rfl

theorem regularCoherentIntegral_selfAdjoint {w : PhaseLabel P.d → ℝ}
    (hw : Integrable w) : IsSelfAdjoint (regularCoherentIntegral S P w hw) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (regularCoherentIntegral S P w hw u), regularCoherentIntegral_pair,
    regularCoherentIntegral_pair, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [RCLike.conj_smul, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      (regularCoherentProjection_selfAdjoint S P _).adjoint_eq]

/-- Exact coherent entry, including the spectator factor. -/
theorem regularCoherentIntegral_entry {w : PhaseLabel P.d → ℝ} (hw : Integrable w)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪S.expVec f, regularCoherentIntegral S P w hw (S.expVec g)⟫_ℂ =
      ∫ z, w z • (Complex.exp (pairAmp f (g - P.project g)) *
        Complex.exp (pairAmp f (P.vector (complexLabel z)) +
          pairAmp (P.vector (complexLabel z)) g - (‖complexLabel z‖ ^ 2 : ℝ))) := by
  rw [regularCoherentIntegral_pair]
  simp_rw [regularCoherentProjection_entry S P _ hf hg]

end QG.Scalar.Fields
