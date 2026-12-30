import QG.Scalar.Laboratory.Controls.LabFramePlancherel

/-! The physical Fourier equivalence on the original forty-position sections. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

open private QG.Scalar.Laboratory.FrameEuclidean QG.Scalar.Laboratory.frameCoordinates QG.Scalar.Laboratory.frameCoordinates_preserving
  QG.Scalar.Laboratory.frameCoordinates_inner QG.Scalar.Laboratory.frame_fourierInv_ae_eq_Lp QG.Scalar.Laboratory.frame_rescale_integral QG.Scalar.Laboratory.frame_toLp_norm_sq
  from QG.Scalar.Laboratory.Controls.LabFramePlancherel

set_option autoImplicit false
set_option maxHeartbeats 750000

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def frameChart :
    Lp V 2 (volume : Measure Forty) ≃ₗᵢ[ℂ] Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ QG.Scalar.Laboratory.frameCoordinates QG.Scalar.Laboratory.frameCoordinates_preserving) <| fun v =>
      ⟨Lp.compMeasurePreserving QG.Scalar.Laboratory.frameCoordinates.symm
        (QG.Scalar.Laboratory.frameCoordinates_preserving.symm QG.Scalar.Laboratory.frameCoordinates) v, by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving QG.Scalar.Laboratory.frameCoordinates.symm
              (QG.Scalar.Laboratory.frameCoordinates_preserving.symm QG.Scalar.Laboratory.frameCoordinates) v)
            QG.Scalar.Laboratory.frameCoordinates_preserving,
          QG.Scalar.Laboratory.frameCoordinates_preserving.quasiMeasurePreserving.ae
            (Lp.coeFn_compMeasurePreserving v (QG.Scalar.Laboratory.frameCoordinates_preserving.symm QG.Scalar.Laboratory.frameCoordinates))]
          with p hp hBack
        change (Lp.compMeasurePreserving QG.Scalar.Laboratory.frameCoordinates _
          (Lp.compMeasurePreserving QG.Scalar.Laboratory.frameCoordinates.symm _ v)) p = v p
        rw [hp]
        change (Lp.compMeasurePreserving QG.Scalar.Laboratory.frameCoordinates.symm _ v) (QG.Scalar.Laboratory.frameCoordinates p) = _
        rw [hBack, Function.comp_apply, MeasurableEquiv.symm_apply_apply]⟩

omit [CompleteSpace V] in
private theorem frameChart_ae (v : Lp V 2 (volume : Measure Forty)) :
    ⇑(frameChart V v) =ᵐ[volume] v ∘ QG.Scalar.Laboratory.frameCoordinates :=
  Lp.coeFn_compMeasurePreserving v QG.Scalar.Laboratory.frameCoordinates_preserving

private def frameScale (q : ℝ) (hq : 0 < q) :
    Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) →ₗᵢ[ℂ] Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) := by
  let f (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) (p : QG.Scalar.Laboratory.FrameEuclidean) :=
    q ^ 60 • v (q • p)
  let hf (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) : MemLp (f v) 2 volume :=
    (QG.Scalar.Laboratory.frame_rescale_integral hq (Lp.memLp v)).1
  let F (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) := (hf v).toLp (f v)
  have hF (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) : ⇑(F v) =ᵐ[volume] f v :=
    (hf v).coeFn_toLp
  let M := Measure.quasiMeasurePreserving_smul (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) hq.ne'
  refine { toFun := F, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro u v
    apply Lp.ext
    filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add (F u) (F v),
      M.ae (Lp.coeFn_add u v)] with p hAdd hu hv hOut hIn
    change F (u + v) p = (F u + F v) p
    rw [hAdd, hOut, Pi.add_apply, hu, hv]
    simp only [f, hIn, Pi.add_apply, smul_add]
  · intro z u
    apply Lp.ext
    filter_upwards [hF (z • u), hF u, Lp.coeFn_smul z (F u), M.ae (Lp.coeFn_smul z u)]
      with p hSmul hu hOut hIn
    change F (z • u) p = (z • F u) p
    rw [hSmul, hOut, Pi.smul_apply, hu]
    simp only [f, hIn, Pi.smul_apply, smul_comm (q ^ 60)]
  · intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖F v‖ ^ 2 = ‖v‖ ^ 2
    rw [show ‖F v‖ ^ 2 = ∫ p, ‖f v p‖ ^ 2 from QG.Scalar.Laboratory.frame_toLp_norm_sq (hf v),
      (QG.Scalar.Laboratory.frame_rescale_integral hq (Lp.memLp v)).2, ← QG.Scalar.Laboratory.frame_toLp_norm_sq (Lp.memLp v),
      Lp.toLp_coeFn]

omit [CompleteSpace V] in
private theorem frameScale_ae (q : ℝ) (hq : 0 < q) (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) :
    ⇑(frameScale V q hq v) =ᵐ[volume] fun p => q ^ 60 • v (q • p) :=
  ((QG.Scalar.Laboratory.frame_rescale_integral hq (Lp.memLp v)).1).coeFn_toLp

omit [CompleteSpace V] in
private theorem frameScale_cancel (q : ℝ) (hq : 0 < q) (v : Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean)) :
    frameScale V q (hq) (frameScale V (q⁻¹) (inv_pos.mpr hq) v) = v := by
  apply Lp.ext
  filter_upwards [frameScale_ae V q hq (frameScale V (q⁻¹) (inv_pos.mpr hq) v),
    (Measure.quasiMeasurePreserving_smul (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) hq.ne').ae
      (frameScale_ae V (q⁻¹) (inv_pos.mpr hq) v)] with p h₁ h₂
  rw [h₁, h₂, smul_smul, smul_smul, ← mul_pow, mul_inv_cancel₀ hq.ne',
    inv_mul_cancel₀ hq.ne', one_pow, one_smul, one_smul]

private def frameScaleEquiv (q : ℝ) (hq : 0 < q) :
    Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) ≃ₗᵢ[ℂ] Lp V 2 (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) :=
  LinearIsometryEquiv.ofSurjective (frameScale V q hq) fun v =>
    ⟨frameScale V (q⁻¹) (inv_pos.mpr hq) v, frameScale_cancel V q hq v⟩

private def frameScaleFactor (c : Constants) (j : ℕ) : ℝ :=
  physicalS j * c.length / (2 * Real.pi)

private theorem frameScaleFactor_pos (c : Constants) (j : ℕ) : 0 < frameScaleFactor c j := by
  unfold frameScaleFactor physicalS Constants.length
  positivity [c.gravity, c.quantum, Real.pi_pos]

variable {c : Constants} (x : Realized c) (j : ℕ)

/-- The forward Fourier transform with the physical normalization and
position coordinates of the forty-leg laboratory frame. -/
def frameFourier : Lp x.H.E 2 (volume : Measure Forty) ≃ₗᵢ[ℂ] Lp x.H.E 2 (volume : Measure Forty) :=
  ((frameChart x.H.E).trans (frameScaleEquiv x.H.E (frameScaleFactor c j)⁻¹
    (inv_pos.mpr (frameScaleFactor_pos c j)))).trans
    ((Lp.fourierTransformₗᵢ QG.Scalar.Laboratory.FrameEuclidean x.H.E).trans (frameChart x.H.E).symm)

private theorem frameFourier_chart (v : Lp x.H.E 2 (volume : Measure Forty)) :
    frameChart x.H.E (frameFourier x j v) =
      𝓕 (frameScale x.H.E (frameScaleFactor c j)⁻¹
        (inv_pos.mpr (frameScaleFactor_pos c j)) (frameChart x.H.E v)) := by
  simp only [frameFourier, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

variable {x j}

private theorem frameFourier_symm_chart (g : Lp x.H.E 2 (volume : Measure Forty)) :
    frameChart x.H.E ((frameFourier x j).symm g) =
      frameScale x.H.E (frameScaleFactor c j) (frameScaleFactor_pos c j)
        ((Lp.fourierTransformₗᵢ QG.Scalar.Laboratory.FrameEuclidean x.H.E).symm (frameChart x.H.E g)) := by
  let q := frameScaleFactor c j
  have hq : 0 < q := frameScaleFactor_pos c j
  let F := Lp.fourierTransformₗᵢ QG.Scalar.Laboratory.FrameEuclidean x.H.E
  let w := F.symm (frameChart x.H.E g)
  have hCancel := frameScale_cancel x.H.E q⁻¹ (inv_pos.mpr hq) w
  simp only [inv_inv] at hCancel
  have he := frameFourier_chart x j ((frameFourier x j).symm g)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  apply (frameScale x.H.E q⁻¹ (inv_pos.mpr hq)).injective
  apply F.injective
  change F (frameScale x.H.E q⁻¹ (inv_pos.mpr hq)
    (frameChart x.H.E ((frameFourier x j).symm g))) =
    F (frameScale x.H.E q⁻¹ (inv_pos.mpr hq) (frameScale x.H.E q hq w))
  rw [hCancel, LinearIsometryEquiv.apply_symm_apply]
  exact he.symm

private theorem frameIntegral_chart (g : Forty → x.H.E) (X : QG.Scalar.Laboratory.FrameEuclidean) :
    (∫ p, positionRow c (physicalS j) p (QG.Scalar.Laboratory.frameCoordinates X) • g p) =
      frameScaleFactor c j ^ 60 • 𝓕⁻ (g ∘ QG.Scalar.Laboratory.frameCoordinates) (frameScaleFactor c j • X) := by
  let q := frameScaleFactor c j
  rw [← QG.Scalar.Laboratory.frameCoordinates_preserving.integral_comp' (f := QG.Scalar.Laboratory.frameCoordinates),
    Real.fourierInv_eq', ← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  have hscale : 2 * Real.pi * q = physicalS j * c.length := by
    dsimp [q, frameScaleFactor]
    field_simp [Real.pi_ne_zero]
  have hphase : cis (physicalS j * c.length * ⟪p, X⟫_ℝ) =
      Complex.exp (↑(2 * Real.pi * ⟪p, q • X⟫_ℝ) * Complex.I) := by
    rw [real_inner_smul_right, ← mul_assoc, hscale, cis, mul_comm Complex.I]
  rw [positionRow, QG.Scalar.Laboratory.frameCoordinates_inner, hphase, mul_smul]
  rfl

/-- On integrable momentum sections, the inverse unitary has the laboratory's
Bochner integral as a representative. -/
theorem frameFourier_symm_toLp_ae {g : Forty → x.H.E} (hg₁ : Integrable g)
    (hg₂ : MemLp g 2 volume) :
    ⇑((frameFourier x j).symm (hg₂.toLp g)) =ᵐ[volume]
      fun X => ∫ p, positionRow c (physicalS j) p X • g p := by
  let q := frameScaleFactor c j
  have hq : 0 < q := frameScaleFactor_pos c j
  let f := g ∘ QG.Scalar.Laboratory.frameCoordinates
  have hf₁ : Integrable f := (QG.Scalar.Laboratory.frameCoordinates_preserving.integrable_comp_emb
    QG.Scalar.Laboratory.frameCoordinates.measurableEmbedding).2 hg₁
  have hf₂ : MemLp f 2 volume := hg₂.comp_measurePreserving QG.Scalar.Laboratory.frameCoordinates_preserving
  let F := Lp.fourierTransformₗᵢ QG.Scalar.Laboratory.FrameEuclidean x.H.E
  let u := (frameFourier x j).symm (hg₂.toLp g)
  have hChart : frameChart x.H.E (hg₂.toLp g) = hf₂.toLp f := by
    apply Lp.ext
    exact (frameChart_ae _ _).trans ((QG.Scalar.Laboratory.frameCoordinates_preserving.quasiMeasurePreserving.ae_eq_comp
      hg₂.coeFn_toLp).trans hf₂.coeFn_toLp.symm)
  have hInv : (𝓕⁻ f) =ᵐ[volume] ⇑(F.symm (hf₂.toLp f)) :=
    QG.Scalar.Laboratory.frame_fourierInv_ae_eq_Lp hf₁ hf₂
  have hU : frameChart x.H.E u = frameScale x.H.E q hq (F.symm (hf₂.toLp f)) := by
    rw [frameFourier_symm_chart, hChart]
  have he : u ∘ QG.Scalar.Laboratory.frameCoordinates =ᵐ[volume]
      fun X => ∫ p, positionRow c (physicalS j) p (QG.Scalar.Laboratory.frameCoordinates X) • g p := by
    filter_upwards [frameChart_ae _ u, frameScale_ae _ q hq (F.symm (hf₂.toLp f)),
      (Measure.quasiMeasurePreserving_smul (volume : Measure QG.Scalar.Laboratory.FrameEuclidean) hq.ne').ae hInv]
      with X h₁ h₂ h₃
    rw [← h₁, hU, h₂, frameIntegral_chart, h₃]
  filter_upwards [(QG.Scalar.Laboratory.frameCoordinates_preserving.symm QG.Scalar.Laboratory.frameCoordinates).quasiMeasurePreserving.ae he]
    with X hX
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hX

/-- The transform of the original position read is the original labelled
momentum read, as an identity in the Lebesgue L² space. -/
theorem frameFourier_atFrame (D : Labels x j) (v : x.H.E) :
    ⇑(frameFourier x j ((QG.Scalar.Laboratory.labels_atFrame_plancherel D v).1.toLp (D.atFrame v))) =ᵐ[volume]
      D.momentum v := by
  have he : (frameFourier x j).symm ((D.reads v).2.1.toLp (D.momentum v)) =
      (QG.Scalar.Laboratory.labels_atFrame_plancherel D v).1.toLp (D.atFrame v) := by
    apply Lp.ext
    exact (frameFourier_symm_toLp_ae (x := x) (j := j) (D.reads v).1 (D.reads v).2.1).trans
      (QG.Scalar.Laboratory.labels_atFrame_plancherel D v).1.coeFn_toLp.symm
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact (D.reads v).2.1.coeFn_toLp

end QG.Scalar.Measurements.Laboratory
