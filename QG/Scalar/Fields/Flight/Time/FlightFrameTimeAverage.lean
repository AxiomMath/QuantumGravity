import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false

def flightFrameTimeMix (l : ℝ) (ψ : ℝ → ℝ) (n : ℤ)
    (v w : ℝ → Axis → Space3 → ℝ) (t : ℝ) (i : Axis) (x : Space3) : ℂ :=
  ((v t i x : ℂ) + Complex.I * (w t i x : ℂ)) * (ψ t : ℂ) * fourier n (t : AddCircle l)

set_option maxHeartbeats 800000 in
theorem flight_frame_time_average {l ε : ℝ} (hl : 0 < l) (he : l < ε)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℤ)
    {v w : ℝ → Axis → Space3 → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => v p.1 i p.2)
      (Ioo (-ε) ε ×ˢ Set.univ))
    (hw : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => w p.1 i p.2)
      (Ioo (-ε) ε ×ˢ Set.univ)) :
    (∀ i, ContinuousOn (fun p : ℝ × Angle => flightFrameTimeMix l ψ n v w p.1 i p.2.val)
      (Icc 0 l ×ˢ Set.univ)) ∧
    ∀ i, ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..l, flightFrameTimeMix l ψ n v w t i x) := by
  let J := Ioo (-ε) ε
  have hε := hl.trans he
  have hTime : Icc 0 l ⊆ J := fun t ht =>
    ⟨(neg_lt_zero.mpr hε).trans_le ht.1, ht.2.trans_lt he⟩
  have ofReal : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hFourier : ContDiff ℝ ∞ (fun t : ℝ => fourier n (t : AddCircle l)) := by
    simp_rw [fourier_coe_apply]
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp ((contDiff_const.mul ofReal).div_const _)
  have hMix (i : Axis) : ContDiffOn ℝ ∞
      (fun p : ℝ × Space3 => flightFrameTimeMix l ψ n v w p.1 i p.2) (J ×ˢ univ) :=
    (((ofReal.comp_contDiffOn (hv i)).add (contDiffOn_const.mul (ofReal.comp_contDiffOn (hw i)))).mul
      ((ofReal.comp hψ).comp contDiff_fst).contDiffOn).mul
      (hFourier.comp contDiff_fst).contDiffOn
  refine ⟨?_, ?_⟩
  · intro i
    let lift (p : ℝ × Angle) : ℝ × Space3 := (p.1, p.2.val)
    have hSphere : Continuous lift :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hRange : MapsTo lift (Icc 0 l ×ˢ (univ : Set Angle)) (J ×ˢ (univ : Set Space3)) :=
      fun p hp => ⟨hTime hp.1, mem_univ p.2.val⟩
    change ContinuousOn ((fun p : ℝ × Space3 => flightFrameTimeMix l ψ n v w p.1 i p.2) ∘ lift) _
    exact ContinuousOn.comp (hMix i).continuousOn hSphere.continuousOn hRange
  · intro i
    have hSwap : ContDiffOn ℝ ∞
        (fun p : Space3 × ℝ => flightFrameTimeMix l ψ n v w p.2 i p.1) (univ ×ˢ J) :=
      (hMix i).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => ⟨hp.2, hp.1⟩)
    refine contDiff_infty.mpr fun k => contDiffOn_univ.mp ?_
    exact QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral
      (J := J) isOpen_univ isOpen_Ioo ordConnected_Ioo (contDiffOn_infty.mp hSwap k)
      contDiffOn_const contDiffOn_const
      (fun _ _ => hTime ⟨le_rfl, hl.le⟩) (fun _ _ => hTime ⟨hl.le, le_rfl⟩)

end QG.Scalar.Fields
