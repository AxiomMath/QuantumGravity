import QG.Scalar.Measurements.Stations.Rays.StationCutSynthesis
import QG.Scalar.Measurements.Stations.Rays.StationCutExtend
import QG.Scalar.Measurements.Stations.Rays.StationCutIdentify

/-! Bounded synthesis and the compact-test reverse identity on joined cuts. -/

noncomputable section

open Set QG.ScalarModel QG.Boson
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : ℝ}

/-- A second energy weight on the annular input is the dual estimate
for synthesis. The factor of two comes from the canonical skew form. -/
theorem stationJoinedSynthesis (c : Constants) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : amplitudeSpace →L[ℝ] V)
    (hM : 0 ≤ M)
    (h : ∀ f (hf : Annular f), ∀ z : V,
      |B (R (amplitudePoint (stationAnnularEnergy c
        (stationAnnularEnergy c hf)).1)) z| ≤ 2*M * ‖z‖ * normAmp f) :
    ∃ E : V →L[ℝ] amplitudeSpace, (∀ z, ‖E z‖ ≤ M * ‖z‖) ∧
      ∀ z, ∀ f (hf : Annular f),
        B (R (amplitudePoint (stationAnnularEnergy c hf).1)) z =
          -2 * (pairAmp f (toAmp c (frameRep (E z).val))).im := by
  let F : V →ₗ[ℝ] amplitudeSpace →ₗ[ℝ] ℝ :=
    (-(2:ℝ)⁻¹) • (B.compl₁₂ R.toLinearMap LinearMap.id).flip
  have hF (z : V) (y : amplitudeSpace) : F z y = -(2:ℝ)⁻¹ * B (R y) z :=
    rfl
  have price (z : V) (f : Amp) (hf : Annular f) :
      |F z (amplitudePoint (stationAnnularEnergy c (stationAnnularEnergy c hf)).1)| ≤
        M * ‖z‖ * normAmp f := by
    rw [hF, abs_mul, abs_neg, abs_inv, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h f hf z]
  obtain ⟨E,hE,hRead⟩ := stationCutSynthesis c F hM price
  refine ⟨E,hE,fun z f hf => ?_⟩
  rw [← hRead z f hf,hF]
  ring

/-- The graph-density extension and CCR give restriction after synthesis
on an arbitrary zero-exterior cut, including a noncompact interior limit. -/
theorem stationJoinedInverse (c : Constants) (B : V → V → ℝ) (W Z : V → Prop)
    (hB : ∀ w, Continuous (fun z => B z w))
    (hSep : ∀ {x y}, (∀ w, W w → B x w = B y w) → x = y)
    (hDense : ∀ {z}, Z z → z ∈ (Submodule.span ℝ {w | W w ∧ Z w}).topologicalClosure)
    (R : amplitudeSpace →L[ℝ] V)
    (E : V →L[ℝ] amplitudeSpace)
    (hE : ∀ z, ∀ f (hf : Annular f),
        B (R (amplitudePoint (stationAnnularEnergy c hf).1)) z =
          -2 * (pairAmp f (toAmp c (frameRep (E z).val))).im)
    (u : V → Amp)
    (hu : ∀ z, W z → Amplitude (u z))
    (hRead : ∀ z, W z → ∀ f (hf : Annular f),
      B (R (amplitudePoint (stationAnnularEnergy c hf).1)) z =
        -2 * (pairAmp f (u z)).im)
    (hCCR : ∀ z, W z → Z z →
      ∀ w, W w → -2 * (pairAmp (u z) (u w)).im = B z w) :
    ∀ z : V, Z z → R (E z) = z := by
  have onTest (z : V) (hz : W z) (hz₀ : Z z) : R (E z) = z := by
    obtain ⟨hw,hPoint⟩ := stationCutIdentify c (y := E z) (hu z hz) fun f hf =>
      mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) ((hE z f hf).symm.trans (hRead z hz f hf))
    rw [← hPoint]
    apply hSep
    intro w hTest
    have hc : Continuous (fun x => B (R x) w) :=
      (hB w).comp R.continuous
    exact (stationCutExtend c (hu w hTest) hc (hRead w hTest) (hu z hz) hw).trans
      (hCCR z hz hz₀ w hTest)
  let A := R.comp E - ContinuousLinearMap.id ℝ V
  have hKer : Submodule.span ℝ {w : V | W w ∧ Z w} ≤ A.ker := by
    apply Submodule.span_le.mpr
    intro w hw
    exact sub_eq_zero.mpr (onTest w hw.1 hw.2)
  intro z hz
  have he : z ∈ A.ker := closure_minimal hKer A.isClosed_ker (hDense hz)
  exact sub_eq_zero.mp (show R (E z) - z = 0 from he)

end QG.Scalar.Measurements.Stations
