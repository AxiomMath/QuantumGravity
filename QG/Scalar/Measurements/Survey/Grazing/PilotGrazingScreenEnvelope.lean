import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFrequencyCompact
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-! Compact envelopes for the cutoff Cartesian screen projection. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Laboratory
open scoped ContDiff SchwartzMap Topology

set_option autoImplicit false

open QG.Boson.TensorTests QG.Scalar.Laboratory.NativePilotAdmission
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

/-- Cut off the projected Fourier components away from zero in a common compact family. -/
theorem pilotGrazingScreenEnvelope {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {χ : Space3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (h0 : χ =ᶠ[𝓝 0] 0) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ {l : ℝ}, 1 ≤ l → ∀ p : Space3,
    ∀ F : Component → 𝓢(Space3, ℂ), (∀ a, F a ∈ U) →
    ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
    ∀ k : Space3, ∀ i j, let z := p + l⁻¹ • k
      faceFlatComplexFourier (G i j) k = (χ z:ℂ) *
        radialMeshFibreProjection z (fun a => faceFlatComplexFourier (F a) k) (tt i j) := by
  let m (i j : Axis) (a : Component) (z : Space3) : ℂ :=
    (χ z : ℂ) * screenCoordinate a z (tt i j)
  have hSmooth (i j : Axis) (a : Component) : ContDiff ℝ ∞ (m i j a) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      refine h0.mono fun z hz => ?_
      change χ z = 0 at hz
      simp only [m, hz, Complex.ofReal_zero, zero_mul]
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hχ.contDiffAt).mul
        (contDiffAt_screenCoordinate a (tt i j) hz)
  have hCompact (i j : Axis) (a : Component) : HasCompactSupport (m i j a) :=
    HasCompactSupport.intro hc fun z hz => by
      simp only [m, image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
  choose W hW hMultiplier using fun (i j : Axis) (a : Component) =>
    pilotGrazingFrequencyCompact hU (hSmooth i j a) (hCompact i j a)
  let sum (u : Component → 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) := ∑ a, u a
  have hSum : Continuous sum := continuous_finsetSum _ fun a _ => continuous_apply a
  let V := ⋃ i : Axis, ⋃ j : Axis, sum '' Set.pi univ (W i j)
  have hV : IsCompact V :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => (isCompact_univ_pi (hW i j)).image hSum
  refine ⟨V, hV, ?_⟩
  intro l hl p F hF
  choose g hg hFourier using fun (i j : Axis) (a : Component) =>
    hMultiplier i j a (F a) (hF a) hl p
  refine ⟨fun i j => sum (g i j), ?_, ?_⟩
  · intro i j
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, g i j, fun a _ => hg i j a, rfl⟩⟩
  · intro k i j z
    calc
      faceFlatComplexFourier (sum (g i j)) k =
          ∑ a, grazingComplexFourier (g i j a) k := by
        simp only [sum, ← grazingComplexFourier_eq_faceFlat, map_sum, _root_.sum_apply]
      _ = (χ z : ℂ) * radialMeshFibreProjection z (fun a => faceFlatComplexFourier (F a) k)
          (tt i j) := by
        rw [radialMeshFibreProjection, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hFourier]
        simp only [m, grazingComplexFourier_eq_faceFlat, z]
        ring

end QG.Scalar.Measurements.Stations
