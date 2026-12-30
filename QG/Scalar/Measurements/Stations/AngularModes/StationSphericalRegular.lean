import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGreen
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergyGeometry

/-! Angular continuity and quotient regularity of the original Ward probe. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular oddCurl)
open QG.Canonical.Null (tangentMix)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular

set_option autoImplicit false

theorem stationSpherical_regular {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ (w : Label) (a : QuotientPoint), a ∈ D.patch →
    ∀ v : QuotientPoint,
      (Continuous fun n : Angle =>
        WithLp.toLp 2 (Canonical.Null.tangentMix D (faceWardVariation D w).1 a n.val v)) ∧
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd →
        ContDiffAt ℝ 1 (stationProbeMixed D H j (faceWardVariation D w).1 v) a := by
  intro D E w a ha v
  obtain ⟨J, R, A, hR, hA, hWard⟩ := E.probeGreen w
  rw [← hWard]
  have hPatch : a ∈ P.U ×ˢ P.S := ⟨ha.1, ha.2.1⟩
  have hRow (n : Angle) (i : Axis) : ContDiffAt ℝ 1
      (fun p : FlatFaceRayPoint => tangentMix D (A - R).1 p.1 p.2 v i) (a, n.val) :=
    (P.oddEnergy_smoothRows hχ hz hR hA (a, n.val) hPatch 1).1 v i
  constructor
  · apply (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro n
    exact (hRow n i).continuousAt.comp (f := fun n : Angle => (a, n.val))
      (continuous_const.prodMk continuous_subtype_val).continuousAt
  · intro H j hj
    have hIntegral : ContDiffAt ℝ 1
        (fun p : QuotientPoint => ∫ n : Angle,
          ∑ i, tangentMix D (A - R).1 p n.val v i * oddCurl (H.atMode j) n.val i ∂solid) a :=
      seedTrace_integral_smoothAt (E := fun p =>
        ∑ i, tangentMix D (A - R).1 p.1 p.2 v i * oddCurl (H.atMode j) p.2 i) 1
        (fun n => ContDiffAt.sum fun i _ => (hRow n i).mul
          (((seedOddCurl_contDiffAt H j i n.val).of_le (by decide : (1 : ℕ∞ω) ≤ 3)).comp
            (a, n.val) contDiffAt_snd))
    have hRadius : 0 < a.2 := (D.chart.2.2.2 a ha).2.1
    have hAngular : angular j ≠ 0 := by
      have hDegree : (2 : ℝ) ≤ j.degree := by exact_mod_cast j.high (by simp [hj])
      have : 0 < (j.degree : ℝ) := by linarith
      unfold angular
      positivity
    exact hIntegral.div ((contDiffAt_snd.pow 2).mul contDiffAt_const)
      (mul_ne_zero (pow_ne_zero _ hRadius.ne') hAngular)

end QG.Scalar.Measurements.Stations
