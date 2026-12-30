import QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar

/-! Entry into the half-width fraction charts on one translated native plane. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (native)
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture
  NativeCoefficientPlacedCover NativeMeshInputSymbol NativePlaneLocality
open private amplitude_translated normAmp_translate_exact scalar_L2_triangle
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private launchProbePower launchProbeCost launchProbePower_sub_le
  from QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- At a single launch date, the strict scalar mismatch leaves room for
annular perturbations inside the translation ball. The exterior probe gap
keeps all other translates inactive on the same parameter ball. -/
theorem lineFraction_entry {s : Schedule} {j : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) (y w : Amp) (hy : Amplitude (toAmp units y)) (hw : Amplitude w)
    {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i)) :
    let z := native R j y
    let ρ := 1 / s.band j ^ (8 : ℕ)
    lpNorm (fun k => z k sc - w k sc) 2 volume < ρ / 4 →
    (∀ u ∈ closedBall (0 : Space3) (s.band j),
      lpNorm (fun k => S.project (DS.translate u w) k sc - DS.translate u w k sc) 2 volume
        ≤ ρ / 4) →
    (∀ u ∉ closedBall (0 : Space3) (s.band j),
      probePower S.probe (S.project (DS.translate u z)) ≤ S.edge / 2) →
    ∃ b > (0 : ℝ), ∀ p ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
      let a := DS.translate u (nativePlane R j y v p)
      probePower S.probe (S.project a) ≤ S.edge ∨
        projectCoefficients S (label S.modes a) ∈ placedCoefficients S w (s.band j) (ρ / 2) := by
  intro z ρ hMismatch hMesh hTail
  have hz : Amplitude z := amplitude_native hR j hy
  let δ := ρ / 4 - lpNorm (fun k => z k sc - w k sc) 2 volume
  have hNear := nativePlane_scalar_L2_germ hR j hy hv δ (sub_pos.mpr hMismatch)
  let Q := normAmp z
  let C := (R / r j) * ∑ i, normAmp (v i)
  let σ (p : Fin n → ℝ) := C * ‖p‖
  have hσ : Continuous σ := continuous_const.mul continuous_norm
  have hCont : Continuous (fun p => σ p * (2 * Q + σ p) * launchProbeCost S) :=
    (hσ.mul (continuous_const.add hσ)).mul continuous_const
  have hProbe : ∀ᶠ p : Fin n → ℝ in 𝓝 0,
      σ p * (2 * Q + σ p) * launchProbeCost S < S.edge / 2 :=
    hCont.continuousAt (x := 0) (Iio_mem_nhds (by
      simpa only [σ, norm_zero, mul_zero, zero_mul] using half_pos S.edgePositive))
  obtain ⟨d, hd, hSmall⟩ := eventually_nhds_iff_ball.mp (hNear.and hProbe)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro p hp u a
  obtain ⟨⟨hpAmp, hpNear⟩, hpProbe⟩ :=
    hSmall p (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hd)))
  by_cases hu : u ∈ closedBall (0 : Space3) (s.band j)
  · right
    refine ⟨u, hu, ?_⟩
    change lpNorm (fun k =>
      S.project (DS.translate u (nativePlane R j y v p)) k sc - DS.translate u w k sc)
      2 volume < ρ / 2
    have hpz : lpNorm (fun k => nativePlane R j y v p k sc - z k sc) 2 volume < δ := by
      simpa only [z, nativePlane_eq_affine, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero] using hpNear
    have hTriangle := scalar_L2_triangle hpAmp hz hw
    exact (stage_project_translation_error S hpAmp hw u).trans_lt
      (by dsimp only [δ] at hpz; linarith only [hpz, hTriangle, hMesh u hu])
  · left
    let l := label S.modes (DS.translate u z)
    have hLQ : ‖l‖ ≤ Q := by
      simpa only [l, Q, normAmp_translate_exact] using
        label_norm_le S.modes (amplitude_translated hz u)
    obtain ⟨L, hL, hAffine⟩ :=
      native_label_linear_norm_le S.modes hR j hy (fun i => (hv i).1) u
    have hDist : dist (label S.modes a) l ≤ σ p := by
      change dist (label S.modes (DS.translate u (nativePlane R j y v p))) l ≤ σ p
      rw [hAffine, dist_eq_norm]
      change ‖l + L p - l‖ ≤ σ p
      rw [add_sub_cancel_left]
      exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hOsc := launchProbePower_sub_le S (label S.modes a) l hLQ hDist
    change |probePower S.probe (S.project a) - probePower S.probe (S.project (DS.translate u z))|
      ≤ σ p * (2 * Q + σ p) * launchProbeCost S at hOsc
    linarith only [(le_abs_self _).trans hOsc, hpProbe, hTail u hu]

end QG.Scalar.Integration.RegisteredClockBlocks
