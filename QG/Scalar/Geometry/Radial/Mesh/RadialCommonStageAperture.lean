import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageGerms
import QG.Scalar.Geometry.Radial.Mesh.RadialCommonStageCalibration

/-! Quantitative active-stage apertures for the same installed native
scalar projection as the fraction witness. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- At one selected date, the actual installed scalar projection gives
a uniform fixed-radius bound on the active relative translations. Every
physical perturbation in one explicit inverse-band scalar Fourier L²
aperture and all of its active projected translates enter the same
prescribed order-`m` chart, with the original recentering and taper. -/
theorem continuation_commonNativeStage_aperture
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (m : ℕ) (hm : m + 2 ≤ 27) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i),
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    ∃ c > (0 : ℝ), ∃ H ≥ (0 : ℝ),
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (z : Amp) (a : Space3), Amplitude z →
      let w := native R j (A.y t)
      let ρ := c / s.band j ^ (m + 1)
      let near := fun u : Amp =>
        let q := toEnergy units ((T j).radialData u)
        SmoothEnergy q ∧ xNorm m (q - toEnergy units (scalar w)) < d
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < ρ →
      near z ∧ ∀ y : Space3, (T j).edge < probePower (T j).probe ((T j).project (DS.translate y z)) →
        y + a ∈ closedBall (0 : Space3) H ∧
        lpNorm (fun k => (T j).project (DS.translate y z) k sc - DS.translate (y + a) w k sc)
          2 volume < 2 * ρ ∧ near ((T j).project (DS.translate y z)) := by
  obtain ⟨n, p, e, he, hp, hPower⟩ := continuation_select_native_probes A t
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  obtain ⟨c₀, hc₀, hChart⟩ := continuation_native_chart_overlap_inverse_power A t S m hd p he hp hPower
  have hConv (z : Amp) (hz : Amplitude z) := stage_scalar_strong_of_native_action T hProject hz
  obtain ⟨d₀, hd₀, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨C, _, j₀, hMesh⟩ := continuation_compact_stage_scalar_projection A
    (I := {t}) isCompact_singleton (p := m + 2) T hm hProject
  let c := min (c₀ / 2) d₀
  have hc : 0 < c := lt_min (half_pos hc₀) hd₀
  let width := fun (j : ℕ) (_ : ℝ) => 2 * c / s.band j ^ (m + 1)
  have hMesh' := continuation_active_native_mesh_moving_halfWidth A t T
    (fun _ _ => H) width (p := m + 2) (q := m + 1) (C := C) (by positivity : 0 < 2 * c)
    (by omega) (.of_forall fun _ _ _ => le_rfl) (by
      filter_upwards [eventually_ge_atTop j₀, (s.slow s.band (by simp)).1.eventually_ge_atTop H]
        with j hj hBand R hR a ha
      have ha' : ‖a‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t (by simp) R hR a (ha'.trans hBand))
  have hChart' := eventually_active_stage_of_eventually
    (hChart.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hBand' : ∀ᶠ R : ℝ in atTop, ∀ j, active R j → 1 ≤ s.band j :=
    eventually_active_stage_of_eventually (((s.slow s.band (by simp)).1.eventually_ge_atTop 1).mono
      fun _ h _ _ => h)
  refine ⟨n, p, e, he, hp, c, hc, H, hH, ?_⟩
  filter_upwards [hMesh', hChart', hRadius', hBand'] with R hM hC hRad hBand j hR z a hz w ρ near hNear
  have hw : Amplitude w := (continuation_active_native_fourier A t R j hR).1
  have hb : 0 < s.band j := zero_lt_one.trans_le (hBand j hR)
  have hρ : 0 < ρ := div_pos hc (pow_pos hb _)
  have hρ₀ : ρ ≤ d₀ := (div_le_self hc.le (one_le_pow₀ (hBand j hR))).trans (min_le_right _ _)
  have hWidth : 2 * ρ ≤ c₀ / s.band j ^ (m + 1) := by
    change 2 * (c / s.band j ^ (m + 1)) ≤ _
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hb.le _)
    linarith only [min_le_left (c₀ / 2) d₀]
  have hNative : (R / r j) • dilate (R / r j) (toAmp units (A.y t)) = w := rfl
  refine ⟨hC j hR z a hz (hNative ▸ hNear.trans_le ((by linarith only [hρ] : ρ ≤ 2 * ρ).trans hWidth)), ?_⟩
  intro y hActive
  have hY := hRad j hR z a hz (hNative ▸ hNear.trans_le hρ₀) y hActive
  have hMeshAt := hM j hR (y + a) hY
  have hHalf : width j R / 2 = ρ := by dsimp only [width, ρ]; ring
  rw [hHalf] at hMeshAt
  have hClose : lpNorm (fun k => (T j).project (DS.translate y z) k sc - DS.translate (y + a) w k sc)
      2 volume < 2 * ρ := by
    have hEstimate := stage_project_translation_error (T j) hz (amplitude_translated hw a) y
    rw [FractionSymbol.translate_add] at hEstimate
    exact hEstimate.trans_lt ((add_lt_add_of_lt_of_le hNear hMeshAt).trans_eq (by ring))
  exact ⟨hY, hClose, hC j hR _ (y + a) (stage_project_amplitude (T j) _)
    (hNative ▸ hClose.trans_le hWidth)⟩

/-- The quantitative order-six aperture on the common native mesh
places every raw and active projected input on the transported selected
stationary chart. The usual conformal rotation condition supplies the
regular radial solve and common ADM and outer-sphere margins there. -/
theorem continuation_commonNativeStage_stationary_aperture
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) :
    ∃ T : ∀ j, Stage s j, (∀ j, (T j).project = (S j).project) ∧
    ∃ c > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∃ lower > (0 : ℝ),
    ∀ᶠ R in atTop, ∀ j, active R j → ∀ (z : Amp) (a : Space3), Amplitude z →
      let w := native R j (A.y t)
      let ρ := c / s.band j ^ 7
      let stationary := fun u : Amp =>
        let q := (T j).radialData u
        let y := toEnergy units q
        let b := dilatedSolve (R / r j) (A.solve t) y
        let ψ := radialFourthRoot b
        Energy.Stationary units y 0 b ∧
          ((∀ U : Space3 ≃ₗᵢ[ℝ] Space3, Energy.Stationary units y 0 (rotatedAux U b) →
            (rotatedAux U b).1.1 = b.1.1) →
            regularSolve q b ψ ∧ lower ≤ mass ψ ∧
            IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
            1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)))
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < ρ →
      stationary z ∧ ∀ y : Space3, (T j).edge < probePower (T j).probe ((T j).project (DS.translate y z)) →
        y + a ∈ closedBall (0 : Space3) H ∧ stationary ((T j).project (DS.translate y z)) := by
  obtain ⟨d, hd, lower, hLower, hMargins⟩ :=
    continuation_transported_stage_margins_of_overlap A (I := {t}) isCompact_singleton
  obtain ⟨n, p, e, he, hp, c, hc, H, hH, hAperture⟩ :=
    continuation_commonNativeStage_aperture A t S hProject 6 (by decide) hd
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  refine ⟨T, fun _ => rfl, c, hc, H, hH, lower, hLower, ?_⟩
  filter_upwards [hAperture] with R hR j hJ z a hz w ρ stationary hNear
  obtain ⟨hRaw, hProjected⟩ := hR j hJ z a hz hNear
  have hL := active_ratio R j hJ
  refine ⟨hMargins t (by simp) (T j) z hz _ hL hRaw.2, fun y hy => ?_⟩
  obtain ⟨hY, _, hPlaced⟩ := hProjected y hy
  exact ⟨hY, hMargins t (by simp) (T j) _ (stage_project_amplitude (T j) _) _ hL hPlaced.2⟩

end QG.Scalar.Geometry
