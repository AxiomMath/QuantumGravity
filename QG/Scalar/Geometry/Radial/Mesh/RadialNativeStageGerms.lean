import QG.Scalar.Geometry.Radial.Mesh.RadialCompactProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration

/-! Physical overlap on the native stage perturbation germs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private amplitude_translated
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private active_ratio real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_fractionGerm_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- The original finite annular germs are physical and enter every
positive scalar Fourier-Lebesgue L² neighbourhood of their native centre. -/
theorem native_fractionGerm_eventually_scalar_near {n : ℕ} {R : ℝ} {j : ℕ}
    (hR : active R j) {y : Amp} (hy : Amplitude (toAmp units y))
    {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Fin n → ℝ in 𝓝 0,
      let z := native R j (y + ∑ i, p i • toEnergy units (v i))
      Amplitude z ∧ lpNorm (fun k => z k sc - native R j y k sc) 2 volume < ε := by
  let L := R / r j
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (active_ratio R j hR).1
  let w (i : Fin n) := L • dilate L (v i)
  have hw (i : Fin n) : Amplitude (w i) :=
    real_amplitude_smul _ (dilate_valid hL (hv i).1)
  let f (i : Fin n) (k : Space3) := w i k sc
  let B (p : Fin n → ℝ) := ∑ i, |p i| * lpNorm (f i) 2 (volume : Measure Space3)
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by
    apply (show Continuous B by unfold B; fun_prop).tendsto'
    simp [B]
  filter_upwards [hB.eventually (Iio_mem_nhds hε)] with p hp
  refine ⟨native_fractionGerm_amplitude hR hy hv p, ?_⟩
  let z := native R j (y + ∑ i, p i • toEnergy units (v i))
  let c := native R j y
  have hEq : (fun k => z k sc - c k sc) =ᵐ[volume]
      (∑ i, p i • f i) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (Measure.ae_ne (volume : Measure Space3) (0 : Space3))] with k hk
    have hkn : L • k ≠ 0 := hk
    let q := Real.sqrt (units.hbar * ‖L • k‖)
    have hq : 0 < q := Real.sqrt_pos.2 (mul_pos units.quantum (norm_pos_iff.mpr hkn))
    simp only [z, c, f, w, native, ← show L = R / r j from rfl, dilate, toAmp, toEnergy, weightedAmp,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    change L • ((L ^ (3/2 : ℝ) : ℝ) * (q⁻¹ • (y (L • k) sc +
      ∑ i, p i • (q • v i (L • k) sc)))) -
      L • ((L ^ (3/2 : ℝ) : ℝ) * (q⁻¹ • y (L • k) sc)) =
      ∑ i, p i • (L • ((L ^ (3/2 : ℝ) : ℝ) * v i (L • k) sc))
    simp only [← Complex.real_smul, smul_add, Finset.smul_sum, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm q⁻¹ (p i), smul_smul q⁻¹ q, inv_mul_cancel₀ hq.ne', one_smul]
    rw [smul_comm (L ^ (3/2 : ℝ)) (p i), smul_comm L (p i)]
  change lpNorm (fun k => z k sc - c k sc) 2 volume < ε
  rw [show lpNorm (fun k => z k sc - c k sc) 2 volume =
    lpNorm (∑ i, p i • f i) 2 volume from congrArg ENNReal.toReal (eLpNorm_congr_ae hEq)]
  apply lt_of_le_of_lt (lpNorm_sum_le (fun i _ => ((hw i).1 sc).const_smul (p i))
    (by norm_num)) ?_
  change B p < ε at hp
  simpa only [lpNorm_const_smul, Real.norm_eq_abs, coe_nnnorm, B] using hp

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the original annular reference germs, the actual input and every
active projected translate meet the same transported order-six chart.
Rotation uniqueness gives the regular unit end, a positive ADM margin,
and the outer six-mass sphere margin at each of those inputs. -/
theorem continuation_native_stageGerms_transported_margins
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hConv : ∀ z, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0)) :
    ∃ n : ℕ, ∃ probes : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (probes i) ∧ scalar (probes i) = probes i ∧ radialScalar (probes i),
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probes he hp
    ∃ lower > (0 : ℝ), ∀ m (v : Fin m → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ j, active R j →
        ∀ᶠ p : Fin m → ℝ in 𝓝 0,
          let z := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
          Amplitude z ∧ ∀ w : Amp,
            (w = z ∨ ∃ a : Space3, (T j).edge < probePower (T j).probe
              ((T j).project (DS.translate a z)) ∧ w = (T j).project (DS.translate a z)) →
            let q := (T j).radialData w
            let u := toEnergy units q
            let b := dilatedSolve (R / r j) (A.solve t) u
            let ψ := radialFourthRoot b
            Energy.Stationary units u 0 b ∧
              ((∀ U : Space3 ≃ₗᵢ[ℝ] Space3, Energy.Stationary units u 0 (rotatedAux U b) →
                (rotatedAux U b).1.1 = b.1.1) →
                regularSolve q b ψ ∧ lower ≤ mass ψ ∧
                IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
                1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ))) := by
  let I : Set ℝ := {t}
  have ht : t ∈ I := by simp [I]
  obtain ⟨d, hd, lower, hlower, hMargins⟩ :=
    continuation_transported_stage_margins_of_overlap A (I := I) isCompact_singleton
  obtain ⟨n, probes, e, he, hp, hPower⟩ := continuation_select_native_probes A t
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probes he hp
  obtain ⟨c, hc, hChart⟩ := continuation_native_chart_overlap_inverse_power A t S 6 hd
    probes he hp hPower
  obtain ⟨d₀, hd₀, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨C, _, j₀, hMesh⟩ := continuation_compact_stage_scalar_projection A
    (I := I) isCompact_singleton (p := 8) T (by decide) hProject
  let width (j : ℕ) (_ : ℝ) := c / s.band j ^ 7
  have hMesh' := continuation_active_native_mesh_moving_halfWidth A t T
    (fun _ _ => H) width (p := 8) (q := 7) (C := C) hc (by decide)
    (.of_forall fun _ _ _ => le_rfl) (by
      filter_upwards [eventually_ge_atTop j₀, (s.slow s.band (by simp)).1.eventually_ge_atTop H]
        with j hj hBand R hR a ha
      have ha' : ‖a‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t ht R hR a (ha'.trans hBand))
  have hChart' := eventually_active_stage_of_eventually
    (hChart.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  refine ⟨n, probes, e, he, hp, lower, hlower, fun m v hv => ?_⟩
  filter_upwards [hMesh', hChart', hRadius'] with R hM hC hRad j hR
  let L := R / r j
  let center := native R j (A.y t)
  have hL := active_ratio R j hR
  have hCenter : Amplitude center := (continuation_active_native_fourier A t R j hR).1
  have hb : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hwidth : 0 < width j R := div_pos hc (pow_pos hb _)
  let ε := min d₀ (width j R / 2)
  have hε : 0 < ε := lt_min hd₀ (half_pos hwidth)
  filter_upwards [native_fractionGerm_eventually_scalar_near hR (A.lift t).2.2.1 hv hε] with p h
  let z := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
  obtain ⟨hz, hNear⟩ := h
  have hNear₀ : lpNorm (fun k => z k sc - center k sc) 2 volume < d₀ :=
    hNear.trans_le (min_le_left _ _)
  have hNearW : lpNorm (fun k => z k sc - center k sc) 2 volume < width j R / 2 :=
    hNear.trans_le (min_le_right _ _)
  refine ⟨hz, fun w hw => ?_⟩
  have hClose : ∃ a : Space3, Amplitude w ∧
      lpNorm (fun k => w k sc - DS.translate a center k sc) 2 volume < width j R := by
    rcases hw with rfl | ⟨a, ha, rfl⟩
    · refine ⟨0, hz, ?_⟩
      rw [translate_zero_amp]
      exact hNearW.trans (half_lt_self hwidth)
    · have hA := hRad j hR z 0 hz (by simpa only [translate_zero_amp, center, native] using hNear₀)
        a ha
      have hBall : a ∈ Metric.closedBall (0 : Space3) H := by
        simpa only [add_zero] using hA
      have hError := stage_project_translation_error (T j) hz hCenter a
      exact ⟨a, stage_project_amplitude (T j) _, hError.trans_lt
        ((add_lt_add_of_lt_of_le hNearW (hM j hR a hBall)).trans_eq (add_halves (width j R)))⟩
  obtain ⟨a, hAmp, hNear'⟩ := hClose
  exact hMargins t ht (T j) w hAmp L hL (hC j hR w a hAmp hNear').2

end QG.Scalar.Geometry
