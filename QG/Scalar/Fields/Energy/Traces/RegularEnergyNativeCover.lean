import QG.Scalar.Fields.Energy.Traces.RegularEnergyActiveCoordinates
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeStageGerms

/-! The open order-six chart and positive normalization on a compact set of
actual projected translations, including the closed activation threshold. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open ScalarModel.BH (Schedule active r units)

open private amplitude_translated scalar_L2_eq_dist
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_fractionGerm_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection
open private modeVector_pair from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private theorem regularEnergyScalarModes_continuous (D : DS.Modes) :
    Continuous (fun z : EuclideanSpace ℂ (Fin D.d) => ampLp (scalar (D.vector z))) := by
  have h (z : EuclideanSpace ℂ (Fin D.d)) :
      scalar (D.vector z) = ∑ i, z i • scalar (D.b i) := by
    funext k a
    cases a <;> simp [scalar, DS.Modes.vector]
  simp_rw [h]
  have hsum (z : EuclideanSpace ℂ (Fin D.d)) :
      ampLp (∑ i, z i • scalar (D.b i)) = ∑ i, z i • ampLp (scalar (D.b i)) := by
    rw [ampLp_sum _ _ (fun i => amplitude_smul _ (amplitude_scalar_part (D.valid i)))]
    exact Finset.sum_congr rfl fun i _ => ampLp_smul (z i) (amplitude_scalar_part (D.valid i))
  simp_rw [hsum]
  exact continuous_finsetSum _ fun i _ =>
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin D.d => ℂ) i).continuous.smul continuous_const

private theorem regularEnergyStageNear_isOpen {s : Schedule} {j : ℕ} (S : Stage s j)
    {center : Amp} (hc : Amplitude center) (H d : ℝ) :
    IsOpen {z : EuclideanSpace ℂ (Fin S.modes.d) | ∃ a ∈ closedBall (0 : Space3) H,
      lpNorm (fun k => S.project (S.modes.vector z) k sc - DS.translate a center k sc)
        2 volume < d} := by
  have hproj (z : EuclideanSpace ℂ (Fin S.modes.d)) :
      S.project (S.modes.vector z) = S.modes.vector (regularEnergyMeshCoordinates S.modes S.mesh z) := by
    simp only [Stage.project, meshProject, modeVector_pair]
    rfl
  have hf : Continuous (fun z : EuclideanSpace ℂ (Fin S.modes.d) =>
      ampLp (scalar (S.project (S.modes.vector z)))) := by
    simp_rw [hproj]
    exact (regularEnergyScalarModes_continuous S.modes).comp
      (regularEnergyMeshCoordinates S.modes S.mesh).continuous
  have heq : {z : EuclideanSpace ℂ (Fin S.modes.d) | ∃ a ∈ closedBall (0 : Space3) H,
        lpNorm (fun k => S.project (S.modes.vector z) k sc - DS.translate a center k sc)
          2 volume < d} =
      ⋃ a : closedBall (0 : Space3) H,
        (fun z => ampLp (scalar (S.project (S.modes.vector z)))) ⁻¹'
          ball (ampLp (scalar (DS.translate a center))) d := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_ball, Subtype.exists]
    apply exists_congr
    intro a
    rw [scalar_L2_eq_dist (stage_project_amplitude S _) (amplitude_translated hc a)]
    exact exists_prop.symm
  rw [heq]
  exact isOpen_iUnion fun _ => isOpen_ball.preimage hf

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For the probes selected on the native meshes, every sufficiently late
active dyad and every sufficiently small closed annular parameter ball has a
compact set covering the active coherent coordinates. The same open order-six
chart covers all translations in the fixed spatial ball, including the closed
activation threshold, and the exact Lebesgue normalization is bounded below
on this chart. Stationarity is for the transported scalar preparation. -/
theorem regularEnergyNativeCover_exists
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    {j₁ : ℕ}
    (hProject : ∀ j ≥ j₁, ∀ z, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hConv : ∀ z, Amplitude z →
      Tendsto (fun j => normAmp (scalar ((S j).project z) - scalar z)) atTop (𝓝 0)) :
    ∃ n : ℕ, ∃ probes : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (probes i) ∧ scalar (probes i) = probes i ∧ radialScalar (probes i),
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probes he hp
    ∃ lower > (0 : ℝ), ∃ H ≥ (0 : ℝ),
      ∀ m (v : Fin m → Amp), (∀ i, Annular (v i)) →
        ∀ᶠ R in atTop, ∀ j, active R j →
          ∃ η > (0 : ℝ), ∃ K U : Set (EuclideanSpace ℂ (Fin (T j).modes.d)),
          IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧
          (∀ p ∈ closedBall (0 : Fin m → ℝ) η, ∀ a : Space3,
            let w := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
            let z := WithLp.toLp 2 (fun i => pairAmp ((T j).modes.b i) (DS.translate a w))
            (a ∈ closedBall (0 : Space3) H → z ∈ U) ∧
            ((T j).edge < probePower (T j).probe ((T j).project (DS.translate a w)) → z ∈ K)) ∧
          ∀ z ∈ U, let w := (T j).project ((T j).modes.vector z)
            let u := toEnergy units ((T j).radialData w)
            lower ≤ regularEnergyMeshLocal (T j).modes (T j).mesh
              (regularEnergyNormalization (T j).probe (T j).cutoff) z ∧
            SmoothEnergy u ∧ Energy.Stationary units u 0 (dilatedSolve (R / r j) (A.solve t) u) := by
  let I : Set ℝ := {t}
  have ht : t ∈ I := by simp [I]
  obtain ⟨d, hd, _, _, hStationary⟩ :=
    continuation_transported_stage_margins_of_overlap A (I := I) isCompact_singleton
  obtain ⟨n, probes, e, he, hp, hPower⟩ := continuation_select_native_probes A t
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probes he hp
  obtain ⟨d₀, hd₀, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨d₁, hd₁, lower, hlower, _, _, hMargin⟩ :=
    continuation_stage_probe_margins A t (T 0) H hPower
  obtain ⟨c, hc, hChart⟩ :=
    continuation_native_chart_overlap_inverse_power A t S 6 hd probes he hp hPower
  obtain ⟨C, _, j₀, hMesh⟩ := continuation_compact_stage_scalar_projection A
    (I := I) isCompact_singleton (p := 8) T (by decide) hProject
  let c' := min c d₁
  have hc' : 0 < c' := lt_min hc hd₁
  let width (j : ℕ) (_ : ℝ) := c' / s.band j ^ 7
  have hBand := (s.slow s.band (by simp)).1
  have hMesh' := continuation_active_native_mesh_moving_halfWidth A t T
    (fun _ _ => H) width (p := 8) (q := 7) (C := C) hc' (by decide)
    (.of_forall fun _ _ _ => le_rfl) (by
      filter_upwards [eventually_ge_atTop j₀, hBand.eventually_ge_atTop H]
        with j hj hBj R hR a ha
      have ha' : ‖a‖ ≤ H := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t ht R hR a (ha'.trans hBj))
  have hChart' := eventually_active_stage_of_eventually
    (hChart.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hB' := eventually_active_stage_of_eventually
    ((hBand.eventually_ge_atTop 1).mono fun _ hj _ _ => hj)
  refine ⟨n, probes, e, he, hp, lower, hlower, H, hH, fun m v hv => ?_⟩
  filter_upwards [hMesh', hChart', hRadius', hB'] with R hM hC hRad hB j hR
  let center := native R j (A.y t)
  have hCenter : Amplitude center := (continuation_active_native_fourier A t R j hR).1
  have hwidth : 0 < width j R := div_pos hc' (pow_pos (zero_lt_one.trans_le (hB j hR)) _)
  let ε := min d₀ (width j R / 2)
  have hε : 0 < ε := lt_min hd₀ (half_pos hwidth)
  obtain ⟨ρ, hρ, hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (native_fractionGerm_eventually_scalar_near hR (A.lift t).2.2.1 hv hε)
  let η := ρ / 2
  have hη : 0 < η := half_pos hρ
  let D := (T j).modes
  let U : Set (EuclideanSpace ℂ (Fin D.d)) := {z | ∃ a ∈ closedBall (0 : Space3) H,
    lpNorm (fun k => (T j).project (D.vector z) k sc - DS.translate a center k sc)
      2 volume < width j R}
  have hU : IsOpen U := regularEnergyStageNear_isOpen (T j) hCenter H (width j R)
  have hnear (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) :=
    hNear p (closedBall_subset_ball (half_lt_self hρ) hpη)
  have hR₀ (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) (a : Space3) :
      let w := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
      (T j).edge < probePower (T j).probe ((T j).project (DS.translate a w)) →
      a ∈ closedBall (0 : Space3) H := by
    let w := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
    intro w' hActive
    obtain ⟨hw, hNear⟩ := hnear p hpη
    have hNear₀ : lpNorm (fun k => w k sc - center k sc) 2 volume < d₀ :=
      hNear.trans_le (min_le_left _ _)
    have ha := hRad j hR w 0 hw
      (by simpa only [translate_zero_amp, center, native] using hNear₀) a hActive
    simpa only [add_zero] using ha
  have hCover (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η)
      (a : Space3) (ha : a ∈ closedBall (0 : Space3) H) :
      let w := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
      WithLp.toLp 2 (fun i => pairAmp (D.b i) (DS.translate a w)) ∈ U := by
    let w := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
    obtain ⟨hw, hNear⟩ := hnear p hpη
    have hNear' : lpNorm (fun k => w k sc - center k sc) 2 volume < width j R / 2 :=
      hNear.trans_le (min_le_right _ _)
    have heq : (T j).project (D.vector (WithLp.toLp 2 (fun i => pairAmp (D.b i)
        (DS.translate a w)))) = (T j).project (DS.translate a w) :=
      regularMesh_project_modes D (T j).mesh _
    refine ⟨a, ha, ?_⟩
    rw [heq]
    exact (stage_project_translation_error (T j) hw hCenter a).trans_lt
      ((add_lt_add_of_lt_of_le hNear' (hM j hR a ha)).trans_eq (add_halves (width j R)))
  have hV (i : Fin m) : Amplitude (native R j (toEnergy units (v i))) := by
    have hz : Amplitude (toAmp units (0 : Amp)) := by
      have heq : toAmp units (0 : Amp) = 0 := by
        funext k a
        simp [toAmp, weightedAmp]
      rw [heq]
      exact zero_amplitude
    simpa only [Fin.sum_univ_one, one_smul, zero_add] using
      native_fractionGerm_amplitude hR hz (v := fun _ : Fin 1 => v i) (fun _ => hv i) (fun _ => 1)
  obtain ⟨K, hK, hKU, hActive⟩ := regularEnergyCompact_active_native (T j) R
    (A.y t) (fun i => toEnergy units (v i)) hCenter hV
    (isCompact_closedBall _ η) H hR₀ (fun p hp a ha _ => hCover p hp a ha)
  refine ⟨η, hη, K, U, hK, hU, hKU,
    fun p hp a => ⟨fun ha => hCover p hp a ha, hActive p hp a⟩, ?_⟩
  intro z hz
  obtain ⟨a, ha, hClose⟩ := hz
  let w := (T j).project (D.vector z)
  have hw := stage_project_amplitude (T j) (D.vector z)
  have hClose₁ : lpNorm (fun k => w k sc - DS.translate a center k sc) 2 volume < d₁ := by
    refine hClose.trans_le ?_
    exact (div_le_self hc'.le (one_le_pow₀ (hB j hR))).trans (min_le_right _ _)
  have hn := (hMargin w hw ⟨R / r j, active_ratio R j hR, a, ha, hClose₁⟩).2.2.2
  have hOverlap := hC j hR w a hw
    (hClose.trans_le (div_le_div_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (zero_le_one.trans (hB j hR)) _)))
  refine ⟨?_, hOverlap.1, (hStationary t ht (T j) w hw (R / r j) (active_ratio R j hR) hOverlap.2).1⟩
  change lower ≤ regularEnergyNormalization (T j).probe (T j).cutoff w
  rw [regularEnergyNormalization_eq_stage]
  exact hn

end QG.Scalar.Fields
