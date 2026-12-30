import QG.Scalar.Fields.Energy.Traces.RegularEnergyStationaryOrbit

/-! The discrete symmetry cover on the exact installed native stages,
using the original radial chart and the mate-closed selected probes. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open ScalarModel.BH (Schedule active r units)

open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_fractionGerm_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On the unchanged native mesh a mate-closed annular selection supplies
one positive normalizer and one compact set of coherent coordinates for
all four projected discrete symmetry inputs. On the common bounded
translation ball each transformed preparation carries the exact
transported radial stationary action. -/
theorem regularEnergyNativeDiscreteCover_exists
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j) :
    ∃ n : ℕ, ∃ probes : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (probes i) ∧ scalar (probes i) = probes i ∧ radialScalar (probes i),
    (∃ π : Equiv.Perm (Fin n), ∀ i, realMate (probes i) = probes (π i)) ∧
    let T (j : ℕ) := stageWithNativeProbes (nativeRadialPhysicalStage (S j)) (S 0) probes he hp
    ∃ lower > (0 : ℝ), ∃ H ≥ (0 : ℝ),
      ∀ m (v : Fin m → Amp), (∀ i, Annular (v i)) →
        ∀ᶠ R in atTop, ∀ j, active R j →
          ∃ η > (0 : ℝ), ∃ K : Set (EuclideanSpace ℂ (Fin (T j).modes.d)),
            IsCompact K ∧
            (∀ c ∈ K, lower ≤ regularEnergyMeshLocal (T j).modes (T j).mesh
              (regularEnergyNormalization (T j).probe (T j).cutoff) c) ∧
            ∀ p ∈ closedBall (0 : Fin m → ℝ) η, ∀ σ y,
              let z := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
              let w := regularEnergySignMate σ z
              let c := WithLp.toLp 2 (fun i => pairAmp ((T j).modes.b i) (DS.translate y w))
              (y ∈ closedBall (0 : Space3) H → c ∈ K) ∧
              ((T j).edge < probePower (T j).probe ((T j).project (DS.translate y w)) → c ∈ K) ∧
              (y ∈ closedBall (0 : Space3) H →
                let u := toEnergy units ((T j).radialData ((T j).project (DS.translate y z)))
                let u' := toEnergy units ((T j).radialData ((T j).project (DS.translate y w)))
                let a := dilatedSolve (R / r j) (A.solve t) u
                let a' := regularEnergySignMateAux σ a
                Energy.Stationary units u' 0 a' ∧
                  Energy.action units u' 0 a' = Energy.action units u 0 a) := by
  let I : Set ℝ := {t}
  have ht : t ∈ I := by simp [I]
  obtain ⟨d, hd, _, _, hStationary⟩ :=
    continuation_transported_stage_margins_of_overlap A (I := I) isCompact_singleton
  obtain ⟨n, probes, e, he, hp, ⟨π, hMate⟩, hPower⟩ :=
    regularEnergySelectMateClosedNativeProbes A t
  let V (j : ℕ) := nativeRadialPhysicalStage (S j)
  let T (j : ℕ) := stageWithNativeProbes (V j) (S 0) probes he hp
  have hNative (j : ℕ) (w : Amp) : (T j).project w = nativeRadialPhysicalProject s j w := rfl
  have hProject (j : ℕ) (_ : 0 ≤ j) (z : Amp) (_ : Amplitude z) :
      scalar ((T j).project z) = scalar (nativeRadialPhysicalProject s j z) := rfl
  have hConv := fun z hz => stage_scalar_strong_of_native_action T hProject (z := z) hz
  obtain ⟨d₀, hd₀, H, hH, hRadius⟩ :=
    continuation_uniform_active_projected_radius A t (T 0) T (fun _ _ => rfl) (fun _ => rfl) hConv
  obtain ⟨d₁, hd₁, lower, hlower, _, _, hMargin⟩ :=
    continuation_stage_probe_margins A t (T 0) H hPower
  obtain ⟨c, hc, hChart⟩ :=
    continuation_native_chart_overlap_inverse_power A t V 6 hd probes he hp hPower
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
      have ha' : ‖a‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using ha
      exact hMesh j hj t ht R hR a (ha'.trans hBj))
  have hChart' := eventually_active_stage_of_eventually
    (hChart.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hRadius' := eventually_active_stage_of_eventually
    (hRadius.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  have hB' := eventually_active_stage_of_eventually
    ((hBand.eventually_ge_atTop 1).mono fun _ hj _ _ => hj)
  refine ⟨n, probes, e, he, hp, ⟨π, hMate⟩, lower, hlower, H, hH, fun m v hv => ?_⟩
  filter_upwards [hMesh', hChart', hRadius', hB'] with R hM hC hRad hB j hR
  let center := native R j (A.y t)
  let w (p : Fin m → ℝ) := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
  let v' (i : Fin m) := native R j (toEnergy units (v i))
  have hAff (p : Fin m → ℝ) : w p = center + ∑ i, p i • v' i :=
    regularEnergyNative_affine _ _ _ _ _
  have hCenter : Amplitude center := (continuation_active_native_fourier A t R j hR).1
  have hv' (i : Fin m) : Amplitude (v' i) := by
    have hz : Amplitude (toAmp units (0 : Amp)) := by
      have heq : toAmp units (0 : Amp) = 0 := by
        funext k a
        simp [toAmp, weightedAmp]
      rw [heq]
      exact zero_amplitude
    simpa only [v', Fin.sum_univ_one, one_smul, zero_add] using
      native_fractionGerm_amplitude hR hz (v := fun _ : Fin 1 => v i) (fun _ => hv i) (fun _ => 1)
  have hwidth : 0 < width j R := div_pos hc' (pow_pos (zero_lt_one.trans_le (hB j hR)) _)
  let ε := min d₀ (width j R / 2)
  have hε : 0 < ε := lt_min hd₀ (half_pos hwidth)
  obtain ⟨ρ, hρ, hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (native_fractionGerm_eventually_scalar_near hR (A.lift t).2.2.1 hv hε)
  let η := ρ / 2
  have hη : 0 < η := half_pos hρ
  have hnear (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) :=
    hNear p (closedBall_subset_ball (half_lt_self hρ) hpη)
  have hR₀ (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) (y : Space3)
      (ha : (T j).edge < probePower (T j).probe ((T j).project (DS.translate y (w p)))) :
      y ∈ closedBall (0 : Space3) H := by
    obtain ⟨hw, hn⟩ := hnear p hpη
    have hN : lpNorm (fun k => w p k sc - center k sc) 2 volume < d₀ :=
      hn.trans_le (min_le_left _ _)
    have h := hRad j hR (w p) 0 hw
      (by simpa only [translate_zero_amp, center, native] using hN) y ha
    simpa only [add_zero] using h
  have hBound (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) (y : Space3)
      (hy : y ∈ closedBall (0 : Space3) H) :
      lpNorm (fun k => (T j).project (DS.translate y (w p)) k sc - DS.translate y center k sc)
        2 volume < width j R := by
    obtain ⟨hw, hn⟩ := hnear p hpη
    have hN : lpNorm (fun k => w p k sc - center k sc) 2 volume < width j R / 2 :=
      hn.trans_le (min_le_right _ _)
    exact (stage_project_translation_error (T j) hw hCenter y).trans_lt
      ((add_lt_add_of_lt_of_le hN (hM j hR y hy)).trans_eq (add_halves (width j R)))
  have hD (p : Fin m → ℝ) (hpη : p ∈ closedBall (0 : Fin m → ℝ) η) (y : Space3)
      (hy : y ∈ closedBall (0 : Space3) H) :
      lower ≤ normalization (T j).probe (T j).cutoff ((T j).project (DS.translate y (w p))) := by
    have hn := (hBound p hpη y hy).trans_le
      ((div_le_self hc'.le (one_le_pow₀ (hB j hR))).trans (min_le_right _ _))
    exact (hMargin _ (stage_project_amplitude (T j) _) ⟨_, active_ratio R j hR, y, hy, hn⟩).2.2.2
  obtain ⟨K, hK, hKD, hActive⟩ := regularEnergyCompact_signMate_active (T j) π hMate
    center v' hCenter hv' (isCompact_closedBall _ η) H lower
    (fun p hpη y => by simpa only [← hAff p] using hR₀ p hpη y)
    (fun p hpη y hy => by simpa only [← hAff p] using hD p hpη y hy)
  refine ⟨η, hη, K, hK, hKD, fun p hpη σ y => ?_⟩
  have hK' := hActive σ p hpη y
  rw [← hAff p] at hK'
  refine ⟨hK'.1, hK'.2, fun hy => ?_⟩
  let u₀ := (T j).project (DS.translate y (w p))
  have hu₀ := stage_project_amplitude (T j) (DS.translate y (w p))
  have hoverlap := hC j hR u₀ y hu₀ ((hBound p hpη y hy).trans_le
    (div_le_div_of_nonneg_right (min_le_left _ _) (pow_nonneg (zero_le_one.trans (hB j hR)) _)))
  have hs := (hStationary t ht (T j) u₀ hu₀ _ (active_ratio R j hR) hoverlap.2).1
  exact regularEnergyStageProjectedStationary_signMate (T j) (fun w _ => hNative j w)
    π hMate σ (hnear p hpη).1 y hs

end QG.Scalar.Fields
