import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots

/-! A smooth Cartesian test projects to an annular amplitude. -/

noncomputable section

open MeasureTheory
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry

set_option autoImplicit false

local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

open private annular_profile from QG.Scalar.Fields.Reconstruction.ReadingBasis

theorem stationWaveSlotScreen (V : In)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (j : Component) {f : FourierLp} {g : Space3 → ℂ} (hf : ⇑f =ᵐ[volume] g)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hz : 0 ∉ tsupport g) :
    let z : Amp := fun k => g k • screenCoordinate j k
    ∃ h : Annular z, V (Pi.single j f) = amplitudePoint h.1 ∧
      tsupport z ⊆ tsupport g ∧ normAmp z ≤ ‖f‖ := by
  let z : Amp := fun k => g k • screenCoordinate j k
  have h : Annular z := annular_profile j hg hc hz
  have hProject (k : Space3) :
      radialMeshFibreProjection k (Pi.single j (g k)) = z k := by
    funext a
    unfold radialMeshFibreProjection
    rw [Finset.sum_eq_single j]
    · simp [z]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have hCoord (a : Component) :
      ∀ᵐ k ∂volume, (Pi.single j f : Slots) a k = (Pi.single j (g k) : Fibre) a := by
    by_cases ha : a = j
    · subst a
      filter_upwards [hf] with k hk
      simpa only [Pi.single_eq_same] using hk
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk
      simpa only [Pi.single_eq_of_ne ha, Pi.zero_apply] using hk
  have hSlot : ∀ᵐ k ∂volume, (fun a => (Pi.single j f : Slots) a k) = (Pi.single j (g k) : Fibre) :=
    (ae_all_iff.mpr hCoord).mono fun _ hk => funext hk
  have hRep : frameRep (ampLp z) =ᵐ[volume] z := frameRep_ampLp h.1
  refine ⟨h, ?_, tsupport_smul_subset_left g (screenCoordinate j), ?_⟩
  · apply Subtype.ext
    change (V (Pi.single j f)).val = ampLp z
    apply frameRep_ext
    filter_upwards [hV (Pi.single j f), hSlot, hRep] with k hkV hkSlot hkRep
    rw [hkV, hkSlot, hProject, hkRep]
  · have hEnergy (k : Space3) : (∑ a, ‖z k a‖ ^ 2) ≤ ‖g k‖ ^ 2 := by
      rw [← hProject]
      refine (radialMeshFibreProjection_sum_norm_sq_le k _).trans_eq ?_
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
      · simp
    have hNorm : ∀ᵐ k ∂volume, ‖ampLp z k‖ ≤ ‖f k‖ := by
      filter_upwards [hRep, hf] with k hk hfg
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, hfg]
      change (∑ a, ‖frameRep (ampLp z) k a‖ ^ 2) ≤ ‖g k‖ ^ 2
      rw [hk]
      exact hEnergy k
    rw [← ampLp_norm h.1]
    simp only [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable (ampLp z)) hNorm)

end QG.Scalar.Measurements.Stations
