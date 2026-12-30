import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledCollar
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledDates

/-! Transverse coefficient collars for the active closed native label set. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativeRadialRatio
open private pair_scalar mesh_pair_translate from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private translate_displacement_zero from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}

/-- Strict probe activity is open before the installed projection. -/
theorem regularHeatScheduledTube_active_open (S : Stage s j) :
    IsOpen {w : MeshSpace S.modes | S.edge < probePower S.probe
      (amplitude S (projectCoefficients S w))} := by
  have hPower : Continuous (fun p => probePower S.probe (amplitude S p)) := by
    unfold probePower
    have hPair (i : Fin S.count) (p : Coeff S) :
        pairAmp (S.probe i) (scalar (amplitude S p)) =
          ∑ l, p l * pairAmp (S.probe i) (S.modes.b l) := by
      rw [pair_scalar (S.probes i).2]
      simpa only [translate_displacement_zero] using mesh_pair_translate S (S.probes i).1.1 p 0
    simp only [hPair]
    apply continuous_finsetSum _
    intro i _
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun l _ => ?_)) _
    exact (continuous_apply l).mul
      (continuous_const : Continuous (fun _ : Coeff S => pairAmp (S.probe i) (S.modes.b l)))
  exact isOpen_lt continuous_const (hPower.comp (projectCoefficients_contDiff S 0).continuous)

/-- Taking the label closure before restricting to strictly active labels
does not enlarge the final closed set of projected active coefficients. -/
theorem regularHeatScheduledTube_active_projected_closure (S : Stage s j)
    (A : Set (MeshSpace S.modes)) :
    let W := {w | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    closure (projectCoefficients S '' (closure A ∩ W)) =
      closure (projectCoefficients S '' (A ∩ W)) := by
  intro W
  refine le_antisymm (closure_minimal ?_ isClosed_closure) ?_
  · exact (image_mono ((regularHeatScheduledTube_active_open S).closure_inter)).trans
      (image_closure_subset_closure_image (projectCoefficients_contDiff S 0).continuous)
  · exact closure_mono (image_mono (inter_subset_inter_left _ subset_closure))

/-- Half-width placement of the actual labels covers a closed four-thickness
collar by open, full-coefficient charts. Each chart uses its original
reference and translates in the original ball. -/
theorem regularHeatScheduledTube_cover (S : Stage s j) {Γ : Type*} (w : Γ → Amp)
    (hw : ∀ γ, Amplitude (w γ)) {A : Set (MeshSpace S.modes)} {H ρ : ℝ} (hρ : 0 < ρ)
    (hPlaced : ∀ v ∈ A,
      S.edge < probePower S.probe (amplitude S (projectCoefficients S v)) →
      ∃ γ, projectCoefficients S v ∈ placedCoefficients S (w γ) H (ρ / 2)) :
    let W := {v | S.edge < probePower S.probe (amplitude S (projectCoefficients S v))}
    let V := closure (projectCoefficients S '' (closure A ∩ W))
    let a := ρ / (16 * ((S.modes.d : ℝ) + 1))
    let U := ⋃ γ, placedCoefficients S (w γ) H ρ
    0 < a ∧ IsOpen U ∧ cthickening (4 * a) V ⊆ U := by
  intro W V a U
  have ha : 0 < a := div_pos hρ (by positivity)
  refine ⟨ha, isOpen_iUnion (fun γ => isOpen_placedCoefficients S (hw γ) H ρ), ?_⟩
  have hV : V = closure (projectCoefficients S '' (A ∩ W)) :=
    regularHeatScheduledTube_active_projected_closure S A
  have hW : 4 * (2 * a) * (S.modes.d : ℝ) ≤ ρ / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [show 4 * (2 * a) * (S.modes.d : ℝ) * 2 =
      ρ * (S.modes.d : ℝ) / ((S.modes.d : ℝ) + 1) by
        dsimp [a]
        field_simp
        ring]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hρ.le])
  have hCollar : cthickening (4 * a) V ⊆
      thickening (4 * (2 * a)) (projectCoefficients S '' (A ∩ W)) := by
    rw [hV, ← thickening_closure]
    exact cthickening_subset_thickening' (by positivity) (by linarith) _
  intro p hp
  have hCover := regularHeatScheduled_thickening_placed S
    (Y := range w) (fun _ ⟨γ, hγ⟩ => hγ ▸ hw γ)
    (η := ρ / 2) (a := 2 * a) (H := H) (ρ := ρ) (by linarith)
    (V := projectCoefficients S '' (A ∩ W)) (fun _ ⟨v, hv, h⟩ => by
      obtain ⟨γ, hγ⟩ := hPlaced v hv.1 hv.2
      exact ⟨w γ, mem_range_self γ, h ▸ hγ⟩)
  obtain ⟨y, ⟨γ, rfl⟩, hγ⟩ := mem_iUnion₂.mp (hCover (hCollar hp))
  exact mem_iUnion.mpr ⟨γ, hγ⟩

/-- If the original placed charts are in the installed tube, the entire
closed collar reads that same tube. An auxiliary chart predicate, such as
the inverse-dilated selected overlap, holds with the original chart index. -/
theorem regularHeatScheduledTube_installed_cover (S : Stage s j) {Γ : Type*} (w : Γ → Amp)
    (hw : ∀ γ, Amplitude (w γ)) {A : Set (MeshSpace S.modes)} {H ρ : ℝ} (hρ : 0 < ρ)
    (hPlaced : ∀ v ∈ A,
      S.edge < probePower S.probe (amplitude S (projectCoefficients S v)) →
      ∃ γ, projectCoefficients S v ∈ placedCoefficients S (w γ) H (ρ / 2))
    (P : Γ → Coeff S → Prop)
    (hChart : ∀ γ, ∀ p ∈ placedCoefficients S (w γ) H ρ, amplitude S p ∈ S.tube ∧ P γ p) :
    let W := {v | S.edge < probePower S.probe (amplitude S (projectCoefficients S v))}
    let V := closure (projectCoefficients S '' (closure A ∩ W))
    let a := ρ / (16 * ((S.modes.d : ℝ) + 1))
    0 < a ∧ ∀ p ∈ cthickening (4 * a) V, ∃ γ, ∃ I : Set (Coeff S),
      IsOpen I ∧ p ∈ I ∧ ∀ q ∈ I, amplitude S q ∈ S.tube ∧ P γ q := by
  intro W V a
  obtain ⟨ha, _, hCover⟩ := regularHeatScheduledTube_cover S w hw hρ hPlaced
  refine ⟨ha, fun p hp => ?_⟩
  obtain ⟨γ, hpγ⟩ := mem_iUnion.mp (hCover hp)
  exact ⟨γ, placedCoefficients S (w γ) H ρ,
    isOpen_placedCoefficients S (hw γ) H ρ, hpγ, hChart γ⟩

end QG.Scalar.Fields
