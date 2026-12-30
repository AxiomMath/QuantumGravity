import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation

/-! A compact occupation cover for the scheduled fraction symbol, chosen before the fitted path. -/

noncomputable section

open Metric Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields QG.Scalar.Geometry
  NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover NativeMeshInputSymbol

set_option autoImplicit false

variable {J : ℝ} {s : Schedule} {j : ℕ}

/-- In the occupation ball, keep the inactive labels and the inverse image of the
closed union of half-width reference charts. -/
def lineFractionCover (a : Canonical.BH.Pair J) (S : Stage s j) (R₀ Q : ℝ) :
    Set (MeshSpace S.modes) :=
  let ρ := 1 / s.band j ^ (8 : ℕ)
  closedBall 0 Q ∩
    ({w | probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge} ∪
      projectCoefficients S ⁻¹' closure (⋃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        placedCoefficients S (regularHeatScheduledTubeReference a γ) (s.band j) (ρ / 2)))

/-- A label within the occupation bound enters by inactivity or by half-width placement. -/
theorem lineFractionCover_mem (a : Canonical.BH.Pair J) (S : Stage s j) {R₀ Q : ℝ}
    {w : MeshSpace S.modes} (hw : ‖w‖ ≤ Q)
    (hEntry : probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge ∨
      ∃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        projectCoefficients S w ∈ placedCoefficients S (regularHeatScheduledTubeReference a γ)
          (s.band j) ((1 / s.band j ^ (8 : ℕ)) / 2)) :
    w ∈ lineFractionCover a S R₀ Q := by
  refine ⟨mem_closedBall_zero_iff.mpr hw, ?_⟩
  rcases hEntry with hInactive | ⟨γ, hγ⟩
  · exact Or.inl hInactive
  · exact Or.inr (subset_closure (mem_iUnion.mpr ⟨γ, hγ⟩))

/-- The occupation cover is a closed subset of the compact Euclidean mesh ball. -/
theorem lineFractionCover_compact (a : Canonical.BH.Pair J) (S : Stage s j) (R₀ Q : ℝ) :
    IsCompact (lineFractionCover a S R₀ Q) := by
  unfold lineFractionCover
  apply (isCompact_closedBall _ _).inter_right
  apply IsClosed.union
  · simpa only [compl_ofPred, not_lt] using (regularHeatScheduledTube_active_open S).isClosed_compl
  · exact isClosed_closure.preimage (projectCoefficients_contDiff S 0).continuous

/-- The closed collar of the strictly active projected image lies in the union
of the full-width reference charts. -/
theorem lineFractionCover_active_collar (a : Canonical.BH.Pair J) (S : Stage s j)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (Q : ℝ) :
    let ρ := 1 / s.band j ^ (8 : ℕ)
    let σ := ρ / (16 * ((S.modes.d : ℝ) + 1))
    let V := closure (projectCoefficients S '' {w ∈ lineFractionCover a S R₀ Q |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    0 < σ ∧ cthickening (4 * σ) V ⊆ ⋃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
      placedCoefficients S (regularHeatScheduledTubeReference a γ) (s.band j) ρ := by
  intro ρ σ V
  have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hρ : 0 < ρ := div_pos zero_lt_one (pow_pos hBand _)
  have hσ : 0 < σ := div_pos hρ (by positivity)
  let Y := regularHeatScheduledTubeReference a (s := s) (R₀ := R₀) (j := j)
  let B := ⋃ γ, placedCoefficients S (Y γ) (s.band j) (ρ / 2)
  have hV : V ⊆ closure B := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w, ⟨hw, hActive⟩, rfl⟩
    rcases hw.2 with hInactive | hPlaced
    · exact ((not_le_of_gt hActive) hInactive).elim
    · exact hPlaced
  have hCollar : cthickening (4 * σ) V ⊆ thickening (4 * (2 * σ)) B := by
    rw [← thickening_closure]
    exact (cthickening_subset_of_subset (4 * σ) hV).trans
      (cthickening_subset_thickening' (by positivity) (by linarith) _)
  have hWidth : 4 * (2 * σ) * (S.modes.d : ℝ) ≤ ρ / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [show 4 * (2 * σ) * (S.modes.d : ℝ) * 2 =
      ρ * (S.modes.d : ℝ) / ((S.modes.d : ℝ) + 1) by
        dsimp only [σ]
        field_simp
        ring]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hρ.le])
  have hY (γ : regularHeatScheduledTubeActivationIndex s R₀ j) : Amplitude (Y γ) :=
    NativePlaneLocality.amplitude_native (hR₀.trans_le γ.property.1) j
      ((a.ref γ.val.2.1).evolution.lift _).2.2.1
  have hCover := regularHeatScheduled_thickening_placed S
    (Y := range Y) (fun _ ⟨γ, hγ⟩ => hγ ▸ hY γ)
    (V := B) (H := s.band j) (η := ρ / 2) (ρ := ρ) (a := 2 * σ) (by linarith only [hWidth])
    (fun _ hp => by
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hp
      exact ⟨Y γ, mem_range_self γ, hγ⟩)
  refine ⟨hσ, fun p hp => ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := mem_iUnion₂.mp (hCover (hCollar hp))
  exact mem_iUnion.mpr ⟨γ, hγ⟩

end QG.Scalar.Integration.RegisteredClockBlocks
