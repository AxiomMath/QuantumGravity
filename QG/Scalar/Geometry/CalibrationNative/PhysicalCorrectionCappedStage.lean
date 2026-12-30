import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedWeyl
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionDisplacedRemovalPrice
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionInstallation
import QG.Scalar.Geometry.CalibrationNative.PhysicalSpatialPairAssembly
import QG.Scalar.Geometry.CalibrationNative.NativeFractionWindowScale

/-! Registration of the recentered mixed terms on the exact narrow physical pair. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionCappedStage
open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral QG.Scalar.Fields
open NativeAntiWickCoherent NativeCountPair NativeTranslatedPairFit PhysicalEnergyWindow
open PhysicalSpatialPairGraph PhysicalSpatialPairAssembly PhysicalTranslatedMiddle
open PhysicalCorrectionCappedRemoval PhysicalCorrectionInstallation PhysicalCorrectionLabelProduct
open PhysicalCorrectionWeightedLabel PhysicalCorrectionUncutRemoval PhysicalCorrectionVectorCoherent
open PhysicalCorrectionCappedWeyl

variable {H : Hilbert} {ι : Type*}

private theorem weight_measurable (c : Constants) (s : Schedule) (j : ℕ) :
    Measurable (activeWeight c s j) :=
  (measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)

private theorem weight_bounds (c : Constants) (s : Schedule) (j : ℕ) (l : Space3) :
    0 ≤ activeWeight c s j l ∧
      activeWeight c s j l ≤ frequency c l / r j ∧ activeWeight c s j l ≤ activeWeightBound s j :=
  scaledEdge_bounds (s.band j) (show 0 < r j by unfold r; positivity)
    (show 0 ≤ frequency c l by unfold frequency Constants.length; positivity)

set_option maxHeartbeats 950000 in
/-- The two mixed matrix entries on the cap apply to exactly the wide
analysis after the narrow active-energy entrance. The graph assumption
applies to the recentered, translated spatial carrier itself. -/
theorem physical_capped_stage_entries (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (small wide : Plateau) {probe : ι → Amp} {A : RegularCutPairAnalysis H ι}
    (hA : RegularCutPairRealizes S c s j wide probe A)
    {f : Amp} (hf : Amplitude f) (P : DS.Modes)
    {g : MeshSpace P → OneParticleLabel} (hg : Integrable g) :
    let T := small.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    let Narrow (i k : ι) := (A i k).comp T
    let F := S.fock c.hbar
    let C (i k : ι) (u : H.E) (y : Space3) :=
      spatialTranslation S c.hbar y (Narrow i k (S.displacement f u) y)
    let C' (i k : ι) (u : H.E) := displacedAnalysis F f (Narrow i k) u
    ∃ (B R : H.E →L[ℂ] RemovalSpace),
      ‖B‖ ≤ Real.sqrt (2 * wide.edge j) ∧ ‖R‖ ≤ Real.sqrt (activeWeightBound s j) ∧
      (∀ v n, (R v n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
        weightedWave S (activeWeight c s j) (graphInverse F.number 1 v) n) ∧
      ∀ i k u v G, spatialGraphBound F 2 (C' i k u) G →
        ∀ᵐ y : Space3 ∂volume,
          ∃ (z : H.E),
            Graph (F.number.power (2 : ℕ)) (C' i k u y) z ∧
            let fy := DS.translate y f
            let g' := fun q => g (q + label P fy)
            let hg' : Integrable g' := (measurePreserving_add_right volume _).integrable_comp_of_integrable hg
            let a := R (graphInverse F.number 1 z) +
              pure S (weightedLabel
                (weight_measurable c s j) (fun l => (weight_bounds c s j l).2.2)
                (NativePairCoherent.translate_valid y hf)) (C' i k u y)
            let b := B (C i k u y)
            let t := vectorIntegral S P g hg (C i k v y)
            let t' := vectorIntegral S P g' hg' (C' i k v y)
            ⟪b,t⟫_ℂ = ⟪a,t'⟫_ℂ ∧ ⟪t,b⟫_ℂ = ⟪t',a⟫_ℂ := by
  intro T Narrow F C C'
  have hw := weight_measurable c s j
  have hW := weight_bounds c s j
  obtain ⟨R, hR, hWave⟩ := uncutWeightedRemoval_exists S c.hbar hw
    (fun l => (hW l).1) (show 0 ≤ activeWeightBound s j by unfold activeWeightBound; positivity)
    (fun l => (hW l).2.2)
  obtain ⟨B, hB, hC⟩ := physical_correction_removal_exists S c s j wide hA
  refine ⟨B, R, hB, hR, hWave, ?_⟩
  intro i k u v G hGraph
  obtain ⟨Z, hZ, _⟩ := hGraph
  have hMove (y : Space3) (q : H.E) :
      spatialTranslation S c.hbar y q =
        S.displacement (DS.translate y f)
          (spatialTranslation S c.hbar y ((S.displacement f).symm q)) := by
    have he := spatial_displacement F c.quantum hf y ((S.displacement f).symm q)
    change spatialTranslation S c.hbar y (S.displacement f ((S.displacement f).symm q)) = _ at he
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    exact he
  have hU := displacedAnalysis_ae F f (Narrow i k) u
  have hV := displacedAnalysis_ae F f (Narrow i k) v
  filter_upwards [hU, hV, hC i k (T (S.displacement f u)), hZ] with y hu hv hBu hG
  have hMoveU : C i k u y = S.displacement (DS.translate y f) (C' i k u y) := by
    rw [show C' i k u y = _ from hu]
    exact hMove y _
  have hMoveV : C i k v y = S.displacement (DS.translate y f) (C' i k v y) := by
    rw [show C' i k v y = _ from hv]
    exact hMove y _
  have hBu' (n : ℕ) : (B (C i k u y) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
      weightedWave S (activeWeight c s j) (C i k u y) n := hBu n
  refine ⟨Z y, hG, ?_⟩
  rw [hMoveU] at hBu'
  have he := capped_removal_vector_entries S c.quantum P hw (fun l => (hW l).2.2)
    (NativePairCoherent.translate_valid y hf) R B hWave (C' i k u y) (Z y) (C' i k v y) hG hBu' hg
  dsimp only at he ⊢
  rw [hMoveU, hMoveV]
  exact he

/-- The same active-energy entrance is the registered scale-one window.
The fraction carries its registered quadratic count window. -/
theorem canonical_correction_windows {c : Constants} {x : Realized c} {s : Schedule}
    {J : ℝ} {guard : Guard.Cut x s J} (w : QG.Canonical.BH.Windows guard)
    (j : ℕ) (hj : s.floor ≤ j) :
    let S := NativeAntiWickOperator.sectors x.F
    w.energy.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 =
      w.energy.window (w.activeEnergy j) j 1 ∧
    bothSides (w.counts.window x.F.number j ((r j)^2)) (w.Z j) := by
  intro S
  refine ⟨?_, NativeFractionWindowScale.fraction_quadratic_window w j hj⟩
  ext v : 1
  exact transportBounded (active_energy_transport w j) (plateauWindow_borel w.energy j 1) v

end QG.Scalar.Geometry.PhysicalCorrectionCappedStage
