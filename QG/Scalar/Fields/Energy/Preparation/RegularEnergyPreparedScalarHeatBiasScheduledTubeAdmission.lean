import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioCharts
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubePlacedBudget

/-! Install the two placed activation families in one native scalar tube. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- The actual placed amplitudes from both activation families.
Placement keeps the original scalar Fourier norm and includes the
full ambient coefficient chart on the installed mesh. -/
def regularHeatScheduledTubePlacedAmplitudes {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) (j : ℕ) (R₀ X ρ : ℝ) : Set Amp :=
  {z | Amplitude z ∧ ∃ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
    ∃ x ∈ closedBall (0 : Space3) X,
      lpNorm (fun k => z k sc - DS.translate x (regularHeatScheduledTubeReference a γ) k sc) 2 volume < ρ}

private theorem regularHeatScheduledTube_area_and_root_eq
    {q : Amp} {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hS : ScalarOnly (toEnergy units q)) (hRadial : radialScalar q)
    (hMass : 0 < mass ψ₁) :
    mass ψ₁ = mass ψ₂ ∧
      areaMass q a₁ ψ₁ (sSup (sixSphere ψ₁)) = areaMass q a₂ ψ₂ (sSup (sixSphere ψ₂)) := by
  obtain ⟨hψ, hM, hK⟩ := regularSolve_radial_observables_eq h₁ h₂ hS hRadial
  have hRoot : sixSphere ψ₁ = sixSphere ψ₂ := by
    ext r
    change (0 < r ∧ areaRadius ψ₁ r = 6 * mass ψ₁) ↔
      (0 < r ∧ areaRadius ψ₂ r = 6 * mass ψ₂)
    constructor
    · rintro ⟨hr, he⟩
      exact ⟨hr, by simpa only [areaRadius, hψ hr.le, hM] using he⟩
    · rintro ⟨hr, he⟩
      exact ⟨hr, by simpa only [areaRadius, hψ hr.le, hM] using he⟩
  let r := sSup (sixSphere ψ₁)
  have hr : 0 < r := (regularSolve_outerSixSphere h₁ hMass).1.1.1
  have hEq : areaRadius ψ₁ =ᶠ[𝓝 r] areaRadius ψ₂ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp only [areaRadius, hψ (mem_Ici.mpr (mem_Ioi.mp ht).le)]
  refine ⟨hM, ?_⟩
  rw [← hRoot]
  change areaMass q a₁ ψ₁ r = areaMass q a₂ ψ₂ r
  simp only [areaMass, hEq.eq_of_nhds, hEq.deriv_eq, hψ hr.le, hK hr]

/-- Use the same installed modes, matrix, probes, taper and cutoff for
the union of the two placed activation tubes. The selected solve can
come from either compact slab. Regular-solve agreement preserves the
old local read on its common valid tube. -/
theorem regularHeatScheduledTube_install_activation_charts {J : ℝ} (a : QG.Canonical.BH.Pair J) :
    ∃ ε lower : ℕ → Bool → ℝ, (∀ n i, 0 < ε n i ∧ 0 < lower n i) ∧
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {R₀ X ρ H l : ℝ},
        0 < H → 0 < l →
        (∀ (γ : regularHeatScheduledTubeActivationIndex s R₀ j),
          (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
            regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1) →
        (∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j, ∀ z : Amp, Amplitude z →
          ∀ x ∈ closedBall (0 : Space3) X,
          lpNorm (fun k => z k sc -
            DS.translate x (regularHeatScheduledTubeReference a γ) k sc) 2 volume < ρ →
          xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (S.radialData z)) -
            referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
        let Z := regularHeatScheduledTubePlacedAmplitudes a s j R₀ X ρ
        (∀ z ∈ Z, Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H ∧
          Integrable (weight S.probe S.cutoff z) ∧
          Integrable (fun y => weight S.probe S.cutoff z y • y) ∧ l ≤ normalization S.probe S.cutoff z) →
        ∃ V : Stage s j, V.valid ∧ V.tube = Z ∧ V.modes = S.modes ∧ V.project = S.project ∧
          V.count = S.count ∧ HEq V.probe S.probe ∧ V.edge = S.edge ∧ V.cutoff = S.cutoff ∧ V.taper = S.taper ∧
          V.radialData = S.radialData ∧
          (∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
            ∀ p ∈ placedCoefficients V (regularHeatScheduledTubeReference a γ) X ρ,
              amplitude V p ∈ V.tube ∧ l ≤ aperture V p ∧
              min (lower (s.m j) false) (lower (s.m j) true) ≤ adm V p ∧
              Function.support (weight V.probe V.cutoff (amplitude V p)) ⊆ closedBall (0 : Space3) H) ∧
          (S.valid → ∀ z ∈ S.tube ∩ V.tube, V.localSymbol z = S.localSymbol z) := by
  classical
  let K := regularHeatScheduledTubeSlab a
  have hK (n : ℕ) (i : Bool) : IsCompact (K n i) := isCompact_Icc
  choose ε hε lower hLower hSelected using fun n i =>
    continuation_compact_selected_radialMargins (a.ref i).evolution (hK n i)
      (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨ε, lower, fun n i => ⟨hε n i, hLower n i⟩, ?_⟩
  intro s j S R₀ X ρ H l hH hl hSlab hOverlap Z hProbe
  let n := s.m j
  let m := min (lower n false) (lower n true)
  have hm : 0 < m := lt_min (hLower _ _) (hLower _ _)
  let Index := (Σ i : Bool, K n i) × ℝ
  let selected (q : Amp) (p : Index) : Aux :=
    dilatedSolve p.2 ((a.ref p.1.1).evolution.solve p.1.2) (toEnergy units q)
  let admissible (q : Amp) (p : Index) : Prop :=
    let b := selected q p
    let ψ := radialFourthRoot b
    regularSolve q b ψ ∧ m ≤ mass ψ
  let solve (q : Amp) : Aux := if h : ∃ p, admissible q p then selected q h.choose else 0
  have hHas (z : Amp) (hz : z ∈ Z) : ∃ p, admissible (S.radialData z) p := by
    obtain ⟨hzAmp, γ, x, hx, hNear⟩ := hz
    let i := γ.val.2.1
    let t : K n i := ⟨_, hSlab γ⟩
    let L := γ.val.1 / r j
    let q := S.radialData z
    have hL : (1 / 4 : ℝ) ≤ L := (active_ratio _ _ γ.property.2.1).1
    have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL
    have hSmooth : SmoothEnergy (toEnergy units q) := stage_radialData_smoothEnergy S hzAmp
    have hInvSmooth : SmoothEnergy (dilatedEnergy L⁻¹ (toEnergy units q)) :=
      fun k => (dilatedEnergy_X_of_pos (inv_pos.mpr hL₀) (hSmooth k)).1
    have hNear' := hOverlap γ z hzAmp x hx hNear
    obtain ⟨τ, hReg, hMass, _, _⟩ := hSelected n i t hL (spherical_is_radial _)
      (scalarOnly_spherical_energy _) hSmooth hInvSmooth hNear'
    have hMin : m ≤ lower n i := by
      cases i <;> first | exact min_le_left _ _ | exact min_le_right _ _
    exact ⟨(⟨i, τ⟩, L), hReg, hMin.trans hMass⟩
  let W : Stage s j := { S with
    tube := Z
    solve := solve
    conformal := fun q => radialFourthRoot (solve q) }
  let V : Stage s j := { W with
    localSymbol := fun z =>
      let b := probePower S.probe z
      S.cutoff b / b ^ 2 * (W.six z / normalization S.probe S.cutoff z) }
  have hSolved (z : Amp) (hz : z ∈ Z) :
      regularSolve (V.radialData z) (V.solve (V.radialData z)) (V.conformal (V.radialData z)) ∧
      m ≤ mass (V.conformal (V.radialData z)) := by
    let q := S.radialData z
    have h : ∃ p, admissible q p := hHas z hz
    change regularSolve q (solve q) (radialFourthRoot (solve q)) ∧ m ≤ mass (radialFourthRoot (solve q))
    rw [show solve q = selected q h.choose from dite_eq_left h]
    exact h.choose_spec
  have hValid : V.valid := by
    constructor
    · intro z hz
      change S.cutoff (probePower S.probe z) / _ * _ = 0
      rw [S.cutoffStep.2.2.2.1 _ hz, zero_div, zero_mul]
    · let d := min l (min m (1 / 2))
      refine ⟨d, lt_min hl (lt_min hm (by norm_num)), H, hH, fun z hz => ?_⟩
      obtain ⟨hSupp, hInt, hMom, hAper⟩ := hProbe z hz
      obtain ⟨hReg, hADM⟩ := hSolved z hz
      obtain ⟨hGreatest, hSlope⟩ := regularSolve_outerSixSphere hReg (hm.trans_le hADM)
      exact ⟨hSupp, hInt, hMom, (min_le_left _ _).trans hAper,
        hReg, ((min_le_right _ _).trans (min_le_left _ _)).trans hADM, hGreatest,
        ((min_le_right _ _).trans (min_le_right _ _)).trans hSlope, rfl⟩
  refine ⟨V, hValid, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rintro γ p ⟨x, hx, hNear⟩
    have hp : amplitude V p ∈ Z := ⟨amplitude_valid V p, γ, x, hx, hNear⟩
    exact ⟨hp, (hProbe _ hp).2.2.2, (hSolved _ hp).2, (hProbe _ hp).1⟩
  · intro hOld z hz
    obtain ⟨_, δ, hδ, _, _, hLaw⟩ := hOld
    have h := hLaw z hz.1
    have hReg := h.2.2.2.2.1
    have hMass := hδ.trans_le h.2.2.2.2.2.1
    have hNew := (hSolved z hz.2).1
    have hS : ScalarOnly (toEnergy units (S.radialData z)) := scalarOnly_spherical_energy _
    have hRad : radialScalar (S.radialData z) := spherical_is_radial _
    obtain ⟨hM, hA⟩ := regularHeatScheduledTube_area_and_root_eq hReg hNew hS hRad hMass
    have hSix : S.six z = V.six z := by
      change 1 - _ / _ = 1 - _ / _
      rw [hM, hA]
      rfl
    calc
      V.localSymbol z = S.cutoff (probePower S.probe z) / probePower S.probe z ^ 2 *
        (V.six z / normalization S.probe S.cutoff z) := rfl
      _ = S.localSymbol z := by rw [← hSix, h.2.2.2.2.2.2.2.2]

end QG.Scalar.Fields
