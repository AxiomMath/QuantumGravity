import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateEntrance

/-! A common radial stage for a compact set of continuation dates. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (neighbouring)
open private scalarSliceEnergy_dilated onBranch_stationary_aux_value_upper
  from QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected transport gives a common radial margin over compact
dates and every dilation bounded away from zero. -/
theorem continuation_compact_selected_radialMargins
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {ell : ℝ} (hell : 0 < ell) :
    ∃ ε > (0 : ℝ), ∃ lower > (0 : ℝ),
      ∀ (t : K) {L : ℝ}, ell ≤ L → ∀ {q : Amp},
        radialScalar q → ScalarOnly (toEnergy units q) → SmoothEnergy (toEnergy units q) →
        let Y := dilatedEnergy L⁻¹ (toEnergy units q)
        SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
        ∃ τ : K,
        let b := dilatedSolve L (A.solve τ) (toEnergy units q)
        let ψ := radialFourthRoot b
        regularSolve q b ψ ∧ lower ≤ mass ψ ∧
          IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
          1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)) := by
  obtain ⟨d, hd, m, hm, hFloor⟩ := continuation_scalarSliceEnergy_floor A hK
  obtain ⟨I, _, _, hKI, _, _, _, b, hb, _, _, _, ⟨B, hBranch⟩, _⟩ := A.moves K hK
  obtain ⟨M, hM, hUpper⟩ := onBranch_stationary_aux_value_upper B
  let chart (t : K) := hBranch t (hKI t.property)
  have hSelected (t : K) := continuation_selected_radialSolve_of_inverse_overlap A t hb (chart t)
  choose w hw hSolve using hSelected
  let radius (t : K) := min (w t) b
  have hRadius (t : K) : 0 < radius t := lt_min (hw t) hb
  by_cases hKn : K.Nonempty
  · obtain ⟨η, hη, U, hCover⟩ := continuation_compact_selected_charts A hK hKn radius hRadius
    let lower := (ell * m) / (2 * M ^ 7)
    have hMp : 0 < M := zero_lt_one.trans_le hM
    have hLower : 0 < lower := by dsimp only [lower]; positivity
    refine ⟨min η d, lt_min hη hd, lower, hLower, ?_⟩
    intro t L hL q hRad hScalar hSmooth Y hY hNear
    obtain ⟨τ, _, hτ⟩ := hCover t
    have hNearτ := hτ Y hY (hNear.trans_le (min_le_left _ _))
    have hLp : 0 < L := hell.trans_le hL
    have hRegτ := hSolve τ hLp hRad hScalar hSmooth hY
      (hNearτ.trans_le (min_le_left _ _))
    have hCap (x : Space3) :
        radialFourthRoot (dilatedSolve L (A.solve τ) (toEnergy units q)) ‖x‖ ≤ M := by
      have h := hUpper (chart τ) hY (hNearτ.trans_le (min_le_right _ _)) (L⁻¹ • x)
      change 1 + (dilatedSolve L (A.solve τ) (toEnergy units q)).1.1 x ≤ M at h
      have hψ := (hRegτ.2.2.1 x).2.1
      rw [hψ] at h
      exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hMp.le
        ((by linarith : radialFourthRoot (dilatedSolve L (A.solve τ) (toEnergy units q)) ‖x‖ ^ 4 ≤ M).trans
          (le_self_pow₀ hM (by decide : 4 ≠ 0)))
    have hEnergy : ell * m ≤ scalarSliceEnergy (toEnergy units q) := by
      have hf := hFloor t t.property Y hY (hNear.trans_le (min_le_right _ _))
      have hdil := scalarSliceEnergy_dilated hLp Y
      rw [show dilatedEnergy L Y = toEnergy units q from dilatedEnergy_inv hLp _] at hdil
      rw [hdil]
      exact mul_le_mul hL hf hm.le hLp.le
    have hMass := (div_le_div_of_nonneg_right hEnergy (by positivity : 0 ≤ 2 * M ^ (7 : ℕ))).trans
      (regularSolve_adm_lower_of_scalarSliceEnergy hRegτ hM hCap)
    exact ⟨τ, hRegτ, hMass, regularSolve_outerSixSphere hRegτ (hLower.trans_le hMass)⟩
  · exact ⟨1, one_pos, 1, one_pos, fun t => (hKn ⟨t, t.property⟩).elim⟩

/-- Install the compact-date selected radial solve on every late stage
of the supplied tube. The admissible inverse overlap and probe margins
are explicit inputs. The resulting family is valid at every stage and
agrees with its installed tube on all sufficiently late neighbouring
lists of any fixed width. -/
theorem continuation_install_compactDate_radialStages
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {ell : ℝ} (hell : 0 < ell) {s : Schedule} (S : ∀ j, Stage s j)
    (tube : ℕ → Set Amp)
    (hProbe : ∀ᶠ j in atTop, ∃ m > (0 : ℝ), ∃ H > (0 : ℝ), ∀ z ∈ tube j,
      Amplitude z ∧
      Function.support (weight (S j).probe (S j).cutoff z) ⊆ closedBall (0 : Space3) H ∧
      Integrable (weight (S j).probe (S j).cutoff z) ∧
      Integrable (fun y => weight (S j).probe (S j).cutoff z y • y) ∧
      m ≤ normalization (S j).probe (S j).cutoff z)
    (hOverlap : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ z ∈ tube j,
      ∃ (t : K) (L : ℝ), ell ≤ L ∧
        let Y := dilatedEnergy L⁻¹ (toEnergy units ((S j).radialData z))
        SmoothEnergy Y ∧ xNorm 6 (Y - A.y t) < ε) :
    ∃ V T : ∀ j, Stage s j,
      (∀ j, (V j).tube = tube j ∧ (V j).project = (S j).project ∧
        HEq (V j).probe (S j).probe ∧ (V j).cutoff = (S j).cutoff ∧
        (V j).radialData = (S j).radialData) ∧
      (∀ᶠ j in atTop, (V j).valid) ∧
      (∀ j, (T j).valid ∧ (T j).project = (S j).project) ∧
      ∀ width, ∀ᶠ R : ℝ in atTop, ∀ j, neighbouring width R j → T j = V j := by
  classical
  obtain ⟨ε, hε, lower, hLower, hRadial⟩ := continuation_compact_selected_radialMargins A hK hell
  let selected (q : Amp) (p : K × ℝ) := dilatedSolve p.2 (A.solve p.1) (toEnergy units q)
  let admitted (q : Amp) (p : K × ℝ) :=
    ell ≤ p.2 ∧
    let b := selected q p
    let ψ := radialFourthRoot b
    regularSolve q b ψ ∧ lower ≤ mass ψ ∧
      IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
      1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ))
  let solve (q : Amp) : Aux := if h : ∃ p, admitted q p then selected q h.choose else 0
  let U (j : ℕ) : Stage s j := { S j with
    tube := tube j
    solve := solve
    conformal := fun q => radialFourthRoot (solve q) }
  let V (j : ℕ) : Stage s j := { U j with
    localSymbol := fun z =>
      let power := probePower (S j).probe z
      (S j).cutoff power / power ^ 2 * ((U j).six z / normalization (S j).probe (S j).cutoff z) }
  have hValid : ∀ᶠ j in atTop, (V j).valid := by
    filter_upwards [hProbe, hOverlap ε hε] with j hP hO
    constructor
    · intro z hz
      change probePower (S j).probe z ≤ (S j).edge at hz
      change (S j).cutoff (probePower (S j).probe z) / _ * _ = 0
      rw [(S j).cutoffStep.2.2.2.1 _ hz, zero_div, zero_mul]
    · obtain ⟨m, hm, H, hH, hMargin⟩ := hP
      let l := min m (min lower (1 / 2))
      refine ⟨l, lt_min hm (lt_min hLower (by norm_num)), H, hH, ?_⟩
      intro z hz
      obtain ⟨hzAmp, hS, hI, hMom, hNorm⟩ := hMargin z hz
      obtain ⟨t, L, hL, hY, hNear⟩ := hO z hz
      let q := (S j).radialData z
      obtain ⟨τ, hReg, hMass, hSphere, hDeriv⟩ := hRadial t hL (spherical_is_radial _)
        (scalarOnly_spherical_energy _) (stage_radialData_smoothEnergy (S j) hzAmp) hY hNear
      have hA : ∃ p, admitted q p := ⟨(τ, L), hL, hReg, hMass, hSphere, hDeriv⟩
      have hSolve : solve q = selected q hA.choose := dite_eq_left hA
      change Function.support (weight (S j).probe (S j).cutoff z) ⊆ closedBall 0 H ∧
        Integrable (weight (S j).probe (S j).cutoff z) ∧
        Integrable (fun y => weight (S j).probe (S j).cutoff z y • y) ∧
        l ≤ normalization (S j).probe (S j).cutoff z ∧
        regularSolve q (solve q) (radialFourthRoot (solve q)) ∧
        l ≤ mass (radialFourthRoot (solve q)) ∧
        IsGreatest (sixSphere (radialFourthRoot (solve q)))
          (sSup (sixSphere (radialFourthRoot (solve q)))) ∧
        l ≤ deriv (areaRadius (radialFourthRoot (solve q)))
          (sSup (sixSphere (radialFourthRoot (solve q)))) ∧ _ = _
      rw [hSolve]
      obtain ⟨_, hR, hM, hSp, hD⟩ := hA.choose_spec
      exact ⟨hS, hI, hMom, (min_le_left _ _).trans hNorm, hR,
        ((min_le_right _ _).trans (min_le_left _ _)).trans hM, hSp,
        ((min_le_right _ _).trans (min_le_right _ _)).trans hD, rfl⟩
  obtain ⟨T, hT, hProject, hEq⟩ := NeighbouringActivation.valid_stage_family_of_eventually_valid V hValid
  exact ⟨V, T, fun _ => ⟨rfl, rfl, HEq.rfl, rfl, rfl⟩, hValid,
    fun j => ⟨hT j, funext (hProject j)⟩, hEq⟩

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
