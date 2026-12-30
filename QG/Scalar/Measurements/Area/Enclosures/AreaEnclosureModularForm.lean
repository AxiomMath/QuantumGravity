import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularSpectrum
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularMoment
import QG.Spectral.SectorGraph

/-! The spectral law used for leakage is the logarithm of the original
Tomita form on the physical screen. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

open private profile_square_norm profile_square_summable from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAngularProfile
open private measure_ac_volume volume_ac from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

/-- The exact maximal spectral graph of any measurable multiplier in the
original angular logit coordinates. -/
theorem areaEnclosureLogitSpectrum_graph {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) (m : ℝ → ℂ) (hm : Measurable m) (v w : dialScreen) :
    let E := areaEnclosureChiralScreenEquiv B t
    Graph ((areaEnclosureLogitSpectrum B t).mult m) v w ↔
      ∀ j : ModeIndex, E.symm w j =ᵐ[areaMonopoleLogitMeasure c] fun p =>
        m (2 * Real.pi * p) * E.symm v j p := by
  intro E
  let T (j : ModeIndex) := (lp.evalCLM ℂ (fun _ : ModeIndex => AreaScalarLogit c) 2 j).toLinearMap.comp
    E.symm.toLinearEquiv.toLinearMap
  have hT (v : dialScreen) : HasSum (fun j => ‖T j v‖^2) (‖v‖^2) := by
    change HasSum (fun j => ‖E.symm v j‖^2) (‖v‖^2)
    rw [← E.symm.norm_map v, profile_square_norm (E.symm v)]
    exact (profile_square_summable (E.symm v)).hasSum
  let k (p : ℝ) := 2 * Real.pi * p
  have hk : Measurable k := by dsimp [k]; fun_prop
  exact QG.Spectral.sectorGraph (H := areaEnclosureScreenHilbert)
    (T := T) (q := fun _ => k) hT (fun _ => hk)
    (areaEnclosureLogitSpectrum_mask B t) hm v w

/-- Exponentiating the negative logit PVM gives the modular operator
itself, characterized on its full domain by the closed Tomita form. -/
theorem areaEnclosureLogitSpectrum_exp_neg_iff_tomita_form {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) (v w : dialScreen) :
    Graph ((areaEnclosureLogitSpectrum B t).mult (fun u => (Real.exp (-u) : ℂ))) v w ↔
      ∃ a, (v,a) ∈ areaEnclosureChiralScreenTomita B t ∧
        ∀ y b : dialScreen, (y,b) ∈ areaEnclosureChiralScreenTomita B t →
          ⟪a,b⟫_ℂ = ⟪y,w⟫_ℂ := by
  let E := areaEnclosureChiralScreenEquiv B t
  have hSpectral := areaEnclosureLogitSpectrum_graph B t
    (fun u => (Real.exp (-u) : ℂ)) (by fun_prop) v w
  dsimp only at hSpectral
  rw [hSpectral]
  have hGraph :
      (∀ j : ModeIndex, E.symm w j =ᵐ[areaMonopoleLogitMeasure c] fun p =>
        (areaMonopoleLogitDelta p : ℂ) * E.symm v j p) ↔
      (E.symm v, E.symm w) ∈ areaAngularLogitMulGraph ModeIndex c areaMonopoleLogitDelta := by
    change _ ↔ ∀ j : ModeIndex, (E.symm v j, E.symm w j) ∈
      areaMonopoleLogitMulGraph c areaMonopoleLogitDelta
    constructor
    · exact fun h j => (volume_ac c).ae_eq (h j)
    · exact fun h j => (measure_ac_volume c).ae_eq (h j)
  change (∀ j : ModeIndex, E.symm w j =ᵐ[areaMonopoleLogitMeasure c] fun p =>
    (areaMonopoleLogitDelta p : ℂ) * E.symm v j p) ↔ _
  rw [hGraph]
  simpa only [E, LinearIsometryEquiv.apply_symm_apply] using
    areaEnclosureChiralScreen_delta_iff_form B t (E.symm v) (E.symm w)

/-- On the original physical momentum and modular measures, the positive
logarithm is bounded as a form by one plus the momentum. The constants
precede the input vector and do not depend on angular truncation. -/
theorem areaEnclosureChiralScreen_positiveMoment {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ) :
    ∃ A > (0 : ℝ), ∃ D > (0 : ℝ), ∀ v : dialScreen,
      areaEnclosurePositiveMoment (areaEnclosureLogitSpectrum B t) v ≤
        ENNReal.ofReal A * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal D * areaEnclosurePositiveMoment areaEnclosureScreenMomentum v := by
  obtain ⟨C, hC, b, hb, r, hr, hLeak⟩ := areaEnclosureChiralScreen_projectionProduct B t
  let a := r / (2 * (1 + b))
  have ha : 0 < a := div_pos hr (by positivity)
  refine ⟨max 1 a⁻¹ + 2*C^2/r, ?_, 2/a, div_pos (by norm_num) ha, fun v => ?_⟩
  · exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _)) (by positivity)
  · exact areaEnclosure_positiveMoment_of_exponentialLeakage
      (areaEnclosureLogitSpectrum B t) areaEnclosureScreenMomentum hC.le hb.le hr hLeak v

end QG.Scalar.Laboratory
