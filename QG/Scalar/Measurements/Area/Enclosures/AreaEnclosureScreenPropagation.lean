import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularSpectrum

/-! The physical propagation estimate on the completed real chiral
coordinate space, with the original high momentum cut. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers

namespace QG.Scalar.Laboratory

open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

/-- For the original real chiral coordinates, the entire profile yields
the same high-momentum propagation estimate after Hilbert completion. -/
theorem areaEnclosureChiralScreen_propagation {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ) :
    ∃ A > (0 : ℝ), ∀ (f g : AreaAngularLogit ModeIndex c),
      f ∈ areaAngularLogitReal ModeIndex c → g ∈ areaAngularLogitReal ModeIndex c →
      ∀ R ≥ (1 : ℝ),
        let v := areaEnclosureChiralScreenEquiv B t (f + Complex.I • g)
        ‖v‖ ≤ Real.exp (A*R) * (‖f‖+‖g‖)^(1-areaRadialPropagationExponent) *
          ‖areaEnclosureScreenMomentum.P (Ioi R) v‖^areaRadialPropagationExponent := by
  let D := max |I.A| |I.B|
  let C₀ := (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar)
  let α := areaRadialPropagationExponent
  let C := max 1 (Real.sqrt (2/c.hbar) *
    ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (I.B-I.A)) * (2*C₀))
  let A := Real.log (592*C^(1-α))+(576*D+1)*(1-α)
  have hD : 0 ≤ D := (abs_nonneg I.A).trans (le_max_left _ _)
  have ha : -D ≤ I.A := by
    have := le_max_left |I.A| |I.B|
    have := neg_le_abs I.A
    linarith
  have hb : I.B ≤ D := (le_abs_self I.B).trans (le_max_right _ _)
  have hab := (areaOrbit_band I).le
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hα : 0 < 1-α := sub_pos.mpr areaRadialPropagationExponent_mem.2
  have hC : 1 ≤ C := le_max_left _ _
  have hLog : 0 ≤ Real.log (592*C^(1-α)) :=
    Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 592*1)
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow hC hα.le) (by norm_num)))
  refine ⟨A, add_pos_of_nonneg_of_pos hLog (mul_pos (by positivity) hα), ?_⟩
  intro f g hf hg R hR v
  let E := areaEnclosureChiralScreenEquiv B t
  let w := E (f - Complex.I • g)
  have hT : (v,w) ∈ areaEnclosureChiralScreenTomita B t := by
    refine ⟨(f+Complex.I • g,f-Complex.I • g),?_,rfl⟩
    rw [areaAngularLogitTomita_coordinates]
    exact ⟨(f,g),⟨hf,hg⟩,rfl⟩
  obtain ⟨q,hq,hB,hLaw,_⟩ := areaEnclosureChiralScreenTomita_compactProfiles B t hT
  have hV : ‖v‖ ≤ ‖f‖+‖g‖ := by
    change ‖E (f + Complex.I • g)‖ ≤ _
    rw [E.norm_map]
    simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le f (Complex.I • g)
  have hW : ‖w‖ ≤ ‖f‖+‖g‖ := by
    rw [show ‖w‖ = ‖f - Complex.I • g‖ from E.norm_map _]
    simpa only [norm_smul, Complex.norm_I, one_mul] using norm_sub_le f (Complex.I • g)
  have hQ := hB.trans (mul_le_mul_of_nonneg_left (add_le_add hV hW) hC₀)
  have hQ' : Real.sqrt (∫ s in Icc I.A I.B, ‖q s‖^2) ≤ (2*C₀)*(‖f‖+‖g‖) := by
    convert hQ using 1
    dsimp [C₀]
    ring
  exact areaEnclosurePropagation_of_compactProfile areaEnclosureScreenMomentum v
    hD hab ha hb (mul_nonneg (by norm_num) hC₀) hV hq hQ' hLaw R hR

end QG.Scalar.Laboratory
