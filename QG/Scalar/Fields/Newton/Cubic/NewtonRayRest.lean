import QG.Scalar.Fields.Newton.Cubic.NewtonPositiveLoads

/-! Rest momentum and the short signed energy identity for the calibrated Newton rays. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths

set_option autoImplicit false

private theorem momentum3_eq_zero_of_fst_eq_zero {z : Label} (hz : z.1 = 0) :
    ScalarModel.momentum3 z = 0 := by
  rw [ScalarModel.momentum3, ← WithLp.toLp_zero (p := 2) (V := Axis → ℝ)]
  congr 1
  funext a
  simp [hz, QG.Geometry.partialD_zero]

private theorem momentum3_eq_zero_of_snd_eq_zero {z : Label} (hz : z.2 = 0) :
    ScalarModel.momentum3 z = 0 := by
  rw [ScalarModel.momentum3, ← WithLp.toLp_zero (p := 2) (V := Axis → ℝ)]
  congr 1
  funext a
  simp [hz]

/-- Each scalar momentum trial and the configuration trial have zero chart
momentum at every real strength. -/
theorem NewtonTrial.momentum3 {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (a : ℝ) : ScalarModel.momentum3 (a • z) = 0 := by
  rcases hz with ⟨i, j, rfl, _⟩ | ⟨j, rfl, _⟩ | ⟨rfl, _⟩
  · exact momentum3_eq_zero_of_fst_eq_zero (by simp [momentumPulse])
  · exact momentum3_eq_zero_of_fst_eq_zero (by simp [momentumPulse])
  · exact momentum3_eq_zero_of_snd_eq_zero (by simp [configPulse])

/-- The joint path load is a pure momentum label, hence its chart momentum
vanishes at every real strength. -/
theorem newton_joint_load_momentum3 (l : Layout) (r : ℝ) (i : Path) :
    ScalarModel.momentum3 (jointLoad l r i) = 0 :=
  momentum3_eq_zero_of_fst_eq_zero (by simp [jointLoad, momentumPulse])

/-- The chart energy of a positive-strength calibrated trial exceeds its
momentum norm. The canonical flow preserves that energy throughout the short
entrance interval. -/
theorem newton_trial_charges {c : Constants} {x : Realized c}
    {p q f : Test} {E : TT} {z h : Label} {a δ t : ℝ} {T : History → Tangent}
    (hz : NewtonTrial p q f E z h) (hCal : calibrationData p q f E) (ha : 0 < a)
    (e : Canonical.Background x) (hChart : smallData x.Q.cutoff.chart.radius (a • z))
    (hEntrance : Geometry.ShortSignedEntrance e T (a • z) δ t) :
    ‖ScalarModel.momentum3 (a • z)‖ < x.Q.cutoff.chart.energy (a • z) ∧
      ∀ s ∈ Set.uIcc 0 t,
        e.E (e.flow (energyData c (a • z)) s) = x.Q.cutoff.chart.energy (a • z) := by
  obtain ⟨hWeak, hZero⟩ := x.Q.cutoff.chart.positive (a • z) hChart
  refine ⟨lt_of_le_of_ne hWeak ?_, ?_⟩
  · rw [hz.momentum3 a, norm_zero]
    intro he
    exact smul_ne_zero ha.ne' (hz.ne_zero hCal) (hZero he.symm)
  · intro s hs
    rw [Set.uIcc_of_le hEntrance.horizon.1] at hs
    have hDate : |s| ≤ t := by
      rw [abs_of_nonneg hs.1]
      exact hs.2
    exact (hEntrance.charges s hDate).2.1

end QG.Scalar.Fields
