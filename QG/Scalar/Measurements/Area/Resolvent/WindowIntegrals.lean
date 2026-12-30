import QG.Scalar.Measurements.Area.Resolvent.WindowTrials
import QG.Scalar.Measurements.Area.Resolvent.Moment
import QG.Scalar.Measurements.Area.Resolvent.WindowRates

/-! Comparison integrals on the positive-resolvent axis. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private areaColumnTrial_le_one from QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
open private generatedStarAlgebra generatedStarAlgebra_coe from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
open private supremum_le_one baseline_le_supremum from QG.Scalar.Measurements.Area.Resolvent.WindowTrials
open private area_lintegral_const_div from QG.Scalar.Measurements.Area.Resolvent.AreaResolventWindow

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {I : Band} {H : Harmonics}

/-- The ordinary relative cost density in the unbounded resolvent parameter. -/
def ordinaryWindowDensity (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) : ℝ :=
  (areaMonopoleFockPrimalSupremum B t u s - (1+s)⁻¹)/s

private theorem ordinarySupremum_antitone (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    AntitoneOn (areaMonopoleFockPrimalSupremum B t u) (Ioi 0) := by
  intro a ha b _ hab
  let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
  let M := generated (areaMonopoleOrdinaryWeyls B t)
  have ho : ‖x.F.o‖ = 1 := by rw [← x.Q.vacuum]; exact Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((x.F.D (frameRep (u : AreaMonopoleOneBody B t))).norm_map _).trans ho
  have hone : (1 : Op x.H) ∈ M := by
    dsimp only [M]
    rw [← generatedStarAlgebra_coe]
    exact (generatedStarAlgebra _).one_mem
  have hBd : BddAbove ((fun X => areaColumnTrial a v v x.F.o X) '' M) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨X, _, rfl⟩
    exact areaColumnTrial_le_one (le_of_lt ha) _ _ hv X
  unfold areaMonopoleFockPrimalSupremum
  refine csSup_le ⟨_, 1, hone, rfl⟩ ?_
  rintro _ ⟨X,hX,rfl⟩
  refine le_trans ?_ (le_csSup hBd ⟨X,hX,rfl⟩)
  unfold areaColumnTrial
  linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg ‖X.adjoint x.F.o‖)]

private theorem ordinaryWindowDensity_nonneg (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    0 ≤ ordinaryWindowDensity B t u s :=
  div_nonneg (sub_nonneg.mpr (baseline_le_supremum B t u hs)) hs.le

private theorem ordinaryWindowDensity_le_one (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    ordinaryWindowDensity B t u s ≤ 1 := by
  refine (div_le_div_of_nonneg_right (sub_le_sub_right (supremum_le_one B t u hs.le) _) hs.le).trans ?_
  rw [show (1 - (1+s)⁻¹)/s = (1+s)⁻¹ by field_simp; ring]
  exact (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hs)).le

private theorem ordinaryWindow_measurable (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    ∃ D : ℝ → ℝ, Measurable D ∧ EqOn D (ordinaryWindowDensity B t u) (Ioi 0) := by
  let P (s : ℝ) := if 0 < s then areaMonopoleFockPrimalSupremum B t u s else 1
  have hP : Antitone P := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb := ha.trans_le hab
      simpa only [P, ite_eq_left ha, ite_eq_left hb] using ordinarySupremum_antitone B t u ha hb hab
    · by_cases hb : 0 < b
      · simpa only [P, ite_eq_right ha, ite_eq_left hb] using supremum_le_one B t u hb.le
      · simp only [P, ite_eq_right ha, ite_eq_right hb, le_refl]
  refine ⟨fun s => (P s-(1+s)⁻¹)/s,
    (hP.measurable.sub ((measurable_const.add measurable_id).inv)).div measurable_id, ?_⟩
  intro s hs
  simp [P, ordinaryWindowDensity, show 0 < s from hs]

private theorem ordinaryWindow_aeStrong (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJI : J ⊆ Ioi 0) :
    AEStronglyMeasurable (ordinaryWindowDensity B t u) (volume.restrict J) := by
  obtain ⟨D,hD,hEq⟩ := ordinaryWindow_measurable B t u
  exact hD.aestronglyMeasurable.congr ((ae_restrict_mem hJ).mono fun s hs => hEq (hJI hs))

private theorem ordinaryWindow_integrable_Ioc (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (ordinaryWindowDensity B t u) (Ioc a b) := by
  have hI : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hs => ha.trans_lt hs.1
  refine (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    (ordinaryWindow_aeStrong B t u measurableSet_Ioc hI) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (ordinaryWindowDensity_nonneg B t u (hI hs))]
  exact ordinaryWindowDensity_le_one B t u (hI hs)

private theorem ordinaryWindow_integrable_Ioi (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {b : ℝ} (hb : 0 < b)
    (hTail : IntegrableOn (fun s => |ordinaryWindowDensity B t u s|) (Ioi b)) :
    IntegrableOn (ordinaryWindowDensity B t u) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hb.le]
  refine (ordinaryWindow_integrable_Ioc B t u le_rfl).union (hTail.congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact abs_of_nonneg (ordinaryWindowDensity_nonneg B t u (hb.trans hs))

private theorem ordinaryWindow_small (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {a : ℝ} (ha : 0 ≤ a) :
    (∫ s in Ioc 0 a, ordinaryWindowDensity B t u s) ≤ a := by
  have hI := ordinaryWindow_integrable_Ioc B t u (a := 0) (b := a) le_rfl
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 a) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine (integral_mono_ae hI hOne ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ordinaryWindowDensity_le_one B t u hs.1
  · rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha, smul_eq_mul, mul_one]

private theorem ordinaryWindow_tail_point (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {U K : ℝ}
    (hi : IntegrableOn (fun r => areaMonopoleFockPrimalSupremum B t u (Real.exp r)) (Ioi (U-1)))
    (hK : (∫ r in Ioi (U-1), areaMonopoleFockPrimalSupremum B t u (Real.exp r)) ≤ K) :
    areaMonopoleFockPrimalSupremum B t u (Real.exp U) ≤ K := by
  let P (r : ℝ) := areaMonopoleFockPrimalSupremum B t u (Real.exp r)
  let J := Ioc (U-1) U
  have hJ : J ⊆ Ioi (U-1) := Ioc_subset_Ioi_self
  have hC : IntegrableOn (fun _ : ℝ => P U) J :=
    integrableOn_const (by dsimp only [J]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hEq : (∫ _ in J, P U) = P U := by
    rw [setIntegral_const, Measure.real]
    dsimp only [J]
    rw [Real.volume_Ioc, show U-(U-1) = 1 by ring,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  change P U ≤ K
  rw [← hEq]
  refine (integral_mono_ae hC (hi.mono_set hJ) ?_).trans ((setIntegral_mono_set hi ?_ ?_).trans hK)
  · filter_upwards [ae_restrict_mem (s := J) measurableSet_Ioc] with r hr
    exact ordinarySupremum_antitone B t u (Real.exp_pos r) (Real.exp_pos U) (Real.exp_le_exp.mpr hr.2)
  · filter_upwards [ae_restrict_mem (s := Ioi (U-1)) measurableSet_Ioi] with r _
    exact (inv_nonneg.mpr (by positivity : 0 ≤ 1+Real.exp r)).trans
      (baseline_le_supremum B t u (Real.exp_pos r))
  · exact ae_of_all _ fun _ hs => hJ hs

private theorem window_integral_const_div {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in Ioc a b, K/s) = K*Real.log (b/a) := by
  rw [← intervalIntegral.integral_of_le hab]
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans_le hab), ← div_eq_mul_inv]

private theorem window_integrable_const_div {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s => K/s) (Ioc a b) :=
  ((continuousOn_const.div continuousOn_id (fun _ hs => (ha.trans_le hs.1).ne')).intervalIntegrable_of_Icc
    hab).1

/-- A pointwise lower density bound may be integrated even when the
provided ordinary density minus its explicit error changes sign. -/
theorem window_integral_lower {a b E : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (D : ℝ → ℝ) (hD : IntegrableOn D (Ioc a b)) (F : ℝ → ℝ≥0∞)
    (h : ∀ s ∈ Ioc a b, ENNReal.ofReal (D s-E/s) ≤ F s) :
    ENNReal.ofReal ((∫ s in Ioc a b, D s)-E*Real.log (b/a)) ≤ ∫⁻ s in Ioc a b, F s := by
  rw [← window_integral_const_div ha hab, ← integral_sub hD (window_integrable_const_div ha hab)]
  let D₀ (s : ℝ) := D s-E/s
  have hD₀ : IntegrableOn D₀ (Ioc a b) := hD.sub (window_integrable_const_div ha hab)
  have hDpos : IntegrableOn (fun s => max (D₀ s) 0) (Ioc a b) := hD₀.pos_part
  refine (ENNReal.ofReal_le_ofReal (integral_mono hD₀ hDpos (fun s => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hDpos (ae_of_all _ fun s => le_max_right _ _)]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le : 0 ≤ ENNReal.ofReal (D₀ s))]
  exact h s hs

/-- On a positive compact window a uniform numerator error integrates with
the logarithmic ratio of its endpoints. -/
theorem window_integral_upper {a b E : ℝ} (ha : 0 < a) (hab : a ≤ b) (hE : 0 ≤ E)
    (D : ℝ → ℝ) (hD : IntegrableOn D (Ioc a b)) (hD₀ : ∀ s ∈ Ioc a b, 0 ≤ D s) (F : ℝ → ℝ≥0∞)
    (h : ∀ s ∈ Ioc a b, F s ≤ ENNReal.ofReal (D s+E/s)) :
    (∫⁻ s in Ioc a b, F s) ≤ ENNReal.ofReal ((∫ s in Ioc a b, D s)+E*Real.log (b/a)) := by
  rw [← window_integral_const_div ha hab, ← integral_add hD (window_integrable_const_div ha hab)]
  have hSum : IntegrableOn (fun s => D s+E/s) (Ioc a b) := hD.add (window_integrable_const_div ha hab)
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s => D s+E/s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => add_nonneg (hD₀ s hs)
      (div_nonneg hE (ha.trans hs.1).le)
  rw [ofReal_integral_eq_lintegral_ofReal hSum h₀]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => h s hs)

end QG.Scalar.Measurements.Area.Resolvent
