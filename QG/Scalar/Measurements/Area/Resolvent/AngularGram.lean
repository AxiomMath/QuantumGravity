import QG.Scalar.Measurements.Area.Resolvent.ChiralOrbit
import QG.Scalar.Measurements.Area.Resolvent.Moment

/-! The joint angular orbit Gram from the effective scalar spectral density. -/

noncomputable section

open Filter MeasureTheory QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private primal_orbit_norm from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalValue
open private scalar_amplitude from QG.Scalar.Measurements.Area.Resolvent.Transfer

local instance : Countable Species :=
  Function.Injective.countable
    (f := fun s : Species => match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance : Countable ModeIndex := Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private theorem scalarOrbitFrequency_norm (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (i : Option (Bool × ℝ)) :
    ‖scalarOrbitFrequency B t u i‖ = ‖scalarOrbitFrequency B t u none‖ := by
  cases i with
  | none => rfl
  | some br =>
    rcases br with ⟨b, r⟩
    cases b <;> simp only [scalarOrbitFrequency, LinearIsometryEquiv.norm_map, primal_orbit_norm]

private theorem scalarOrbitFrequency_inner_ae (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (i k : Option (Bool × ℝ)) :
    (fun p => ⟪scalarOrbitFrequency B t u i p, scalarOrbitFrequency B t u k p⟫_ℂ)
      =ᵐ[areaMonopoleLogitMeasure c] fun p =>
        (conj (scalarOrbitMultiplier i p) * scalarOrbitMultiplier k p) *
          ((‖scalarOrbitFrequency B t u none p‖^2 : ℝ) : ℂ) := by
  apply (measure_ac_volume c).ae_eq
  filter_upwards [scalarOrbitFrequency_ae B t u i, scalarOrbitFrequency_ae B t u k] with p hp hq
  rw [hp, hq, RCLike.inner_apply', map_mul]
  calc
    _ = (conj (scalarOrbitMultiplier i p) * scalarOrbitMultiplier k p) *
        (conj (scalarOrbitFrequency B t u none p) * scalarOrbitFrequency B t u none p) := by ring
    _ = _ := by rw [Complex.conj_mul', ← Complex.ofReal_pow]

private theorem integral_norm_gram_le (μ : Measure ℝ) (v w : Lp ℂ 2 μ) :
    (∫ p, ‖⟪v p, w p⟫_ℂ‖ ∂μ) ≤ (‖v‖^2 + ‖w‖^2)/2 := by
  have hv : Integrable (fun p => ‖v p‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hw : Integrable (fun p => ‖w p‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).1 (Lp.memLp w)
  have hvEq := lp_sq (Lp.memLp v)
  have hwEq := lp_sq (Lp.memLp w)
  rw [Lp.toLp_coeFn] at hvEq hwEq
  refine (integral_mono (L2.integrable_inner v w).norm ((hv.add hw).div_const 2) ?_).trans_eq ?_
  · intro p
    change ‖⟪v p, w p⟫_ℂ‖ ≤ (‖v p‖^2 + ‖w p‖^2)/2
    exact (norm_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖v p‖ - ‖w p‖)])
  · simp only [Pi.add_apply, integral_div, integral_add hv hw, ← hvEq, ← hwEq]

/-- Pulling back through the installed scalar isometry preserves the exact
Gram of the scalar labels used by the ordinary Fock trials. -/
theorem scalarOrbitFrequency_gram (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (i k : Option (Bool × ℝ)) :
    ⟪scalarOrbitFrequency B t u i, scalarOrbitFrequency B t u k⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u k)⟫_ℂ := by
  let E := areaMonopoleLogitPhysicalEquiv B t
  have h (j : Option (Bool × ℝ)) : ((E (scalarOrbitFrequency B t u j)) : RealFrameAmbient) =
      ampLp (scalarOrbitLabels B t u j) := by
    apply frameRep_ext
    have hRep : frameRep ((E (scalarOrbitFrequency B t u j)) : RealFrameAmbient) =
        scalarOrbitLabels B t u j := by
      cases j with
      | none =>
        change frameRep ((E (E.symm (u : AreaMonopoleOneBody B t))) : RealFrameAmbient) = _
        rw [E.apply_symm_apply, scalarOrbitLabels, orbitLabels]
      | some br =>
        rcases br with ⟨b, r⟩
        cases b
        · change frameRep ((E (E.symm (areaMonopoleFockRealOrbit B t u r))) : RealFrameAmbient) = _
          rw [E.apply_symm_apply, scalarOrbitLabels, orbitLabels]
        · change frameRep ((E (E.symm (areaMonopolePhysicalLogitModularConj B t
            (areaMonopoleFockRealOrbit B t u r)))) : RealFrameAmbient) = _
          rw [E.apply_symm_apply, scalarOrbitLabels, orbitLabels]
    rw [hRep]
    exact (frameRep_ampLp (scalar_amplitude B t u j)).symm
  rw [← h i, ← h k]
  exact (E.inner_map_map _ _).symm

/-- Summing the full complex chiral Gram over the smooth angular modes
recovers the joint ordinary scalar orbit Gram for the effective displacement. -/
theorem modeLogitOrbit_chiralGram (B : FlatInverse e H I) (t : ℝ)
    {Y : Profile} (hY : smoothList Y I.range) (u : areaMonopolePhysicalLogitRealSpan B t)
    (hDensity : (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2) =ᵐ[volume] angularLogitDensity (modeLogitTest hY))
    (i k : Option (Bool × ℝ)) :
    let V (j : ModeIndex) (a : Option (Bool × ℝ)) := areaEnclosureChiralLogitIsometry B
      (scalarOrbitFrequency B t (scalarLogitTestLabel B t (modeLogitTest hY j)) a)
    Summable (fun j => ⟪V j i, V j k⟫_ℂ) ∧
    (∑' j, ⟪V j i, V j k⟫_ℂ) =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u k)⟫_ℂ := by
  intro V
  let μ := areaMonopoleLogitMeasure c
  let f := modeLogitTest hY
  let v (j : ModeIndex) (a : Option (Bool × ℝ)) :=
    scalarOrbitFrequency B t (scalarLogitTestLabel B t (f j)) a
  let ρ (j : ModeIndex) (p : ℝ) := ‖transform1 (f j).1 p‖^2
  let K (p : ℝ) := conj (scalarOrbitMultiplier i p) * scalarOrbitMultiplier k p
  let F (j : ModeIndex) (p : ℝ) := K p * (ρ j p : ℂ)
  have hρ (j : ModeIndex) : (fun p => ‖v j none p‖^2) =ᵐ[μ] ρ j := by
    simp only [v, scalarOrbitFrequency_test_none]
    exact (areaMonopoleLogitTestFrequency_ae c (f j)).mono fun p hp => by simp only [ρ, hp]
  have hF (j : ModeIndex) : (fun p => ⟪v j i p, v j k p⟫_ℂ) =ᵐ[μ] F j := by
    filter_upwards [scalarOrbitFrequency_inner_ae B t (scalarLogitTestLabel B t (f j)) i k,
      hρ j] with p hp hq
    change ⟪v j i p, v j k p⟫_ℂ = K p * ((‖v j none p‖^2 : ℝ) : ℂ) at hp
    change ‖v j none p‖^2 = ρ j p at hq
    change _ = K p * (ρ j p : ℂ)
    rw [← hq]
    exact hp
  have hInt (j : ModeIndex) : Integrable (F j) μ := (L2.integrable_inner _ _).congr (hF j)
  have hMass : Summable (fun j => ∫ p, ρ j p ∂μ) := by
    simpa only [pow_zero, mul_one] using modeLogitTest_moment_summable c hY 0
  have hNorm (j : ModeIndex) : (∫ p, ‖F j p‖ ∂μ) ≤ ∫ p, ρ j p ∂μ := by
    have hFN : (fun p => ‖⟪v j i p, v j k p⟫_ℂ‖) =ᵐ[μ] fun p => ‖F j p‖ :=
      (hF j).mono fun _ hp => congrArg norm hp
    rw [← integral_congr_ae hFN]
    refine (integral_norm_gram_le μ (v j i) (v j k)).trans_eq ?_
    have hEq := lp_sq (Lp.memLp (v j none))
    rw [Lp.toLp_coeFn] at hEq
    have hEq' := hEq.trans (integral_congr_ae (hρ j))
    have hi : ‖v j i‖ = ‖v j none‖ := scalarOrbitFrequency_norm B t (scalarLogitTestLabel B t (f j)) i
    have hk : ‖v j k‖ = ‖v j none‖ := scalarOrbitFrequency_norm B t (scalarLogitTestLabel B t (f j)) k
    rw [hi, hk, hEq']
    ring
  have hSumF : Summable (fun j => ∫ p, ‖F j p‖ ∂μ) :=
    hMass.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hNorm
  have hRow (j : ModeIndex) : ⟪V j i, V j k⟫_ℂ = ∫ p, F j p ∂μ := by
    change ⟪areaEnclosureChiralLogitIsometry B (v j i), areaEnclosureChiralLogitIsometry B (v j k)⟫_ℂ = _
    rw [(areaEnclosureChiralLogitIsometry B).inner_map_map, L2.inner_def]
    exact integral_congr_ae (hF j)
  have hRowSummable : Summable (fun j => ⟪V j i, V j k⟫_ℂ) := by
    apply Summable.of_norm
    exact hSumF.of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      (congrArg norm (hRow j)).le.trans (norm_integral_le_integral_norm _)
  refine ⟨hRowSummable, ?_⟩
  simp_rw [hRow]
  rw [integral_tsum_of_summable_integral_norm hInt hSumF, ← scalarOrbitFrequency_gram B t u i k,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(measure_ac_volume c).ae_eq hDensity,
    scalarOrbitFrequency_inner_ae B t u i k] with p hp hGram
  change ‖scalarOrbitFrequency B t u none p‖^2 = ∑' j, ρ j p at hp
  rw [hGram, hp, Complex.ofReal_tsum, ← tsum_mul_left]

end QG.Scalar.Measurements.Area.Resolvent
