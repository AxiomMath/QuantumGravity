import QG.ScalarModel.Amplitudes
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Recognition.Energy
import Mathlib.Analysis.Normed.Group.Tannery

/-! Bounded rows for positive spectral forms and their dominated cutoff convergence. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace QG.Scalar.Fields
open ScalarModel BH Recognition Spectral

variable {H : Hilbert}

private def rootRowSymbol (j : ℕ) (e : ℝ) : ℂ :=
  if e ∈ Ico (j : ℝ) ((j : ℝ) + 1) then rad e else 0

private theorem rootRowBB (j : ℕ) : IsBoundedBorel (rootRowSymbol j) := by
  refine ⟨radMeas.ite measurableSet_Ico measurable_const, Real.sqrt ((j : ℝ) + 1), fun e => ?_⟩
  by_cases h : e ∈ Ico (j : ℝ) ((j : ℝ) + 1)
  · rw [rootRowSymbol, ite_eq_left h, rad, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt h.2.le
  · simp only [rootRowSymbol, ite_eq_right h, norm_zero]
    positivity

/-- The bounded square-root column associated to the interval [j,j+1). -/
def spectralRootRow (A : Spectrum H) (j : ℕ) : Op H := A.bounded (rootRowSymbol j)

theorem spectralRootRow_commute (A : Spectrum H) (D : Op H)
    (hD : ∀ B, MeasurableSet B → Commute D (A.P B)) (j : ℕ) :
    Commute D (spectralRootRow A j) :=
  bounded_commutes_of_events A D hD (rootRowBB j)

/-- The extended square sum of all bounded rows is exactly the first spectral moment. -/
theorem spectralRootRow_lintegral (A : Spectrum H) (hA : A.nonnegative) (v : H.E) :
    (∑' j, ENNReal.ofReal (‖spectralRootRow A j v‖ ^ 2)) =
      ∫⁻ e, ENNReal.ofReal e ∂A.law v := by
  have hnorm (j : ℕ) :
      ENNReal.ofReal (‖spectralRootRow A j v‖ ^ 2) =
        ∫⁻ e, ENNReal.ofReal (‖rootRowSymbol j e‖ ^ 2) ∂A.law v := by
    have hg := graphBounded A (rootRowBB j) v
    rw [spectralRootRow, graphNorm A (rootRowBB j).1 hg, ofReal_integral_eq_lintegral_ofReal]
    · exact (A.domain _ (rootRowBB j).1 v).mp hg.choose
    · exact ae_of_all _ fun _ => sq_nonneg _
  simp_rw [hnorm]
  rw [← lintegral_tsum (fun j => (((rootRowBB j).1.norm.pow_const 2).ennreal_ofReal).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [positiveAE hA v] with e he
  have hj : e ∈ Ico (⌊e⌋₊ : ℝ) ((⌊e⌋₊ : ℝ) + 1) := ⟨Nat.floor_le he, Nat.lt_floor_add_one e⟩
  rw [tsum_eq_single ⌊e⌋₊]
  · rw [rootRowSymbol, ite_eq_left hj, radSq he]
  · intro j hne
    have hno : e ∉ Ico (j : ℝ) ((j : ℝ) + 1) := fun h =>
      hne ((Nat.floor_eq_iff he).mpr h).symm
    simp [rootRowSymbol, hno]

/-- For a nonnegative real sequence, the extended sum is finite exactly when
the ordinary real sequence is summable. -/
theorem nonnegative_series_iff (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑' j, ENNReal.ofReal (f j)) < ⊤ ↔ Summable f := by
  let u (j : ℕ) : ℝ≥0 := ⟨f j, hf j⟩
  have hu (j : ℕ) : ENNReal.ofReal (f j) = (u j : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hf j)
  simp_rw [hu]
  exact lt_top_iff_ne_top.trans ENNReal.tsum_coe_ne_top_iff_summable_coe

theorem spectralRootRow_summable_iff (A : Spectrum H) (hA : A.nonnegative) (v : H.E) :
    Summable (fun j => ‖spectralRootRow A j v‖ ^ 2) ↔ v ∈ A.root.domain := by
  rw [← nonnegative_series_iff _ (fun _ => sq_nonneg _),
    spectralRootRow_lintegral A hA, rootDom hA, lt_top_iff_ne_top]
  exact lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable (positiveAE hA v)

theorem spectralRootRow_mean (A : Spectrum H) (hA : A.nonnegative) {v : H.E}
    (hv : v ∈ A.root.domain) :
    HasSum (fun j => ‖spectralRootRow A j v‖ ^ 2) (rawMean A v) := by
  have hs := (spectralRootRow_summable_iff A hA v).mpr hv
  have hl := spectralRootRow_lintegral A hA v
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
    ← ofReal_integral_eq_lintegral_ofReal ((rootDom hA v).mp hv) (positiveAE hA v)] at hl
  have hl := congrArg ENNReal.toReal hl
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (positiveAE hA v))] at hl
  change HasSum (fun j => ‖spectralRootRow A j v‖ ^ 2) (∫ e, e ∂A.law v)
  exact hl ▸ hs.hasSum

/-- Strongly vanishing commuting contractions give square-sum convergence
for any square-summable family of bounded columns. -/
theorem columnSquare_tendsto_of_commuting {ι : Type*} {F : Filter ι} (U : ℕ → Op H)
    (Q : ι → Op H) (v : H.E) (hQ : ∀ n, ‖Q n‖ ≤ 1)
    (hc : ∀ n j, Commute (U j) (Q n)) (hq : Tendsto (fun n => Q n v) F (𝓝 0))
    (hv : Summable (fun j => ‖U j v‖ ^ 2)) :
    (∀ n, Summable (fun j => ‖U j (Q n v)‖ ^ 2)) ∧
      Tendsto (fun n => ∑' j, ‖U j (Q n v)‖ ^ 2) F (𝓝 0) := by
  have hbound (n : ι) (j : ℕ) : ‖U j (Q n v)‖ ^ 2 ≤ ‖U j v‖ ^ 2 := by
    have he := DFunLike.congr_fun (hc n j).eq v
    change U j (Q n v) = Q n (U j v) at he
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [one_mul] using (Q n).le_of_opNorm_le (hQ n) (U j v)) 2
  refine ⟨fun n => hv.of_nonneg_of_le (fun _ => sq_nonneg _) (hbound n), ?_⟩
  have hz (j : ℕ) : Tendsto (fun n => ‖U j (Q n v)‖ ^ 2) F (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((((U j).continuous.tendsto 0).comp hq).norm.pow 2)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hv hz
    (Eventually.of_forall fun n j => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hbound n j))

end QG.Scalar.Fields
