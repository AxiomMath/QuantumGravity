import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledSlice
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountSum

/-! Orthogonal assembly of annular Wick rows at every inactive occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (o i : ℕ) {r B : ℝ}

abbrev TrialAnnularRowFamily (V : Set Space3) (o i : ℕ) :=
  ∀ s d : ℕ, TrialAnnularLabels V (s+i) d →L[ℂ]
    TrialAnnularLabels V (s+o) d

def trialAnnularCutSlice (B r : ℝ) (T : TrialAnnularRowFamily V o i) (z : ℕ × ℕ) : Op H :=
  if (z.1 : ℝ) ≤ B*r^2 then trialAnnularFockSlice F hV o i z.1 z.2 r (T z.1 z.2) else 0

private theorem annularCutSlice_support (B r : ℝ) (T : TrialAnnularRowFamily V o i) (z : ℕ × ℕ) (v : H.E) :
    trialAnnularProjection F hV (z.1+o) z.2 (trialAnnularCutSlice F hV o i B r T z v) =
      trialAnnularCutSlice F hV o i B r T z v := by
  unfold trialAnnularCutSlice
  split_ifs
  · simp only [trialAnnularFockSlice, trialAnnularProjection, smul_apply,
      ContinuousLinearMap.comp_apply, mul_apply_eq_comp, map_smul,
      trialAnnularFockLabelledInput_adjoint_activeCount, trialAnnularFockLabelledInput_adjoint_number]
  · simp only [zero_apply, map_zero]

variable {C : ℝ}
  (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C) (T : TrialAnnularRowFamily V o i)
  (hT : ∀ s d, ‖T s d‖ ≤ C)

include hr hB hT in
private theorem annularCutSlice_bound (z : ℕ × ℕ) (v : H.E) :
    ‖trialAnnularCutSlice F hV o i B r T z v‖ ^ 2 ≤
      ((B+(o : ℝ)+(i : ℝ))^(o+i) * C^2) * ‖trialAnnularProjection F hV (z.1+i) z.2 v‖ ^ 2 := by
  unfold trialAnnularCutSlice
  split_ifs with hz
  · rw [trialAnnularProjection_norm_sq]
    refine (trialAnnularFockSlice_norm_sq_le F hV o i z.1 z.2 hr hB hz (T z.1 z.2) v).trans ?_
    gcongr
    exact hT z.1 z.2
  · rw [zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- The common norm budget obtained from the two ladder powers and
the Cartesian operator norm. -/
def trialAnnularRowPrice (B : ℝ) (o i : ℕ) (C : ℝ) : ℝ :=
  Real.sqrt ((B+(o : ℝ)+(i : ℝ))^(o+i)) * C

private theorem annularRowPrice_nonneg (B : ℝ) (o i : ℕ) (hC : 0 ≤ C) :
    0 ≤ trialAnnularRowPrice B o i C :=
  mul_nonneg (Real.sqrt_nonneg _) hC

private theorem annularRowPrice_sq (B : ℝ) (o i : ℕ) (hB : 0 ≤ B) :
    (trialAnnularRowPrice B o i C)^2 = (B+(o : ℝ)+(i : ℝ))^(o+i) * C^2 := by
  rw [trialAnnularRowPrice, mul_pow, Real.sq_sqrt (by positivity)]

include hr hB hT in
private theorem annularCutSlice_norm_bound (z : ℕ × ℕ) (v : H.E) :
    ‖trialAnnularCutSlice F hV o i B r T z v‖ ^ 2 ≤
      (trialAnnularRowPrice B o i C)^2 * ‖trialAnnularProjection F hV (z.1+i) z.2 v‖ ^ 2 := by
  rw [annularRowPrice_sq B o i hB]
  exact annularCutSlice_bound F hV o i hr hB T hT z v

/-- The cutoff Wick row on all occupations, with the count summation
restricted only on the unchanged active legs. -/
def trialAnnularSeries : Op H :=
  trialCountShiftSum F hV o i (trialAnnularCutSlice F hV o i B r T) (annularRowPrice_nonneg B o i hC)
    (annularCutSlice_support F hV o i B r T)
    (annularCutSlice_norm_bound F hV o i hr hB T hT)

theorem trialAnnularSeries_norm_le :
    ‖trialAnnularSeries F hV o i hr hB hC T hT‖ ≤ trialAnnularRowPrice B o i C :=
  trialCountShiftSum_norm_le F hV o i _ _ _ _

theorem trialAnnularSeries_hasSum (v : H.E) :
    HasSum (fun z => trialAnnularCutSlice F hV o i B r T z v)
      (trialAnnularSeries F hV o i hr hB hC T hT v) :=
  (trialCountShiftSum_hasSum F hV o i _ _ _ _ v).1

private theorem trialAnnularSlice_adjoint (z : ℕ × ℕ)
    (T' : TrialAnnularRowFamily V i o) (hAdj : ∀ s d, (T s d).adjoint = T' s d) :
    (trialAnnularCutSlice F hV o i B r T z).adjoint = trialAnnularCutSlice F hV i o B r T' z := by
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz, trialAnnularFockSlice, map_smulₛₗ,
      Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hAdj, ContinuousLinearMap.comp_assoc]
    congr 1
    simp only [trialDividedLadderFactor, Nat.add_comm o i, mul_comm (↑(z.1+i).factorial : ℝ)]
  · simp only [trialAnnularCutSlice, ite_eq_right hz, map_zero]

/-- Reverse each changed-leg row to obtain the adjoint of the full
count sum, with the same cutoff on unchanged active legs. -/
theorem trialAnnularSeries_adjoint (T' : TrialAnnularRowFamily V i o) {C' : ℝ}
    (hC' : 0 ≤ C') (hT' : ∀ s d, ‖T' s d‖ ≤ C') (hAdj : ∀ s d, (T s d).adjoint = T' s d) :
    (trialAnnularSeries F hV o i hr hB hC T hT).adjoint =
      trialAnnularSeries F hV i o hr hB hC' T' hT' :=
  trialCountShiftSum_adjoint F hV o i _ _ _ _ _ _ _ _
    (fun z => trialAnnularSlice_adjoint F hV o i T z T' hAdj)

/-- Strong limits of the actual Cartesian rows pass through all
spectator occupations under their shared operator norm bound. -/
theorem trialAnnularSeries_tendsto {α : Type*} {l : Filter α}
    (U : α → TrialAnnularRowFamily V o i) (hU : ∀ t s d, ‖U t s d‖ ≤ C)
    (v : H.E)
    (hlim : ∀ s d (u : TrialAnnularLabels V (s+i) d),
      Tendsto (fun t => U t s d u) l (𝓝 0)) :
    Tendsto (fun t => trialAnnularSeries F hV o i hr hB hC (U t) (hU t) v) l (𝓝 0) := by
  apply trialCountShiftSum_tendsto F hV o i (annularRowPrice_nonneg B o i hC)
    (fun t => trialAnnularCutSlice F hV o i B r (U t))
    (fun t => annularCutSlice_support F hV o i B r (U t))
    (fun t => annularCutSlice_norm_bound F hV o i hr hB (U t) (hU t)) v
  intro z
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · have h := hlim z.1 z.2 (trialAnnularFockLabelledInput F hV (z.1+i) z.2 v)
    let I := (trialAnnularFockLabelledInput F hV (z.1+o) z.2).adjoint
    have he := (I.continuous.tendsto 0).comp h
    rw [map_zero] at he
    simpa only [trialAnnularCutSlice, ite_eq_left hz, trialAnnularFockSlice,
      smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, smul_zero] using
      he.const_smul (trialDividedLadderFactor r o i z.1 : ℂ)
  · simpa only [trialAnnularCutSlice, ite_eq_right hz, zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : α => (0 : H.E)) l (𝓝 0))

end QG.Scalar.Scattering
