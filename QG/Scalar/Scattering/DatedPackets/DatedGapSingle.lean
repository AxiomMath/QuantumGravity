import QG.Scalar.Scattering.DatedPackets.DatedColourPrefix
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

/-! The scheduled colour shell agrees with the physical opening on a
low scalar single. Its colour prefixes converge in the Hilbert norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private isScalarSingleWave from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}

/-- The splitting cutoff using the actual registered schedule, from its first
active dyad. -/
def datedGapCut (c : Constants) (W : Canonical.RadialDelay.Windows) (j₀ d : ℕ) : RareGapCut :=
  RareGapCut.ofShear (lateShear c).cut d j₀ W.stage W.unbounded

/-- The radius, width and active-stage condition are those of the scheduled
window. -/
theorem datedGap_schedule (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) (n : ℕ) :
    let D := datedGapCut c W j₀ w.d
    let r := (2 : ℝ) ^ (w.d + n)
    cutDyad D.first n = r ∧ gapStageWidth D r = wickVertexDyadicStageLength (w.J n) ∧
      D.firstStage ≤ D.stage r := by
  intro D r
  refine ⟨?_, ?_, ?_⟩
  · change (2 : ℝ) ^ (n + w.d) = (2 : ℝ) ^ (w.d + n)
    rw [Nat.add_comm]
  · exact congrArg wickVertexDyadicStageLength (h.index n).symm
  · exact ((h.start (w.d + n)).mp (Nat.le_add_right w.d n)).2

private theorem datedGap_dyad_ge_two (hd : 25 ≤ w.d) (n : ℕ) :
    2 ≤ (2 : ℝ) ^ (w.d + n) := by
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : 1 ≤ w.d + n)

/-- The occupation cutoff equals one through the registered occupation floor. -/
theorem datedGap_plateau_of_le (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hd : 25 ≤ w.d) (n : ℕ) {a : ℕ}
    (ha : a ≤ QG.Scalar.Integration.RegisteredSplitting.occupation ((2 : ℝ) ^ (w.d+n)) (w.J n)) :
    w.F n a = 1 := by
  have hm := QG.Scalar.Integration.RegisteredSplitting.occupation_pos (datedGap_dyad_ge_two hd n)
    (w.stage n).1 (w.stage n).2
  rw [h.value]
  exact (QG.Scalar.Integration.RegisteredSplitting.occupation_spec c hm a).2.1 ha

/-- The registered occupation cutoff is flat at occupations zero and one. -/
theorem datedGap_plateau (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hd : 25 ≤ w.d) (n : ℕ) {a : ℕ} (ha : a ≤ 1) : w.F n a = 1 :=
  datedGap_plateau_of_le h hd n (ha.trans (QG.Scalar.Integration.RegisteredSplitting.occupation_pos
    (datedGap_dyad_ge_two hd n) (w.stage n).1 (w.stage n).2))

set_option maxRecDepth 4096 in
/-- On a scalar single of free energy at most ℏ, the scheduled window acts
by iℏ times the physical opening at every dyad. -/
theorem datedGap_single (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hd : 25 ≤ w.d) {H : Hilbert} {S : Sectors H} {U : ℕ → Op H}
    (hU : w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S U)
    (n : ℕ) {v : H.E} (hv : orderedCount S 1 v = v)
    (hvScalar : isScalarSingleWave (S.wave 1 v))
    (hvEnergy : (S.fock c.hbar).energy.P (Iic c.hbar) v = v) :
    w.datedShell S U n v = (Complex.I * (c.hbar : ℂ)) •
      rareReturn_ordered_physicalOpeningShell S c (lateShear c).cut (datedGapCut c W j₀ w.d) n v := by
  let D := datedGapCut c W j₀ w.d
  let r := (2 : ℝ) ^ (w.d + n)
  let B := (2 * w.C₁ + 1) * ((1 : ℕ) + 1 : ℝ)
  obtain ⟨hr, hWidth, hStage⟩ := datedGap_schedule h n
  change cutDyad D.first n = r at hr
  change gapStageWidth D r = wickVertexDyadicStageLength (w.J n) at hWidth
  have hActive : D.firstStage ≤ D.stage (cutDyad D.first n) := hr.symm ▸ hStage
  have hLength : 1 ≤ gapStageWidth D (cutDyad D.first n) := by
    rw [hr, hWidth]
    exact (colour_length (w.stage n).1 (w.stage n).2).1
  have hB : c.hbar ≤ B := by
    dsimp only [B]
    push_cast
    linarith [w.energy, c.quantum]
  have hOut : 2 * c.hbar / cutDyad D.first n ≤ B := by
    rw [hr]
    have hr₂ : 2 ≤ r := datedGap_dyad_ge_two hd n
    exact ((div_le_iff₀ (zero_lt_two.trans_le hr₂)).mpr (by
      nlinarith only [mul_nonneg c.quantum.le (sub_nonneg.mpr hr₂)])).trans hB
  let E := (S.fock c.hbar).energy
  have hFix : E.P (Iic B) v = v := by
    calc
      _ = E.P (Iic B) (E.P (Iic c.hbar) v) := by rw [hvEnergy]
      _ = v := by
        rw [← mul_apply_eq_comp, ← E.inter _ _ measurableSet_Iic measurableSet_Iic,
          inter_eq_right.mpr (Iic_subset_Iic.mpr hB), hvEnergy]
  have hPure (m : ℕ) (hm : m ≠ 1) : S.wave m v =ᵐ[volume] 0 := by
    simpa only [hv] using orderedCount_wave_other S hm v
  have hWindow (a b : H.E) :
      ⟪a, U n b⟫_ℂ = wickVertexDyadic_windowForm C c (QG.Scalar.Integration.RegisteredSplitting.ramp c) D.rho
        (cutDyad D.first n) (gapStageWidth D (cutDyad D.first n)) (w.I n) S
        (w.cap n) (w.F n) B a b := by
    rw [hr, hWidth]
    exact hU n a b
  have hEval := rareReturn_closingSingle_matchedShell C S c (lateShear c).cut D n
    (QG.Scalar.Integration.RegisteredSplitting.ramp c) rfl hActive hLength (w.I n)
    (by simpa only [hr, hWidth] using w.meets n)
    (by simpa only [hr, hWidth] using w.covers n)
    (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) (datedGap_plateau h hd n (by omega))
    w.energy w.square hOut (U n) hWindow v hPure hvScalar hFix
  change wickVertexDyadic_projectedShell S c.hbar
    (w.C₁ / cutDyad D.first n) (w.C₂ / (cutDyad D.first n)^2) (U n + (U n).adjoint) v = _ at hEval
  rw [hr] at hEval
  exact hEval

/-- The matching identity holds on any finite collection of the scheduled shells. -/
theorem datedGap_shellSum (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hd : 25 ≤ w.d) {H : Hilbert} {S : Sectors H} {U : ℕ → Op H}
    (hU : w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S U)
    (I : Finset ℕ) {v : H.E} (hv : orderedCount S 1 v = v)
    (hvScalar : isScalarSingleWave (S.wave 1 v))
    (hvEnergy : (S.fock c.hbar).energy.P (Iic c.hbar) v = v) :
    (∑ n ∈ I, w.datedShell S U n) v = (Complex.I * (c.hbar : ℂ)) •
      ∑ n ∈ I, rareReturn_ordered_physicalOpeningShell S c (lateShear c).cut
        (datedGapCut c W j₀ w.d) n v := by
  rw [sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun n _ => datedGap_single h hd hU n hv hvScalar hvEnergy)

/-- Each colour prefix of the physical opening shells converges strongly to
the corresponding generator column multiplied by -i/ℏ. -/
theorem datedGap_prefix (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hd : 25 ≤ w.d) {x : Realized c} {S : Sectors x.H} {U : ℕ → Op x.H}
    (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile c) S U)
    {i : Fin 2} {G : Spectrum x.H} (hLimit : w.DatedLimit x S i U G) :
    ∀ᶠ L : ℝ in atTop, ∀ v, orderedCount S 1 v = v →
      isScalarSingleWave (S.wave 1 v) → boundedEnergy x (c.hbar * (1 / L)) v →
      Tendsto (fun M => ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        rareReturn_ordered_physicalOpeningShell S c (lateShear c).cut
          (datedGapCut c W j₀ w.d) n v) atTop
        (𝓝 ((-Complex.I / (c.hbar : ℂ)) • datedColourApply G v)) := by
  filter_upwards [hLimit 1, eventually_ge_atTop (1 : ℝ)] with L hL hLpos v hv hvScalar hvEnergy
  have hCut : c.hbar * (1 / L) ≤ c.hbar := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le zero_lt_one hLpos).trans_eq (div_one 1))
        c.quantum.le
  have hEnergy := boundedEnergy_mono hCut hvEnergy
  rw [boundedEnergy, hF] at hEnergy
  have hColour := hL v (orderedLow_of_count S le_rfl hv) hvEnergy
  have hbar : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  have hScale : (-Complex.I / (c.hbar : ℂ)) * (Complex.I * (c.hbar : ℂ)) = 1 := by
    rw [div_mul_eq_mul_div, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, div_self hbar]
  refine (hColour.const_smul (-Complex.I / (c.hbar : ℂ))).congr' ?_
  exact Eventually.of_forall fun M => by
    dsimp only
    rw [datedGap_shellSum h hd hU _ hv hvScalar hEnergy, smul_smul, hScale, one_smul]

end QG.Scalar.Scattering
