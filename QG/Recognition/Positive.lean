import QG.Recognition.Fields
import QG.Recognition.Charges
import QG.Recognition.Truncation

/-! The univariate time spectrum already exists and is positive under K1.
The other three tests and the end translations play no role in this step. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {A : Arrays hbar} {S : System Label H.E hbar}
    {J : ∀ i, Unitary (A.H i) H} {k : Gram Label}

/-- Forward waits rescaled to the positive character used for Stone's theorem. -/
def timeGroup (S : System Label H.E hbar) (t : ℝ) := S.act (.wait (-t * hbar))

theorem energyStone (D : Dynamics H hbar) : Stone D.energy (timeGroup D.S) :=
  stoneOfGroup _ fun t v => by rw [waveForward D.S.hbar_pos, timeGroup, D.wait]

theorem waitLaws (hc : ColumnLimits A.net S J)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v) (w : Words) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ b,
      ⟪S.column w, timeGroup S b (S.column w)⟫_ℂ = ∫ e, wave b e ∂ν := by
  let := gridCountable A.grid
  let μ := fun i => (A.osc i).dyn.energy.law ((A.osc i).dyn.S.column w)
  have hl (b : ℝ) : Tendsto (fun i => charFun (μ i) b) A.grid.tail
      (𝓝 ⟪S.column w, timeGroup S b (S.column w)⟫_ℂ) := by
    apply ((columnAt hc w).inner (𝕜 := ℂ) (columnAt hc (.wait (-b * hbar) :: w))).congr
    exact fun i => ((J i).inner_map_map _ _).trans (energyLaw (A.osc i).dyn _ b).symm
  have ht := (hu (S.column w)).comp (show Continuous fun b : ℝ => -b * hbar by fun_prop)
  have hv := (continuous_const (y := S.column w)).inner (𝕜 := ℂ) ht
  obtain ⟨ν, hν, hh⟩ := levyExists μ
    (fun i => unitLaw _ _ (columnUnit (A.osc i).dyn.S w)) hv.continuousAt hl
  exact ⟨ν, inferInstance, fun b => (hh b).trans (waveChar _ _).symm⟩

theorem waitSpectrum (hc : ColumnLimits A.net S J) (ht : Total S.column)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v) :
    ∃ B : Spectrum H, ∀ t v, S.act (.wait t) v = B.bounded (forward hbar t) v := by
  choose μ hm hh using waitLaws hc hu
  have hgroup (s t : ℝ) (v : H.E) :
      timeGroup S s (timeGroup S t v) = timeGroup S (s + t) v := by
    rw [timeGroup, timeGroup, timeGroup, S.wait_add, neg_add, add_mul]
  obtain ⟨B, _, hb⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines (timeGroup S) hgroup ht hm hh
  refine ⟨B, fun t v => ?_⟩
  rw [forwardWave, ← hb, timeGroup, ← neg_div, neg_neg, div_mul_cancel₀ _ S.hbar_pos.ne']

def negativeTest (x : ℝ) := cost 1 (-x)

theorem negativeCont : Continuous negativeTest := (costCont 1).comp continuous_neg

theorem negativeBB : IsBoundedBorel negativeTest :=
  ⟨negativeCont.measurable, 1, fun x => costBound zero_le_one (-x)⟩

theorem negativeZero (x : ℝ) : negativeTest x = 0 ↔ 0 ≤ x := by
  rw [negativeTest, cost, Complex.ofReal_eq_zero, clip, max_eq_left_iff, min_le_iff]
  simp

theorem positiveIff (B : Spectrum H) : B.nonnegative ↔ ∀ v, B.bounded negativeTest v = 0 := by
  have he (v : H.E) : B.bounded negativeTest v = 0 ↔ ∀ᵐ e ∂B.law v, 0 ≤ e := by
    rw [← everywhereGraph, ← B.agrees _ negativeBB, graphZero B negativeBB.1]
    exact eventually_congr (Eventually.of_forall negativeZero)
  constructor
  · exact fun hp v => (he v).mpr (positiveAE hp v)
  intro h
  ext v
  rw [zero_apply, ← lawZero B measurableSet_Iio]
  simpa only [ae_iff, not_le, Set.Iio] using (he v).mp (h v)

theorem waitCharLimits (hc : ColumnLimits A.net S J) (ht : Total S.column)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v) {B : Spectrum H}
    (hb : ∀ t v, S.act (.wait t) v = B.bounded (forward hbar t) v) :
    CharLimits (fun i => (A.osc i).dyn.energy) B J A.grid.tail := by
  intro v t
  rw [← waveChar, waveForward S.hbar_pos, ← boundedDiag B (forwardBB _ _), ← hb]
  have hl := strongFixed hc ht hu (.wait (-t * hbar)) v
  apply (tendsto_const_nhds.inner (𝕜 := ℂ) hl).congr
  exact fun i => (transportedInner (J i) _ _).trans (energyLaw (A.osc i).dyn _ t).symm

theorem waitPositive {B : Spectrum H}
    (hl : CharLimits (fun i => (A.osc i).dyn.energy) B J A.grid.tail) : B.nonnegative := by
  let := gridCountable A.grid
  apply (positiveIff B).mpr
  intro v
  apply tendsto_nhds_unique (calculusLimits hl negativeCont negativeBB v)
  apply tendsto_const_nhds.congr
  intro i
  rw [carryApply, (positiveIff _).mp (A.osc i).dyn.positive, map_zero]

theorem dynamicsOfContinuity (h : K1 A.net k) :
    ∃ (D : Dynamics (physicalHilbert h) hbar) (J : ∀ i, Unitary (A.H i) (physicalHilbert h)),
      D.S = reconstruct h ∧ ColumnLimits A.net D.S J := by
  obtain ⟨J, hc⟩ := identifiedColumns h
  have hu (v) := (orbitTest h v).2
  obtain ⟨B, hb⟩ := waitSpectrum hc (reconstructedTotal h) hu
  have hp := waitPositive (waitCharLimits hc (reconstructedTotal h) hu hb)
  choose field stone using fieldSpectrum hc (reconstructedTotal h) (fun v => (orbitTest h v).1) rfl
  exact ⟨⟨reconstruct h, B, hp, stationaryZero _ _ hb, hb, field, stone⟩, J, rfl, hc⟩

end QG.Recognition
