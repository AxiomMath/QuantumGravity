import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

/-! The completed clock read intertwines the signed line and age restrictions. -/

noncomputable section

open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analysed bandProject
open QG.Canonical.BH (LineFibre analysed bandProject)
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedAge

open private coefficient_branches_ae dropTime_ae from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private lineEvent_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}

private def lineCut (j : ℕ) (U : Set ℝ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull (B.clock.line.X.P U)

private theorem cut_commutes_left (j : ℕ) (U : Set ℝ) (A : Op x.H) :
    Commute (lineCut (B := B) j U) ((B.clock.join j).left.pull A) := by
  apply onTotal (QG.Witness.pairTotal (B.clock.join j))
  rintro ⟨u, v⟩
  simp only [lineCut, mul_apply_eq_comp, Split.first, Split.second]

private theorem cut_line (j : ℕ) (U : Set ℝ) (hU : MeasurableSet U)
    {v : (B.clock.H j).E} {y : ℝ → x.H.E} (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j (lineCut (B := B) j U v) (U.indicator y) := by
  let P := lineCut (B := B) j U
  have hAdj : P.adjoint = P := by
    unfold P lineCut
    rw [← QG.Witness.pullAdjoint, (B.clock.line.X.symm U hU).adjoint_eq]
  refine ⟨hy.1.indicator hU.nullMeasurableSet, ?_⟩
  intro u b
  change ⟪(B.clock.join j).pair u b, P v⟫_ℂ = _
  rw [← P.adjoint_inner_left, hAdj]
  change ⟪(B.clock.join j).right.pull (B.clock.line.X.P U) ((B.clock.join j).pair u b), v⟫_ℂ = _
  rw [Split.second, hy.2]
  apply integral_congr_ae
  filter_upwards [B.clock.line.position U hU b] with t ht
  rw [ht]
  by_cases hm : t ∈ U <;> simp [hm]

variable (a : QG.Canonical.BH.Inputs B)

private theorem original_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (U : Set ℝ)
    (hU : MeasurableSet U) (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient
        (QG.Canonical.ClockEntry.originalJoined B.clock j (lineCut (B := B) j U v))
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if clockSpeed B.clock.s j * p.2.1 ∈ U then
          (a.released.completed j hj).coefficient
            (QG.Canonical.ClockEntry.originalJoined B.clock j v) p else 0 := by
  let C := a.released.completed j hj
  let O := QG.Canonical.ClockEntry.originalJoined B.clock j
  let P := lineCut (B := B) j U
  have hc : O (P v) = P (O v) :=
    (DFunLike.congr_fun (cut_commutes_left (B := B) j U
      (bandProject B.clock.data j)).eq v).symm
  obtain ⟨y, hy⟩ := C.line (O v)
  have hcut : LineFibre B.clock j (O (P v)) (U.indicator y) :=
    hc ▸ cut_line j U hU hy
  filter_upwards [C.original v y hy, C.original (P v) _ hcut] with p hp hq
  rw [hq, hp]
  by_cases hm : clockSpeed B.clock.s j * p.2.1 ∈ U
  · simp [hm, analysed]
  · by_cases hdj : p.1.1.1 = j <;>
      simp [hm, hdj, analysed]

private theorem added_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (U : Set ℝ)
    (hU : MeasurableSet U) (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient
        ((B.clockEntry.reversal j hj).positiveJoined (lineCut (B := B) j U v))
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if clockSpeed B.clock.s j * p.2.1 ∈ U then
          (a.released.completed j hj).coefficient
            ((B.clockEntry.reversal j hj).positiveJoined v) p else 0 := by
  let C := a.released.completed j hj
  let K := B.clockEntry.reversal j hj
  let P := lineCut (B := B) j U
  have hc : K.positiveJoined (P v) = P (K.positiveJoined v) :=
    (DFunLike.congr_fun (cut_commutes_left (B := B) j U K.positive).eq v).symm
  obtain ⟨y, hy⟩ := C.line (K.positiveJoined v)
  have hcut : LineFibre B.clock j (K.positiveJoined (P v)) (U.indicator y) :=
    hc ▸ cut_line j U hU hy
  have hz : ∀ᵐ q ∂(a.released.placement (r j)).labelMeasure.prod (volume : Measure Space3),
      C.added (0 : x.H.E) q = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero x.H.E 2 _
  filter_upwards [C.addedLine v y hy, C.addedLine (P v) _ hcut,
    dropTime_ae _ hz] with p hp hq hzero
  rw [hq, hp]
  by_cases hm : clockSpeed B.clock.s j * p.2.1 ∈ U
  · simp [hm]
  · rw [ite_eq_right hm]
    change Real.sqrt (clockSpeed B.clock.s j) •
      C.added (forward 1 (-p.2.1) (r j) •
        U.indicator y (clockSpeed B.clock.s j * p.2.1)) (p.1, p.2.2) = 0
    simp only [Set.indicator_of_notMem hm, smul_zero, hzero]

private theorem coefficient_cut (j : ℕ) (hj : B.clock.s.floor ≤ j) (U : Set ℝ)
    (hU : MeasurableSet U) (v : (B.clock.H j).E) :
    (a.released.completed j hj).coefficient (lineCut (B := B) j U v)
      =ᵐ[sectionMeasure a (r j)] fun p =>
        if clockSpeed B.clock.s j * p.2.1 ∈ U then
          (a.released.completed j hj).coefficient v p else 0 := by
  filter_upwards [coefficient_branches_ae a j hj (lineCut (B := B) j U v),
    coefficient_branches_ae a j hj v, original_cut a j hj U hU v, added_cut a j hj U hU v]
    with p hc hv ho ha
  rw [hc, hv, ho, ha]
  split <;> simp

/-- On either clock sign, the completed coefficient reads the signed line
projection as the literal open age restriction on its native product measure. -/
theorem positive_lineProjection (i : Cell) (hj : B.clock.s.floor ≤ i.dyad)
    (v : (B.clock.H i.dyad).E) :
    (a.released.completed i.dyad hj).positive i.positive
        (MovingOldAnalysis.lineProjection B.clock i v)
      =ᵐ[sectionMeasure a (r i.dyad)] fun q =>
        if q.2.1 ∈ Set.Ioo (4 * r i.dyad * B.clock.s.h i.dyad) ((r i.dyad) ^ 4) then
          (a.released.completed i.dyad hj).positive i.positive v q else 0 := by
  rcases i with ⟨j, side, parity, index⟩
  let I := Set.Ioo (4 * r j * B.clock.s.h j) ((r j) ^ 4)
  let speed := clockSpeed B.clock.s j
  let U := (fun t : ℝ => speed * t) '' I
  have hs : speed ≠ 0 := by
    unfold speed clockSpeed gain
    exact inv_ne_zero (Real.rpow_pos_of_pos (by unfold r; positivity) _).ne'
  have hU : MeasurableSet U :=
    (measurableEmbedding_mulLeft₀ hs).measurableSet_image.mpr measurableSet_Ioo
  have hmem (t : ℝ) : speed * t ∈ U ↔ t ∈ I := by
    constructor
    · rintro ⟨u, hu, he⟩
      exact (mul_left_cancel₀ hs he) ▸ hu
    · exact fun ht => ⟨t, ht, rfl⟩
  have hcut (v' : (B.clock.H j).E) :
      (a.released.completed j hj).coefficient (lineCut (B := B) j U v')
        =ᵐ[sectionMeasure a (r j)] fun q =>
          if q.2.1 ∈ I then (a.released.completed j hj).coefficient v' q else 0 := by
    simpa only [← hmem] using coefficient_cut a j hj U hU v'
  cases side
  · let V := MovingOldAnalysis.lineEvent B.clock ⟨j, false, parity, index⟩
    have hV : MeasurableSet V := lineEvent_measurable B.clock _
    have hreflect : (fun t : ℝ => -t) ⁻¹' V = U := by
      ext t
      change -t ∈ (fun u : ℝ => (-1 : ℝ) * speed * u) '' I ↔ t ∈ U
      simp only [U, Set.mem_image, neg_mul, one_mul, neg_inj]
    change (a.released.completed j hj).coefficient
          (QG.Canonical.ClockEntry.blockMate B.clock j (lineCut (B := B) j V v))
        =ᵐ[sectionMeasure a (r j)] fun q =>
          if q.2.1 ∈ I then (a.released.completed j hj).coefficient
            (QG.Canonical.ClockEntry.blockMate B.clock j v) q else 0
    rw [lineCut, (B.clockEntry.reversal j hj).position V hV, hreflect]
    exact hcut _
  · change (a.released.completed j hj).coefficient
          (lineCut (B := B) j
            ((fun u : ℝ => (1 : ℝ) * speed * u) '' I) v)
        =ᵐ[sectionMeasure a (r j)] fun q =>
          if q.2.1 ∈ I then (a.released.completed j hj).coefficient v q else 0
    simpa only [one_mul] using hcut v

end QG.Scalar.Binding.OccupiedAge
