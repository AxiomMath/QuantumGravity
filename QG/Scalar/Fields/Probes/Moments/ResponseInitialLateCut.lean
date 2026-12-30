import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineSeries
import QG.Scalar.Fields.Probes.Moments.ResponseInitialClockPlacement

/-! Both maximal graphs on the complete original late-clock component. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open QG.Boson QG.Scalar.Binding QG.Scalar.Microscopic
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.MovingProduct (Cell)
open RadialEmissionBank (PhysicalSources FactorInputs factorUnitary)
open MovingVacancyGeometry (defectReference)
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
  (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)
  (actions : (PhysicalSelectedEmissionCopies.source A G windows S).PhysicalIntertwining)
  {src : PhysicalSources x} {E : FactorInputs src}
  (clock : PhysicalClockFactor.Inputs E f)
  (cover : ∀ j u,
    let T := PhysicalSelectedEmissionCopies.factorInputs A G windows S actions
    T.source.level 0 (j, true) ((clock.defect j).second u) +
      T.source.level 0 (j, false) ((clock.defect j).second u) = (clock.defect j).second u)
  (FockRows : Sectors x.H) (hF : x.F = FockRows.fock c.hbar)
  (D : OccupiedReserve x p n C τ)
  (U : ∀ a : Cell, Between x.H (OccupiedSynthesis.E c n a))
  (hU : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then U a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
  {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)
  (cov : OccupiedActions.AnalysisCovariance (x := x) (n := n) U)
  (covQ : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) (Q j))
  (late : MovingPhysicalLevels.HeadVacancyOrthogonal p .late (defectReference p) Q)
  (hOcc : f.occupied = OccupiedColumn.Reserve.occupy D U hU H cov covQ late)
  (hQ : ∀ j, PhysicalClockFactor.Q clock j = Q j)
  (hτ : τ ≤ 1 / 2)
  (hClock : f.clockRotation = PhysicalClockFactor.unitary clock)
  (hEmission : f.emission = factorUnitary E)

local notation "old" => OccupiedColumn.Reserve.column D U hU H

include cover hF hτ in
/-- Sum the two occupied and emitted clock outputs at the same dyad
weights. The two source coefficients can vary independently by dyad. -/
theorem response_initial_clock_columns_mixed_series :
    ∃ K ≥ (0 : ℝ), ∀ (a d : ℕ → x.H.E) (R : ℝ), 0 ≤ R →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        (‖(old j).second (a j)‖^2 + ‖(clock.defect j).second (d j)‖^2) ≤ R^2) →
      ∃ out, HasSum (fun j => (old j).second (a j) + (clock.defect j).second (d j)) out ∧
        ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * R := by
  obtain ⟨CS, hCS, hSecond⟩ :=
    response_initial_second_series A G windows S actions clock cover FockRows hF
  obtain ⟨CC, hCC, hCosine⟩ := response_old_occupied_column_mixed_price FockRows hF D U hU H hτ
  obtain ⟨band, N, hBand, hFix, hOverlap⟩ := response_old_occupied_column_carrier FockRows hF D U hU H
  refine ⟨2 * Real.sqrt N * CC + CS, by positivity, ?_⟩
  intro a d R hR hSquare
  let s (j : ℕ) := (clock.defect j).second (d j)
  let t (j : ℕ) := (old j).second (a j)
  let α : ℝ := 23/15
  have hSin (I : Finset ℕ) : ∑ j ∈ I, (r j ^ α * ‖s j‖)^2 ≤ R^2 := by
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hSquare I)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨uS, zS, mS, hs, hzS, hmS, hNS⟩ := hSecond d R hR hSin
  let price (j : ℕ) := CC * r j ^ α
  have hPrice (j : ℕ) : 1 ≤ price j :=
    one_le_mul_of_one_le_of_one_le hCC (Real.one_le_rpow (r_one_le j) (by norm_num [α]))
  have hFinite (I : Finset ℕ) : ∑ j ∈ I, (price j * ‖t j‖)^2 ≤ (CC * R)^2 := by
    calc
      _ = CC^2 * ∑ j ∈ I, (r j ^ α)^2 * ‖t j‖^2 := by
        simp only [price, mul_pow, Finset.mul_sum, mul_assoc]
      _ ≤ CC^2 * R^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hSquare I)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  obtain ⟨ht, zC, mC, hzC, hmC, hNC⟩ := response_retained_moment_series FockRows (hbar := c.hbar)
    (fun _ => responseOldColumnEnergy c) band hBand (Nat.cast_nonneg N) hOverlap t
    (fun j => hFix j (a j)) price hPrice (summable_of_sum_le (fun j => sq_nonneg _) hFinite)
    (fun j => hCosine j (a j))
  have hBoundC : ‖zC‖ + ‖mC‖ ≤ 2 * Real.sqrt N * (CC * R) := by
    have h := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun j => sq_nonneg (price j * ‖t j‖)) hFinite)
    rw [Real.sqrt_sq (mul_nonneg (zero_le_one.trans hCC) hR)] at h
    exact hNC.trans (mul_le_mul_of_nonneg_left h (by positivity))
  refine ⟨(∑' j, t j) + uS, ht.hasSum.add hs, zC + zS, mC + mS, graph_add hzC hzS, ?_, ?_⟩
  · apply (response_moment_graph_spectral FockRows 2 _ _).mpr
    exact graph_add ((response_moment_graph_spectral FockRows 2 _ _).mp hmC)
      ((response_moment_graph_spectral FockRows 2 _ _).mp hmS)
  · rw [add_mul, mul_assoc (2 * Real.sqrt N) CC R]
    linarith only [norm_add_le zC zS, norm_add_le mC mS, hBoundC, hNS]

include cover hF hOcc hQ hτ hClock hEmission in
/-- Use the original late clock square sum to extract the whole
inverse-occupied and inverse-emitted component. The cosine uses the old
energy carrier and the two sine components use their literal carriers. -/
theorem response_initial_late_clock_mixed_graph :
    ∃ K ≥ (0 : ℝ), ∀ (u : x.H.E) (R : ℝ), 0 ≤ R →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ))^2 *
        (‖response_initialClockColumn clock u (j, false)‖^2 +
          ‖response_initialClockColumn clock u (j, true)‖^2) ≤ R^2) →
      ∃ uLate, HasSum (fun j => PhysicalClockFactor.Q clock j u) uLate ∧
        let out := f.emission.symm (f.occupied.symm (f.clockRotation uLate))
        ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * R := by
  obtain ⟨K, hK, hSeries⟩ := response_initial_clock_columns_mixed_series A G windows S actions
    clock cover FockRows hF D U hU H hτ
  refine ⟨K, hK, ?_⟩
  intro u R hR hSquare
  let a j := PhysicalClockFactor.cosine clock j u
  let d j := PhysicalClockFactor.sine clock j u
  have ha (j : ℕ) : response_initialClockColumn clock u (j, false) = (old j).second (a j) :=
    response_initial_cosine_column_eq D U hU H clock cov covQ late hOcc hQ j u
  have hd (j : ℕ) : response_initialClockColumn clock u (j, true) = (clock.defect j).second (d j) := rfl
  obtain ⟨out, hSum, z, m, hz, hm, hN⟩ := hSeries a d R hR (by simpa only [ha, hd] using hSquare)
  let V := (f.clockRotation.trans f.occupied.symm).trans f.emission.symm
  have hv (j : ℕ) : V (PhysicalClockFactor.Q clock j u) =
      (old j).second (a j) + (clock.defect j).second (d j) := by
    change f.emission.symm (f.occupied.symm (f.clockRotation (PhysicalClockFactor.Q clock j u))) = _
    rw [hEmission, hClock, ← ha]
    simpa only [a, d, response_initialClockColumn, Bool.false_eq_true, ite_false,
      map_zero, add_zero, sub_zero] using (PhysicalClockFactor.relative_columns clock j u 0).1
  let uLate := V.symm out
  have hLate : HasSum (fun j => PhysicalClockFactor.Q clock j u) uLate :=
    ((hSum.congr_fun hv).map V.symm V.symm.continuous).congr_fun fun j => (V.symm_apply_apply _).symm
  exact ⟨uLate, hLate, z, m, V.apply_symm_apply out ▸ hz, V.apply_symm_apply out ▸ hm, hN⟩

include cover hF hOcc hQ hτ hClock hEmission in
/-- The placed original late-bin projections pay the complete late-clock
inverse cut directly after the inverse particle and regular factors. -/
theorem response_initial_placed_late_clock_mixed_graph
    {J' : ℝ} (Y : QG.Canonical.BH.HighClock x f J')
    (hFull : ∀ j v, PhysicalClockFactor.Q clock j v = lateProjection Y j v)
    {lo hi : ℝ} (hlo : 0 < lo)
    (hPut : ∀ j ≥ Y.s.floor, ∀ u : (Y.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (OpeningSourceBands.cutPut Y j u) k σ ≠ 0 →
        Body.energy c k ∈ Icc (lo * r j) (hi * r j)) :
    ∃ K ≥ (0 : ℝ), ∀ (v y : x.H.E),
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      Graph (x.F.energy.power (23/15)) pre y →
      ∃ uLate, HasSum (fun j => PhysicalClockFactor.Q clock j u) uLate ∧
        let out := f.emission.symm (f.occupied.symm (f.clockRotation uLate))
        ∃ z m, Graph ((FockRows.fock c.hbar).energy.power (1/2)) out z ∧
          ResponseMomentGraph FockRows 2 out m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖ := by
  obtain ⟨K, hK, hCut⟩ := response_initial_late_clock_mixed_graph A G windows S actions
    clock cover FockRows hF D U hU H cov covQ late hOcc hQ hτ hClock hEmission
  obtain ⟨L, hL, hBudget⟩ := response_initial_clock_square_before_placement clock Y hFull hlo hPut
    (q := 23/15) (by norm_num)
  refine ⟨K * L, by positivity, ?_⟩
  intro v y pre u hy
  simpa only [mul_assoc] using hCut u (L * ‖y‖) (mul_nonneg hL (norm_nonneg _))
    (hBudget v y hy)

end QG.Scalar.Fields
