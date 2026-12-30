import QG.Scalar.Laboratory.Resets.PathResetCubicMass
import QG.Scalar.Laboratory.Resets.ResetRowScale

/-! Both physical cubic contractions on a single reset white basis. -/

noncomputable section
open MeasureTheory Set Submodule
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Boson.Removal

/-- Select one reset-adapted white basis and fixed head for the physical
coefficient mass, the weighted energy contraction and the energy graph.
The bounds are uniform over both signs of the phase at a fixed magnitude,
every finite prefix, and the full dilation range `L ≥ 1`. -/
theorem pathReset_uniformPhysicalMasses {c : Constants} {l : Layout} {r : ℝ}
    (R : Reset l r c) :
    ∃ (b : WhiteBasis) (m : ℕ) (C : ℝ) (U K : ℝ),
      (∀ i : Paths.Slot,
        let V := span ℝ (b '' Iio m)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ V) ∧
      (∀ i, b i ∈ whiteWeightedDomain (whiteGraphWeight c.hbar)) ∧
      0 ≤ C ∧ WhitePrefixGraphBound (whiteGraphWeight c.hbar) b C ∧ 0 ≤ U ∧ 0 ≤ K ∧
      ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L → ∀ (t : ℝ) (n : ℕ),
        let B (i a d : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
        cubicCoefficientSq B ≤ U / L ∧
          (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b c.hbar i j *
            ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re ≤
              t ^ 2 * K / L := by
  obtain ⟨b,m,C,hR,he,hm,hC,hprefix⟩ := pathReset_dyadicWhiteBasis_withMoments R
  obtain ⟨C₁,_,hMass⟩ := pathReset_comovingCubicMass (c := c) b m hm
  obtain ⟨C₂,_,hGram⟩ := comovingResetGram (c := c)
  let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
  let P := ∑ i : Fin m, ∑ a : Spins 3, resetMoment (Boson.frame b i.val) (a 0)
  let M := ∑ i ∈ Finset.range m, ‖whiteEnergyMap c.hbar ⟨b i, he i⟩‖ ^ 2
  let N : ℝ := Fintype.card (Spins 3)
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let D (a : ℝ) := 471859200 * V * a ^ 2
  let U := 3 * N * P * D C₁
  let K := 18 * (2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) * N * P * D C₂
  have hD (a : ℝ) : 0 ≤ D a := by dsimp [D, V]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨b,m,C,U,K,hR,he,hC,hprefix,hU,hK,fun A L hL hL' t n => ⟨?_,?_⟩⟩
  · refine (hMass A hL n).trans ?_
    change 3 * (N * resetRowCost C₁ L * P) ≤ U / L
    have h := mul_le_mul_of_nonneg_left (resetRowCost_le_invScale C₁ hL')
      (show 0 ≤ 3 * N * P by positivity)
    convert h using 1 <;> (try dsimp [U, D, V]) <;> ring
  · refine (hGram A hL b m t hC he hprefix hm n).trans ?_
    change 18 * t ^ 2 * ((2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) * (N * resetRowCost C₂ L * P)) ≤ _
    have h := mul_le_mul_of_nonneg_left (resetRowCost_le_invScale C₂ hL')
      (show 0 ≤ 18 * t ^ 2 * (2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) * N * P by positivity)
    convert h using 1 <;> (try dsimp [K, D, V]) <;> ring

end QG.Scalar.Laboratory
