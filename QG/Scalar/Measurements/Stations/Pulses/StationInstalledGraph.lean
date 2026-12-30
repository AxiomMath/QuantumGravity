import QG.Scalar.Measurements.Stations.Pulses.StationInstalledMoments
import QG.Scalar.Measurements.Stations.Cells.StationColumnRegular

/-! The actual real correction matrix preserves the installed first graph
bound, giving the diagonal writer and reader tests. -/

noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.Scalar.Geometry
open private stationEnergyMap from QG.Scalar.Measurements.Stations.Pulses.StationInstalledMoments
open private abs_entry_le_frobenius from QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private stationEnergy_congr from QG.Scalar.Measurements.Stations.Cells.StationSourceTransport
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι]

/-- The Frobenius bound on the actual correcting matrix gives a graph
bound on each installed column, with loss at most 1 + card(ι × Bool) ε. -/
theorem stationCorrected_graph_bound (c : Constants) {b L ε U : ℝ}
    (hL : 0 < L)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hRaw : ∀ i, let q := toEnergy c (dilate L⁻¹ (raw i))
      SmoothEnergy q ∧ xNorm 1 q ≤ U) :
    ∀ i, let q := toEnergy c (dilate L⁻¹ (installed i))
      SmoothEnergy q ∧ xNorm 1 q ≤ (1 + ε*(Fintype.card (AxisIndex ι):ℝ))*U := by
  intro i q
  obtain ⟨B,hB,_,hEq⟩ := h.2.2
  let f (j : AxisIndex ι) := stationEnergyMap c L (raw j)
  let a (j : AxisIndex ι) := (B-1) j i
  have hColumn : (∑ j, B j i • f j) = f i + ∑ j, a j • f j := by
    dsimp only [a]
    simp [Matrix.one_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]
  have hEnergyEq := stationEnergy_congr c (dilate_congr_amp (inv_pos.mpr hL) (hEq i))
  change q =ᵐ[volume] stationEnergyMap c L (∑ j, B j i • raw j) at hEnergyEq
  simp only [map_sum, map_smul] at hEnergyEq
  change q =ᵐ[volume] ∑ j, B j i • f j at hEnergyEq
  rw [hColumn] at hEnergyEq
  refine ⟨stationCorrected_regular hL h (fun j => (hRaw j).1) i,?_⟩
  rw [xNorm_congr hEnergyEq]
  have hX (j : AxisIndex ι) : X 1 (f j) := (hRaw j).1 1
  obtain ⟨hSum,_,hSumBound⟩ := coordinates_sum Finset.univ
    (fun j => x_smul (a j) (hX j))
  have hNorm (j : AxisIndex ι) : xNorm 1 (a j • f j) = |a j| * xNorm 1 (f j) :=
    xNorm_smul (a j) (hX j)
  simp only [hNorm] at hSumBound
  calc
    _ ≤ xNorm 1 (f i) + ∑ j, |a j| * xNorm 1 (f j) :=
      (xNorm_add_le (hX i) hSum).trans (add_le_add le_rfl hSumBound)
    _ ≤ U + ∑ _j : AxisIndex ι, ε*U := by
      refine add_le_add (hRaw i).2 (Finset.sum_le_sum (fun j _ => ?_))
      exact mul_le_mul ((abs_entry_le_frobenius (B-1) j i).trans hB)
        (hRaw j).2 (xNorm_nonneg _ _) h.1.le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- These are the two diagonal tests on the literal installed array.
The second is also the graph premise of the reader velocity bound. -/
theorem stationCorrected_physical_moments (c : Constants) {N : ℕ} {b L ε B M R : ℝ}
    (hb : 0 < b) (hL : 0 < L) (hZ : 1 ≤ (N:ℝ)/b) (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hR : 4*M*B^2 ≤ R^2)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hIdeal : ∀ i, let q := toEnergy c (dilate L⁻¹ (ideal i))
      Amplitude q ∧ Real.sqrt ((N:ℝ)/b)/B ≤ normAmp q ∧ normAmp q ≤ B*Real.sqrt ((N:ℝ)/b))
    (hRaw : ∀ i, let q := toEnergy c (dilate L⁻¹ (raw i))
      SmoothEnergy q ∧ xNorm 1 q ≤ B*((N:ℝ)/b)*Real.sqrt ((N:ℝ)/b))
    (hMatrix : ε*(Fintype.card (AxisIndex ι):ℝ) ≤ 1)
    (hError : Real.sqrt (c.hbar/b)*ε ≤ 1/(2*B)) :
    ∀ i, let q := toEnergy c (dilate L⁻¹ (installed i))
      c.hbar*(1/(4*c.hbar*B^2))*((N:ℝ)/b) ≤ normAmp q^2 ∧
      M*(normAmp q*xNorm 1 q) ≤ (R*((N:ℝ)/b))^2 := by
  let Z := (N:ℝ)/b
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hU : 0 ≤ B*Z*Real.sqrt Z := by positivity
  intro i q
  obtain ⟨_,hLower,hUpper⟩ := stationCorrected_norm_bounds c hb hL hZ hB h hIdeal hError i
  have hGraph : xNorm 1 q ≤ 2*B*Z*Real.sqrt Z := by
    calc
      _ ≤ (1 + ε*(Fintype.card (AxisIndex ι):ℝ))*(B*Z*Real.sqrt Z) :=
        (stationCorrected_graph_bound c hL h hRaw i).2
      _ ≤ 2*(B*Z*Real.sqrt Z) := mul_le_mul_of_nonneg_right (by linarith only [hMatrix]) hU
      _ = _ := by ring
  have hSquare : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ₀
  refine ⟨?_,?_⟩
  · have hSquareLower : (Real.sqrt Z/(2*B))^2 ≤ normAmp q^2 :=
      pow_le_pow_left₀ (by positivity) hLower 2
    refine le_trans ?_ hSquareLower
    change c.hbar*(1/(4*c.hbar*B^2))*Z ≤ _
    rw [div_pow, hSquare]
    exact le_of_eq (by field_simp [c.quantum.ne',hB₀.ne']; ring)
  · calc
      _ ≤ M*((2*B*Real.sqrt Z)*(2*B*Z*Real.sqrt Z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hUpper hGraph (xNorm_nonneg _ _) (by positivity)) hM
      _ = (4*M*B^2)*Z^2 := by
        calc
          _ = (4*M*B^2)*Z*(Real.sqrt Z)^2 := by ring
          _ = _ := by rw [hSquare]; ring
      _ ≤ R^2*Z^2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
