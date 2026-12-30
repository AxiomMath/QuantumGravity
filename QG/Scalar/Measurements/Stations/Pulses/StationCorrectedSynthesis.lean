import QG.Scalar.Measurements.Stations.Pulses.StationInstalledGraph
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Canonical.StationSources QG.Scalar.Geometry
open scoped Matrix.Norms.Frobenius
open private normAmp_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private stationEnergy_congr from QG.Scalar.Measurements.Stations.Cells.StationSourceTransport
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem stationCorrected_columnNorm {α : Type} [Fintype α] (V : Matrix α Unit ℝ) :
    ‖V‖ = Real.sqrt (∑ i, (V i ())^2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fintype.sum_unique]

/-- The Frobenius cost controls the action on one column of coefficients,
with the identity contribution taken in the coefficient norm. -/
private theorem stationCorrected_matrixColumn {α : Type} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (A : Matrix α Unit ℝ) (hB : ‖B-1‖ ≤ 1) :
    ‖B*A‖ ≤ 2*‖A‖ := by
  have hSplit : B*A = A + (B-1)*A := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hProduct : ‖(B-1)*A‖ ≤ ‖B-1‖*‖A‖ := Matrix.frobenius_norm_mul (B-1) A
  have hSmall : ‖B-1‖*‖A‖ ≤ ‖A‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg A)
  calc
    ‖B*A‖ ≤ ‖A‖ + ‖(B-1)*A‖ := by
      rw [hSplit]
      exact norm_add_le A ((B-1)*A)
    _ ≤ ‖A‖ + ‖A‖ := add_le_add le_rfl (hProduct.trans hSmall)
    _ = 2*‖A‖ := (two_mul _).symm

/-- Transfer the simultaneous raw synthesis costs through the literal
correction, including the adjacent energy products for the Taylor estimate. -/
theorem stationCorrected_synthesisGraph (c : Constants) {ι : Type} [Fintype ι]
    {b L ε m ω : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hω : 0 ≤ ω)
    {ideal raw installed : AxisIndex ι → Amp} (h : corrected b L ε ideal raw installed)
    (hε : ε ≤ 1)
    (hS : ∀ j, SmoothEnergy (toEnergy c (dilate L⁻¹ (raw j))))
    (h₀ : stationSynthesisBound (fun j => dilate L⁻¹ (raw j)) m)
    (hG : ∀ a : AxisIndex ι → ℝ, let q := toEnergy c (∑ j, a j • dilate L⁻¹ (raw j))
      ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ m*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) :
    let g := fun j => dilate L⁻¹ (installed j)
    (∀ j, SmoothEnergy (toEnergy c (g j))) ∧ stationSynthesisBound g (2*m) ∧
    (∀ a : AxisIndex ι → ℝ, let q := toEnergy c (∑ j, a j • g j)
      ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ (2*m)*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) ∧
    (∀ a : AxisIndex ι → ℝ, let q := toEnergy c (∑ j, a j • g j)
      ∀ n : ℕ, n ≤ 2 → xNorm n q * xNorm (n+1) q ≤ (2*m*ω^(n+1))^2 * (∑ j, (a j)^2)) := by
  classical
  dsimp only
  obtain ⟨B, hB, _, hColumns⟩ := h.2.2
  let f (j : AxisIndex ι) := dilate L⁻¹ (raw j)
  let g (j : AxisIndex ι) := dilate L⁻¹ (installed j)
  have hColumn (j : AxisIndex ι) : g j =ᵐ[volume] ∑ i, B i j • f i := by
    refine (dilate_congr_amp (inv_pos.mpr hL) (hColumns j)).trans (EventuallyEq.of_eq ?_)
    funext k l
    simp only [f, dilate, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have transfer (a : AxisIndex ι → ℝ) : ∃ u : AxisIndex ι → ℝ,
      (∑ j, a j • g j) =ᵐ[volume] ∑ i, u i • f i ∧
      Real.sqrt (∑ i, (u i)^2) ≤ 2 * Real.sqrt (∑ j, (a j)^2) := by
    let A := Matrix.replicateCol Unit a
    let u (i : AxisIndex ι) := (B*A) i ()
    refine ⟨u, ?_, ?_⟩
    · filter_upwards [eventually_all.mpr hColumn] with k hk
      calc
        (∑ j, a j • g j) k = ∑ j, a j • (∑ i, B i j • f i) k := by
          simp only [Finset.sum_apply, Pi.smul_apply]
          refine Finset.sum_congr rfl fun j _ => congrArg (a j • ·) ?_
          simpa only [Finset.sum_apply, Pi.smul_apply] using hk j
        _ = (∑ i, u i • f i) k := by
          funext l
          simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, u, A, Matrix.mul_apply,
            Matrix.replicateCol_apply, Complex.ofReal_sum, Complex.ofReal_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · simpa only [stationCorrected_columnNorm, Matrix.replicateCol_apply, u, A] using
        stationCorrected_matrixColumn B A (hB.trans hε)
  have hGraph (a : AxisIndex ι → ℝ) (n : ℕ) (hn : n ≤ 3) :
      xNorm n (toEnergy c (∑ j, a j • g j)) ≤
        (2*m)*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2) := by
    obtain ⟨u, hu, hNorm⟩ := transfer a
    rw [xNorm_congr (stationEnergy_congr c hu)]
    exact (hG u n hn).trans
      ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring))
  refine ⟨stationCorrected_regular hL h hS, ?_, hGraph, ?_⟩
  · intro a
    obtain ⟨u, hu, hNorm⟩ := transfer a
    rw [normAmp_congr hu]
    exact (h₀ u).trans ((mul_le_mul_of_nonneg_left hNorm hm).trans_eq (by ring))
  · intro a n hn
    let q := toEnergy c (∑ j, a j • g j)
    let C := ∑ j, (a j)^2
    change xNorm n q * xNorm (n+1) q ≤ (2*m*ω^(n+1))^2 * C
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      xNorm n q * xNorm (n+1) q ≤
          ((2*m)*ω^n*Real.sqrt ω*Real.sqrt C)*((2*m)*ω^(n+1)*Real.sqrt ω*Real.sqrt C) :=
        mul_le_mul (hGraph a n (by omega)) (hGraph a (n+1) (by omega))
          (xNorm_nonneg _ _) (by positivity)
      _ = ((2*m)*ω^n)^2 * ω * (Real.sqrt ω)^2 * (Real.sqrt C)^2 := by
        rw [pow_succ ω n]
        ring
      _ = (2*m*ω^(n+1))^2 * C := by
        rw [Real.sq_sqrt hω, Real.sq_sqrt hC, pow_succ ω n]
        ring

end QG.Scalar.Measurements.Stations
