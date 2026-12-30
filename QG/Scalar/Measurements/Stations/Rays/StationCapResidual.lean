import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import QG.Scalar.Measurements.Stations.Waves.StationWavePotential
import QG.Scalar.Measurements.Stations.Cells.StationColumnResidual

/-! Uniform pointwise residual bounds on the cap with a regularized wave mass. -/

noncomputable section

open QG.ScalarModel.Null
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

def stationCapMass (u : ℝ × ℝ → ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  1 + (n:ℝ)*(n+1) * (1 + q.2^2*u q) / q.2^2

theorem stationCapResidual {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {b : ℝ} {u v : ℝ × ℝ → ℝ}, StationWaveControl b 0 B 0 u v →
    ∀ (n : ℕ) (p : ℝ × ℝ), 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
    let a := (n:ℝ)*(n+1)
    let W := stationCapMass u n
    ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p ∧
    (∀ (V Y : ℝ × ℝ → ℝ), |V p - a * (1+p.2^2*u p) / p.2^2| ≤ M →
      stationWaveResidual V Y p = 0 →
      (stationWaveResidual W Y p)^2 ≤ C * stationWaveDensity W Y p) ∧
    (6 ≤ a → ∀ (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Y : ℝ × ℝ → Fin 2 → ℝ),
      ‖A p‖ ≤ M/a → ‖V p - (a * (1+p.2^2*u p) / p.2^2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M →
      ContDiffAt ℝ 2 Y p → stationPolarOperator A V Y p = 0 →
      a * (∑ i, (stationWaveResidual W (fun q => Y q i) p)^2) ≤
        C * ∑ i, stationWaveDensity W (fun q => Y q i) p) := by
  obtain ⟨L, hL, hCoeff⟩ := stationWavePotential_bounds hB 0
  obtain ⟨K, _, hColumn⟩ := stationColumnResidual hL hM
  let C := max L (max ((M+1)^2) K)
  have hLC : L ≤ C := le_max_left _ _
  have hScalarC : (M+1)^2 ≤ C := (le_max_left _ _).trans (le_max_right L _)
  have hKC : K ≤ C := (le_max_right _ _).trans (le_max_right L _)
  refine ⟨C, hL.trans hLC, ?_⟩
  intro b u v hControl n p ht hb hx a W
  let m : ModeIndex := ⟨.scalar, n, 0, fun h => False.elim (h rfl)⟩
  obtain ⟨hu, hv⟩ := hControl.regular p ht hb hx.le
  obtain ⟨hxB, hl, hh, hj⟩ := hControl.bounds p ht hb hx.le
  have hMass : stationWaveMass id u m = W := rfl
  obtain ⟨hW, _, hOne, hScale, hAngular, _, _, _⟩ :=
    hCoeff m id u v p contDiffAt_id hu hv hx hxB hl hh hj
  rw [hMass] at hW hOne hScale hAngular
  have hW₀ : 0 ≤ W p := zero_le_one.trans hOne
  let P := a * (1+p.2^2*u p) / p.2^2
  have hMassAt : W p = 1 + P := rfl
  have hValue (Y : ℝ × ℝ → ℝ) : (Y p)^2 ≤ stationWaveDensity W Y p := by
    calc
      (Y p)^2 ≤ W p * (Y p)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (sq_nonneg (Y p))
      _ ≤ stationWaveDensity W Y p := by
        unfold stationWaveDensity
        exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨hW, hOne, hAngular.trans (mul_le_mul_of_nonneg_right hLC hW₀), ?_, ?_⟩
  · intro V Y hV hEq
    have hGap : |W p - V p| ≤ M+1 := by
      calc
        |W p - V p| = |1 + (P - V p)| := by rw [hMassAt, add_sub_assoc]
        _ ≤ |1| + |P - V p| := abs_add_le _ _
        _ ≤ M+1 := by
          rw [abs_one, abs_sub_comm P (V p), add_comm M 1]
          exact add_le_add le_rfl hV
    have hResidual : stationWaveResidual W Y p = (W p - V p) * Y p := by
      have hChange : stationWaveResidual W Y p =
          stationWaveResidual V Y p + (W p - V p) * Y p := by
        unfold stationWaveResidual
        ring
      rw [hChange, hEq, zero_add]
    rw [hResidual, mul_pow]
    have hSq : (W p - V p)^2 ≤ (M+1)^2 :=
      sq_le_sq.mpr (hGap.trans (le_abs_self _))
    calc
      _ ≤ (M+1)^2 * stationWaveDensity W Y p :=
        mul_le_mul hSq (hValue Y) (sq_nonneg _) (sq_nonneg _)
      _ ≤ C * stationWaveDensity W Y p :=
        mul_le_mul_of_nonneg_right hScalarC ((sq_nonneg _).trans (hValue Y))
  · intro ha A V Y hA hV hY hEq
    have haScale : a ≤ (1+(m.degree:ℝ))^2 := by
      change (n:ℝ)*(n+1) ≤ (1+(n:ℝ))^2
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    have hPrincipal : W p - 1 = P := by rw [hMassAt, add_comm, add_sub_cancel_right]
    have hV' : ‖V p - (W p - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ M := by
      rw [hPrincipal]
      exact hV
    exact (hColumn ha W A V Y p hY hEq hOne (haScale.trans hScale) hA hV').trans
      (mul_le_mul_of_nonneg_right hKC
        (Finset.sum_nonneg fun i _ => (sq_nonneg _).trans (hValue (fun q => Y q i))))

end QG.Scalar.Measurements.Stations
