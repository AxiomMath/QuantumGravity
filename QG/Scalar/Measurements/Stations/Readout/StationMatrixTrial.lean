import QG.Scalar.Measurements.Stations.Readout.StationRawComparison
import QG.Scalar.Measurements.Stations.Recovery.StationRestricted

/-! Finite idle tests of the unhalved error, including arbitrary input densities. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition
open private localTestOp_norm localTestOp_read from QG.Scalar.Laboratory.Controls.LabTerminalPrivacy
open private coordinates_exists from QG.Scalar.BlackHoles.Binding.Receipts.TrainJointRead
open private coordinate_block_pull from QG.Scalar.Measurements.Stations.Recovery.StationRestricted

set_option autoImplicit false

variable {H K I Y : Hilbert} {n : ℕ} {δ : ℝ}

private def trialMatrix (A : Fin n → Fin n → Op H) : Op (joint H (Fin n)) :=
  ∑ i, ∑ j, unitBlock i j (A i j)

private theorem trialMatrix_entry (A : Fin n → Fin n → Op H) (u v : Idle H (Fin n)) :
    ⟪u,trialMatrix A v⟫_ℂ = ∑ i, ∑ j, ⟪u i,A i j (v j)⟫_ℂ := by
  simp only [trialMatrix,sum_apply,inner_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    unitBlockEntry (K := H) i j (A i j) u v

private theorem trialMatrix_channel (C : Channel H K) (A : Fin n → Fin n → Op K)
    (hA : matrixBound A) :
    ‖trialMatrix (fun i j => C.pull (A i j))‖ ≤ 1 := by
  have h := (pullNorm (extendOp (Fin n) C.toOperation) (trialMatrix A)).trans (localTestOp_norm A hA)
  simpa only [trialMatrix,map_sum,extendedBlock] using h

/-- One unit input on a finite idle suffices for each matrix test. -/
theorem stationRestrictedPure {Φ Ψ : Pull H K} {M : Algebra K}
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) (hδ : 0 ≤ δ)
    (h : ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → Op K,
      (∀ i j, A i j ∈ M) → matrixBound A → ∀ v : Fin n → H.E, ∑ i, ‖v i‖^2 = 1 →
        ‖(∑ i, ∑ j, ⟪v i,Φ (A i j) (v j)⟫_ℂ) -
          (∑ i, ∑ j, ⟪v i,Ψ (A i j) (v j)⟫_ℂ)‖ ≤ δ) :
    restrictedError Φ Ψ M δ := by
  refine ⟨hΦ,hΨ,?_⟩
  intro n ρ A hM hA
  by_cases hn : 0 < n
  · let B := trialMatrix (fun i j => Φ (A i j) - Ψ (A i j))
    have hUnit (v : Idle H (Fin n)) (hv : ‖v‖ = 1) : ‖⟪v,B v⟫_ℂ‖ ≤ δ := by
      have hsq : ∑ i, ‖v i‖^2 = 1 := by
        simpa only [tsum_fintype,hv,one_pow] using (idleSquare v).tsum_eq
      unfold B
      rw [trialMatrix_entry (H := H)]
      simp only [sub_apply,inner_sub_right,Finset.sum_sub_distrib]
      exact h n hn A hM hA (fun i => v i) hsq
    have hScale (v : Idle H (Fin n)) : ‖⟪v,B v⟫_ℂ‖ ≤ δ*‖v‖^2 := by
      by_cases hv : v = 0
      · simp [hv]
      have hp := norm_pos_iff.mpr hv
      let z : ℂ := (‖v‖ : ℂ)
      have hz : ‖z‖ = ‖v‖ := Complex.norm_real _ |>.trans (Real.norm_of_nonneg (norm_nonneg _))
      have hnz : z ≠ 0 := norm_pos_iff.mp (hz.trans_gt hp)
      let u := z⁻¹ • v
      have hu : ‖u‖ = 1 := by unfold u; rw [norm_smul,norm_inv,hz,inv_mul_cancel₀ hp.ne']
      have he : z • u = v := smul_inv_smul₀ hnz _
      calc
        _ = ‖⟪z • u,B (z • u)⟫_ℂ‖ := by rw [he]
        _ = ‖v‖ * (‖v‖ * ‖⟪u,B u⟫_ℂ‖) := by
          rw [map_smul,inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,hz]
        _ ≤ ‖v‖ * (‖v‖ * δ) := by gcongr; exact hUnit u hu
        _ = _ := by ring
    rw [← localTestOp_read]
    change ‖ρ.read B‖ ≤ δ
    simpa only [mul_one] using (readSum ρ B).norm_le_of_bounded (ρ.trace_one.mul_left δ)
      (fun j => hScale (ρ.vec j))
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,norm_zero] using hδ

/-- Lift the measured matrix onto the actual equipment and the chosen idle. -/
def stationIdleTest (J : Split H I Y) (b : HilbertBasis (Fin n) ℂ I.E)
    (A : Fin n → Fin n → Op H) : Op Y :=
  ∑ i, ∑ j, J.left.pull (A i j) * J.right.pull (outer (b i) (b j))

theorem stationIdleTest_norm (J : Split H I Y) (b : HilbertBasis (Fin n) ℂ I.E)
    (C : Channel H K) (A : Fin n → Fin n → Op K) (hA : matrixBound A) :
    ‖stationIdleTest J b (fun i j => C.pull (A i j))‖ ≤ 1 := by
  obtain ⟨U,hU⟩ := coordinates_exists J b
  have h := (pullNorm (inclusionChannel U.toLinearIsometry).toOperation
    (trialMatrix (fun i j => C.pull (A i j)))).trans (trialMatrix_channel C A hA)
  simpa only [stationIdleTest,trialMatrix,map_sum,coordinate_block_pull J b U hU] using h

end QG.Scalar.Measurements.Stations
