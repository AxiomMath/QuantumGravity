import QG.Scalar.Scattering.LateTime.Waves.LateManyScreen
import QG.Scalar.Scattering.LateTime.Waves.LateManySum
import QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear

/-! Projection of finite phase coefficients to a regular, physical
Bose-symmetric row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private symmetricSector_zero from QG.Scalar.Scattering.Radial.Injections
open private valid_sum sectorInner_sum_right from QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear

/-- Project all Cartesian slots of a finite split phase row. Every
symmetric test retains the same pairing, with bounds uniform in the
date, energy cap and leg floor at fixed arity. -/
theorem late_many_project (c : Constants) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {t E δ D L : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → 0 ≤ L →
      ∀ f : SignedPhasePartition n → Sector n,
        (∀ p, LateManyProfile c E D L (f p)) →
        (∀ p, ¬ FieldMany p → f p = 0) →
        (∀ p k i, f p k i ≠ 0 → ∀ j, δ ≤ ‖k j‖) →
        ∃ U : Sector n, SymmetricSector U ∧ LateManyRow c t E (C*D) (C*(D+L)/δ) U ∧
          ∀ V, SymmetricSector V → sectorInner V U = sectorInner V (signedPhaseSector c t f) := by
  classical
  obtain ⟨A, hA, hScreen⟩ := late_many_screen c n
  let I := SignedPhasePartition n × Spins n
  let Q := (Fintype.card I : ℝ)
  let C := Q*(1+A)
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hQC : Q ≤ C := le_mul_of_one_le_right hQ (le_add_of_nonneg_right hA)
  have hQAC : Q*A ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hQ
  refine ⟨C, hQ.trans hQC, ?_⟩
  intro t E δ D L hδ hD hL f hf hZero hFloor
  let J := A*(D+L)/δ
  have hJ : 0 ≤ J := by positivity [hδ.1]
  have hSlot (q : I) :
      ∃ U : Sector n, SymmetricSector U ∧ LateManyRow c t E D J U ∧
        ∀ V, SymmetricSector V →
          sectorInner V U = ∫ k, conj (V k q.2) * (signedPhaseFactor c q.1 t k * f q.1 k q.2) := by
    by_cases hp : FieldMany q.1
    · exact hScreen hδ hD hL q.1 hp q.2 (fun k => f q.1 k q.2)
        (fun k hk => ⟨((hf q.1).support k q.2 hk).1, ((hf q.1).support k q.2 hk).2,
          hFloor q.1 k q.2 hk⟩) (fun k => (hf q.1).size k q.2)
        (fun k l => (hf q.1).lip k l q.2)
    · refine ⟨0, symmetricSector_zero n, LateManyRow.zero.mono le_rfl hD hJ, ?_⟩
      intro V _
      simp [sectorInner, hZero q.1 hp]
  choose U hSym hRow hPair using hSlot
  have hRowSum : LateManyRow c t E (Q*D) (Q*J) (∑ q, U q) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Q] using
      (LateManyRow.sum (A := fun _ : I => D) (B := fun _ : I => J)
        Finset.univ (fun q _ => hRow q))
  have hPrice : Q*J ≤ C*(D+L)/δ := by
    calc
      _ = (Q*A)*(D+L)/δ := by dsimp only [J]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQAC (add_nonneg hD hL)) hδ.1.le
  refine ⟨∑ q, U q, valid_sum U hSym,
    hRowSum.mono le_rfl (mul_le_mul_of_nonneg_right hQC hD) hPrice, ?_⟩
  intro V hV
  have hMem (q : I) :
      MemLp (fun k => signedPhaseFactor c q.1 t k * f q.1 k q.2) 2 volume := by
    have hLipschitz : LipschitzWith ⟨L,hL⟩ (fun k => f q.1 k q.2) := by
      apply LipschitzWith.of_dist_le_mul
      intro k l
      rw [dist_eq_norm, dist_eq_norm]
      exact (hf q.1).lip k l q.2
    have hPhase : Continuous (signedPhaseFactor c q.1 t) := by
      unfold signedPhaseFactor cis
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (signedPhaseEnergy_continuous c q.1))))
    refine (hPhase.mul hLipschitz.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Shell n) 1) fun k hk => ?_)
    change signedPhaseFactor c q.1 t k * f q.1 k q.2 = 0
    by_contra hn
    exact hk (mem_closedBall_zero_iff.mpr ((hf q.1).support k q.2 (right_ne_zero_of_mul hn)).1)
  calc
    sectorInner V (∑ q, U q) = ∑ q, sectorInner V (U q) :=
      sectorInner_sum_right V U hV.1 (fun q => (hSym q).1)
    _ = ∑ q : I, ∫ k, conj (V k q.2) * (signedPhaseFactor c q.1 t k * f q.1 k q.2) :=
      Finset.sum_congr rfl fun q _ => hPair q V hV
    _ = ∫ k, ∑ q : I, conj (V k q.2) * (signedPhaseFactor c q.1 t k * f q.1 k q.2) :=
      (integral_finsetSum _ fun q _ => (hV.1 q.2).star.integrable_mul (hMem q)).symm
    _ = sectorInner V (signedPhaseSector c t f) := by
      unfold sectorInner
      apply integral_congr_ae
      refine Eventually.of_forall fun k => ?_
      change (∑ q : SignedPhasePartition n × Spins n,
        conj (V k q.2) * (signedPhaseFactor c q.1 t k * f q.1 k q.2)) =
          ∑ i, conj (V k i) * signedPhaseSector c t f k i
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [signedPhaseSector, Finset.mul_sum]

end QG.Scalar.Scattering
