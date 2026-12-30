import QG.Scalar.Fields.Transfers.MovingDistinguishedTrial
import QG.Scalar.Fields.Transfers.MovingDistinguishedEndpoint

/-! The entire sequence of guarded removed waves has the same
square-summable bound as the capped hard energy expectation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private movingDistinguished_rows_normSq movingDistinguished_toLp_normSq
  from QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy
open private movingDistinguished_reindex from QG.Scalar.Fields.Transfers.MovingDistinguishedForm
open private movingDistinguished_physical_support from QG.Scalar.Fields.Transfers.MovingDistinguishedPhysical
open private movingDistinguished_cap_graph from QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint

variable {H : Hilbert}

set_option maxHeartbeats 950000 in
/-- Uniformly over the unchanged occupations, the entire guarded
endpoint costs its two measured caps and the two profile norms. -/
theorem MovingDistinguishedGuard.endpoint_squareSum (G : MovingDistinguishedGuard) (S : Sectors H) (d : ℕ)
    (A : ∀ n, H.E →ₗ[ℂ] Lp ℂ 2 ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))))
    (hA : ∀ u n, ∀ᵐ p ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n)),
      A n u p = movingDistinguishedDividedWave G.hard G.soft (S.wave (1+(d+n)) (G.prepare S u)) p)
    (u : H.E) :
    Summable (fun n => ‖A n u‖^2) ∧
      (∑' n, ‖A n u‖^2) ≤ (G.price S d * ‖u‖)^2 := by
  let P := (sharpAdditiveObservable G.hard G.hardMeas).spectral S
  let U := G.softOp S u
  obtain ⟨y,hy,hyB⟩ := movingDistinguished_cap_graph P G.hardCap_nonneg G.hardNorm_nonneg
    G.hardProfile_meas G.hardProfile_bound G.hardProfile_support U
  let b (n : ℕ) := G.softCap^d * ∫ p, ‖movingDistinguishedWave G.hard
    (S.wave (1+n) (G.prepare S u)) p‖^2 ∂(dm 1).prod (dm n)
  have hb₀ (n : ℕ) : 0 ≤ b n :=
    mul_nonneg (pow_nonneg G.softCap_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hb, hb'⟩ := movingDistinguished_reindex
    ((movingDistinguished_rows_normSq S G.hardMeas G.hardLeg hy).mul_left (G.softCap^d))
    hb₀ d
  have hTerm (n : ℕ) : ‖A n u‖^2 ≤ b (d+n) := by
    obtain ⟨hi,h⟩ := movingDistinguishedDivided_norm G.hardMeas G.softMeas G.hardLeg G.softLeg
      (S.valid (1+(d+n)) (G.prepare S u))
      (movingDistinguished_physical_support S G.hardMeas G.softMeas
        ⟨G.hardProfile_meas,G.hardNorm,G.hardProfile_bound⟩ G.softProfile_borel G.softProfile_support u _)
    have he : A n u = hi.toLp _ := by
      apply Lp.ext
      filter_upwards [hA u n, hi.coeFn_toLp] with p h₁ h₂
      exact h₁.trans h₂.symm
    rw [he, movingDistinguished_toLp_normSq hi]
    rw [← (movingDistinguished_sector_norm G.hardMeas G.hardLeg
      (S.valid (1+(d+n)) (G.prepare S u))).2] at h
    exact h
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖A n u‖) hTerm hb
  refine ⟨hs,(hs.tsum_le_tsum hTerm hb).trans (hb'.trans ?_)⟩
  refine (mul_le_mul_of_nonneg_left hyB (pow_nonneg G.softCap_nonneg _)).trans ?_
  have hU : ‖U‖ ≤ ‖G.softOp S‖ * ‖u‖ := (G.softOp S).le_opNorm u
  calc
    G.softCap^d * (G.hardCap * G.hardNorm^2 * ‖U‖^2) ≤
        G.softCap^d * (G.hardCap * G.hardNorm^2 * (‖G.softOp S‖ * ‖u‖)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU 2)
        (mul_nonneg G.hardCap_nonneg (sq_nonneg _))) (pow_nonneg G.softCap_nonneg _)
    _ = _ := by
      unfold MovingDistinguishedGuard.price
      simp only [mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg G.softCap_nonneg _) G.hardCap_nonneg)]
      ring

end QG.Scalar.Fields
