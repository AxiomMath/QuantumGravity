import QG.Scalar.Fields.Transfers.MovingDistinguishedEndpoint
import QG.Scalar.Fields.Transfers.MovingDistinguishedOperator
import QG.Scalar.Fields.Transfers.MovingDistinguishedDividedForm

/-! Bounded operator realization of the divided distinguished form. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {H : Hilbert} {d e : ℕ}

set_option maxHeartbeats 1600000 in
/-- The two-ended form of the actual weighted transfer defines a bounded
operator whenever the preparations supply the two endpoint rows and
the summed form price. Its matrix entries are exactly the original
Fock spectator sum. -/
theorem movingDistinguished_bounded_realization (S : Sectors H) (P Q : Op H)
    (w₁ w₂ s₁ s₂ : Space3 → ℝ)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖)
    (hP : ∀ u n, MemLp (movingDistinguishedDividedWave (d := d) (n := n) w₁ s₁
      (S.wave (1+(d+n)) (P u))) 2 ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))))
    (hQ : ∀ v n, MemLp (movingDistinguishedDividedWave (d := e) (n := n) w₂ s₂
      (S.wave (1+(e+n)) (Q v))) 2 ((movingDistinguishedActiveMeasure e).prod (volume.prod (dm n))))
    {C : ℝ} (hC : 0 ≤ C)
    (hPrice : ∀ u v,
      Summable (fun n => ‖movingDistinguishedDividedTerm S (P u) (Q v) w₁ w₂ s₁ s₂ q K n‖) ∧
      ‖movingDistinguishedDividedForm S (P u) (Q v) w₁ w₂ s₁ s₂ q K‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃ T : Op H, ‖T‖ ≤ C ∧
      ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S (P u) (Q v) w₁ w₂ s₁ s₂ q K := by
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  choose A hA using fun n =>
    movingDistinguished_endpoint_column S P w₁ s₁ d n (fun u => hP u n)
  choose B hB using fun n =>
    movingDistinguished_endpoint_column S Q w₂ s₂ e n (fun v => hQ v n)
  choose R hR hRep using fun n =>
    movingDistinguished_transfer_operator μ ν (dm n) hq (hK n) hD (hMajor n)
  let t (u v : H.E) := movingDistinguishedDividedTerm S (P u) (Q v) w₁ w₂ s₁ s₂ q K
  let F (u v : H.E) := movingDistinguishedDividedForm S (P u) (Q v) w₁ w₂ s₁ s₂ q K
  have hTerm (u v : H.E) (n : ℕ) : t u v n = ⟪A n u,R n (B n v)⟫_ℂ := by
    have hB' := movingDistinguishedTransfer_congr μ ν (dm n) hq (K n) (hB n v)
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA n u,hB',hRep n (B n v)] with p hp hq hr
    rw [RCLike.inner_apply,hp,hr,hq]
    exact mul_comm _ _
  have hSum (u v : H.E) : Summable (t u v) := (hPrice u v).1.of_norm
  let G : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F
      (by
        intro u v z
        change (∑' n, t (u+v) z n) = (∑' n, t u z n) + ∑' n, t v z n
        rw [← (hSum u z).tsum_add (hSum v z)]
        apply tsum_congr
        intro n
        simp only [hTerm,map_add,inner_add_left])
      (by
        intro c u v
        change (∑' n, t (c • u) v n) = conj c * (∑' n, t u v n)
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        simp only [hTerm,map_smul,inner_smul_left])
      (by
        intro u v z
        change (∑' n, t u (v+z) n) = (∑' n, t u v n) + ∑' n, t u z n
        rw [← (hSum u v).tsum_add (hSum u z)]
        apply tsum_congr
        intro n
        simp only [hTerm,map_add,inner_add_right])
      (by
        intro c u v
        change (∑' n, t u (c • v) n) = c * (∑' n, t u v n)
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        simp only [hTerm,map_smul,inner_smul_right])
  let T₀ := InnerProductSpace.continuousLinearMapOfBilin
    (G.mkContinuous₂ C fun u v => (hPrice u v).2)
  let T := T₀.adjoint
  have hT (u v : H.E) : ⟪u,T v⟫_ℂ = F u v := by
    change ⟪u,T₀.adjoint v⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v
  refine ⟨T,T.opNorm_le_bound hC ?_,hT⟩
  intro v
  by_cases hz : T v = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  · have hv := (hPrice (T v) v).2
    change ‖F (T v) v‖ ≤ C * ‖T v‖ * ‖v‖ at hv
    rw [← hT,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at hv
    rw [← Complex.ofReal_pow] at hv
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),pow_two,mul_right_comm] at hv
    exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hz)

end QG.Scalar.Fields
