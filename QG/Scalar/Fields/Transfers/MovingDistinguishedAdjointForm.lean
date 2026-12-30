import QG.Scalar.Fields.Transfers.MovingDistinguishedAdjoint
import QG.Scalar.Fields.Transfers.MovingDistinguishedTrialOriginal

/-! Adjoint of the summed physical row with its exact two-ended order. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private movingDistinguished_midpoint_measurable movingDistinguished_midpoint_majorized
  from QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint
open private movingDistinguishedTrialArgument_measurable
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTrialOriginal

variable {H : Hilbert} {d e : ℕ}

/-- Reversing the soft lists negates the hard momentum transfer. -/
theorem movingDistinguishedPhysicalTransfer_swap (h r : ℝ)
    (p : MovingDistinguishedActive d × MovingDistinguishedActive e) :
    movingDistinguishedPhysicalTransfer h r p.swap = -movingDistinguishedPhysicalTransfer h r p := by
  simp only [movingDistinguishedPhysicalTransfer,Prod.swap,← smul_neg,neg_sub]

/-- The reflected Weyl row evaluates the conjugated coefficient at the
same midpoint. Its two endpoint functions exchange roles. -/
theorem movingDistinguishedMidpointKernel_reverse
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (a l b : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ) (n : ℕ) :
    movingDistinguishedReverseKernel q (movingDistinguishedMidpointKernel q a l b n) =
      movingDistinguishedMidpointKernel (fun p => -q p.swap)
        (fun p => conj (a (p.1.swap,p.2))) (fun p => conj (b (p.1.swap,p.2)))
        (fun p => conj (l (p.1.swap,p.2))) n := by
  funext p
  simp only [movingDistinguishedReverseKernel,movingDistinguishedMidpointKernel,Prod.swap,
    sub_add_cancel,map_mul,smul_neg,← sub_eq_add_neg]
  have hm (k t : Space3) : k - t + (1/2 : ℝ) • t = k - (1/2 : ℝ) • t := by
    module
  rw [hm]
  ring

theorem movingDistinguishedDividedForm_adjoint (S : Sectors H) {u v : H.E}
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
    (hU : ∀ n, MemLp (movingDistinguishedDividedWave (d := d) (n := n) w₁ s₁
      (S.wave (1+(d+n)) u)) 2 ((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))))
    (hV : ∀ n, MemLp (movingDistinguishedDividedWave (d := e) (n := n) w₂ s₂
      (S.wave (1+(e+n)) v)) 2 ((movingDistinguishedActiveMeasure e).prod (volume.prod (dm n)))) :
    movingDistinguishedDividedForm S u v w₁ w₂ s₁ s₂ q K =
      conj (movingDistinguishedDividedForm S v u w₂ w₁ s₂ s₁ (fun p => -q p.swap)
        (fun n => movingDistinguishedReverseKernel q (K n))) := by
  unfold movingDistinguishedDividedForm
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  exact movingDistinguished_transfer_adjoint (movingDistinguishedActiveMeasure d)
    (movingDistinguishedActiveMeasure e) (dm n) hq (hK n) hD (hU n) (hV n) (hMajor n)

set_option maxHeartbeats 1000000 in
/-- The adjoint of the actual completed Fock operator is the specified
reflected Weyl block, with the hard and soft gates exchanged as well
as the endpoint coefficients. -/
theorem movingDistinguished_trial_original_adjoint (S : Sectors H)
    (G₁ G₂ : MovingDistinguishedGuard) (h r : ℝ)
    {a l b : (MovingDistinguishedActive d × MovingDistinguishedActive e) × Space3 → ℂ}
    (ha : Measurable a) (hl : Measurable l) (hb : Measurable b)
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ p k, ‖a (movingDistinguishedTrialArgument h r (p,k))‖ ≤ ‖D p‖)
    (hLeft : ∀ p k, ‖l (p,k)‖ ≤ 1) (hRight : ∀ p k, ‖b (p,k)‖ ≤ 1)
    {T : Op H}
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
      (movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1)
      (movingDistinguishedMidpointKernel (movingDistinguishedPhysicalTransfer 1 1)
        (a ∘ movingDistinguishedTrialArgument h r) (l ∘ movingDistinguishedTrialArgument h r)
        (b ∘ movingDistinguishedTrialArgument h r))) :
    ∀ u v, ⟪u,T.adjoint v⟫_ℂ = movingDistinguishedDividedForm S
      (G₂.prepare S u) (G₁.prepare S v) G₂.hard G₁.hard G₂.soft G₁.soft
      (movingDistinguishedPhysicalTransfer (d := e) (e := d) 1 1)
      (movingDistinguishedMidpointKernel (movingDistinguishedPhysicalTransfer 1 1)
        ((fun p => conj (a (p.1.swap,p.2))) ∘ movingDistinguishedTrialArgument h r)
        ((fun p => conj (b (p.1.swap,p.2))) ∘ movingDistinguishedTrialArgument h r)
        ((fun p => conj (l (p.1.swap,p.2))) ∘ movingDistinguishedTrialArgument h r)) := by
  intro u v
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (T u) v,hT]
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1
  let F := movingDistinguishedTrialArgument (d := d) (e := e) h r
  have hF : Measurable F := movingDistinguishedTrialArgument_measurable h r
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable 1 1
  have hq' : (fun p => -q p.swap) = movingDistinguishedPhysicalTransfer 1 1 := by
    funext p
    simpa only [q,Prod.swap_swap] using (movingDistinguishedPhysicalTransfer_swap 1 1 p.swap).symm
  rw [movingDistinguishedDividedForm_adjoint S _ _ _ _ hq hD
    (fun n => (movingDistinguished_midpoint_measurable hq (ha.comp hF) (hl.comp hF)
      (hb.comp hF) n).aestronglyMeasurable)
    (fun n => ae_of_all _ (movingDistinguished_midpoint_majorized q (a ∘ F) (l ∘ F) (b ∘ F) hMajor
      (fun p k => hLeft (F (p,k)).1 (F (p,k)).2)
      (fun p k => hRight (F (p,k)).1 (F (p,k)).2) n))
    (fun n => G₁.endpoint_memLp S v d n) (fun n => G₂.endpoint_memLp S u e n)]
  simp_rw [starRingEnd_self_apply,movingDistinguishedMidpointKernel_reverse,hq']
  rfl

end QG.Scalar.Fields
