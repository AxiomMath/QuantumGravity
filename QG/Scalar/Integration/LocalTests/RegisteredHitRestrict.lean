import QG.Scalar.Integration.LocalTests.RegisteredHitProduct

/-! Closed ball cuts on specified positions in a labelled product. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Recognition Scattering Canonical.RadialDelay
open private toShell_preserving lpMultiplier from QG.Canonical.RadialDelay
open private lpMultiplier_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer

set_option autoImplicit false

private theorem hitMask_norm {Z : Type} (S : Set Z) (z : Z) : ‖ind S z‖ ≤ 1 := by
  by_cases h : z ∈ S <;> simp [ind, h]

private def hitMask {Z : Type} {ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {S : Set Z} (hS : MeasurableSet S) :
    PiLp 2 (fun _ : ι => Lp ℂ 2 μ) →L[ℂ] PiLp 2 (fun _ : ι => Lp ℂ 2 μ) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Lp ℂ 2 μ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (lpMultiplier (ind S) (indBB hS) (hitMask_norm S)).comp (PiLp.proj 2 _ i))

private theorem hitMask_ae {Z : Type} {ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {S : Set Z} (hS : MeasurableSet S)
    (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) (i : ι) :
    ⇑(hitMask hS u i) =ᵐ[μ] S.indicator ⇑(u i) := by
  change ⇑(lpMultiplier (ind S) (indBB hS) (hitMask_norm S) (u i)) =ᵐ[μ] _
  filter_upwards [lpMultiplier_ae (indBB hS) (hitMask_norm S) (u i)] with z hz
  rw [hz, Pi.mul_apply]
  by_cases h : z ∈ S <;> simp [ind, h]

private theorem hitBox_measurable {n : ℕ} (A : Finset (Fin n)) (R : ℝ) :
    MeasurableSet {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R} := by
  have hLeg (i : Fin n) : Measurable (fun z : Position n => positionLeg z i) :=
    (measurable_pi_apply i).comp (toShell_preserving n).measurable
  have hBox : {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R} =
      ⋂ i : A, {z : Position n | ‖positionLeg z (i : Fin n)‖ ≤ R} := by
    ext z
    exact ⟨fun h => mem_iInter.mpr fun i => h i i.property,
      fun h i hi => mem_iInter.mp h ⟨i, hi⟩⟩
  rw [hBox]
  exact MeasurableSet.iInter fun i => measurableSet_le (hLeg i).norm measurable_const

/-- Restrict the specified positions to a closed ball. -/
def hitRestrict {n : ℕ} (A : Finset (Fin n)) (R : ℝ) : HitTuple n →L[ℂ] HitTuple n :=
  hitMask (hitBox_measurable A R)

theorem hitRestrict_ae {n : ℕ} (A : Finset (Fin n)) (R : ℝ)
    (u : HitTuple n) (s : Spins n) :
    ⇑(hitRestrict A R u s) =ᵐ[volume]
      {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R}.indicator ⇑(u s) :=
  hitMask_ae (hitBox_measurable A R) u s

private theorem hitBall_measurable (R : ℝ) : MeasurableSet {z : Space3 | ‖z‖ ≤ R} :=
  measurableSet_le continuous_norm.measurable measurable_const

/-- The closed ball restriction on the one-leg space, component by component. -/
def hitLegRestrict (R : ℝ) : HitLeg →L[ℂ] HitLeg :=
  hitMask (hitBall_measurable R)

theorem hitLegRestrict_ae (R : ℝ) (u : HitLeg) (s : Component) :
    ⇑(hitLegRestrict R u s) =ᵐ[volume] {z : Space3 | ‖z‖ ≤ R}.indicator ⇑(u s) :=
  hitMask_ae (hitBall_measurable R) u s

theorem hitRestrict_product {n : ℕ} (A : Finset (Fin n)) (R : ℝ) (f : Fin n → HitLeg) :
    hitRestrict A R (hitProduct f) =
      hitProduct (fun i => if i ∈ A then hitLegRestrict R (f i) else f i) := by
  let g (i : Fin n) : HitLeg := if i ∈ A then hitLegRestrict R (f i) else f i
  change hitRestrict A R (hitProduct f) = hitProduct g
  apply PiLp.ext
  intro s
  apply Lp.ext
  have hLeg (i : Fin n) : ∀ᵐ z : Position n ∂volume,
      hitLegRestrict R (f i) (s i) (positionLeg z i) =
        {k : Space3 | ‖k‖ ≤ R}.indicator ⇑(f i (s i)) (positionLeg z i) :=
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).comp
      (toShell_preserving n).quasiMeasurePreserving).ae (hitLegRestrict_ae R (f i) (s i))
  filter_upwards [hitRestrict_ae A R (hitProduct f) s, hitProduct_ae f s,
    hitProduct_ae g s, ae_all_iff.mpr hLeg] with z hMask hf hg hLeg
  rw [hMask, hg]
  by_cases hBox : z ∈ {z : Position n | ∀ i ∈ A, ‖positionLeg z i‖ ≤ R}
  · rw [indicator_of_mem hBox, hf]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · have hIn : positionLeg z i ∈ {k : Space3 | ‖k‖ ≤ R} := hBox i hi
      rw [show g i = hitLegRestrict R (f i) from ite_eq_left hi, hLeg i, indicator_of_mem hIn]
    · rw [show g i = f i from ite_eq_right hi]
  · rw [indicator_of_notMem hBox]
    symm
    change ¬ (∀ i ∈ A, ‖positionLeg z i‖ ≤ R) at hBox
    obtain ⟨i, hi⟩ := not_forall.mp hBox
    obtain ⟨hi, hBad⟩ := not_imp.mp hi
    have hOut : positionLeg z i ∉ {k : Space3 | ‖k‖ ≤ R} := hBad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [show g i = hitLegRestrict R (f i) from ite_eq_left hi, hLeg i, indicator_of_notMem hOut]

end QG.Scalar.Integration.RegisteredNearby
