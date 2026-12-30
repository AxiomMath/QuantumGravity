import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveFree

/-! Strong free limits with unchanged spectator phases on the original
direct-integral carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Recognition
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

private theorem collisionFibre_freeLimit {X E G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : E →L[ℂ] G) (U : ℝ → E ≃ₗᵢ[ℂ] E) (u : Lp E 2 μ) (uFree : ℝ → Lp E 2 μ)
    (phase : ℝ → X → ℂ) (hphase : ∀ t z, ‖phase t z‖ = 1)
    (hU : ∀ t, ∀ᵐ z ∂μ, uFree t z = phase t z • U t (u z))
    (hA : ∀ w, Tendsto (fun t => A (U t w)) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => A.compLp (uFree t)) (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  let g (n : ℕ) := A.compLp (uFree (t n))
  have hg (n : ℕ) : ∀ᵐ z ∂μ, g n z = phase (t n) z • A (U (t n) (u z)) := by
    filter_upwards [A.coeFn_compLp (uFree (t n)), hU (t n)] with z ha hu
    rw [show g n z = A (uFree (t n) z) from ha, hu, map_smul]
  have hDom (n : ℕ) : ∀ᵐ z ∂μ, ‖g n z‖ ≤ ‖A‖ * ‖u z‖ := by
    filter_upwards [hg n] with z hz
    rw [hz, norm_smul, hphase, one_mul, ← (U (t n)).norm_map (u z)]
    exact A.le_opNorm _
  have hLim : ∀ᵐ z ∂μ, Tendsto (fun n => ‖g n z‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hg] with z hz
    simpa only [hz, norm_smul, hphase, one_mul, norm_zero, Function.comp_def] using
      ((hA (u z)).comp ht).norm
  have hInt : Integrable (fun z => (‖A‖ * ‖u z‖)^2) μ := by
    simpa only [mul_pow] using ((Lp.memLp u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (‖A‖^2)
  exact tendsto_L2_zero_of_dominated g hInt hDom hLim

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) {h r : ℝ} {p q a b : ℕ}

/-- The signed active-row limit passes through every fixed unchanged
annular occupation with its unit free phase. -/
theorem movingOrderedWait_collisionAnnularLift_freeLimit
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    (hT : ∀ u, Tendsto (fun t => T (movingOrderedWait_collisionActiveFree (c := c) hV h r p a t u))
      (cocompact ℝ) (𝓝 0)) (s : ℕ) (u : CollisionActiveL2 V h r (s+p) a)
    (uFree : ℝ → CollisionActiveL2 V h r (s+p) a)
    (hFree : ∀ t, ∀ᵐ z ∂collisionAnnularMeasure V s,
      movingOrderedWait_collisionAnnularFubini hV h r s p a (uFree t) z =
        forward c.hbar t (freeTotal c.hbar z.1).1 • movingOrderedWait_collisionActiveFree (c := c) hV h r p a t
          (movingOrderedWait_collisionAnnularFubini hV h r s p a u z)) :
    Tendsto (fun t => movingOrderedWait_collisionAnnularLift hV T s (uFree t)) (cocompact ℝ) (𝓝 0) := by
  let J := movingOrderedWait_collisionAnnularFubini hV h r s p a
  let K := movingOrderedWait_collisionAnnularFubini hV h r s q b
  have ht := collisionFibre_freeLimit T (movingOrderedWait_collisionActiveFree (c := c) hV h r p a)
    (J u) (fun t => J (uFree t)) (fun t z => forward c.hbar t (freeTotal c.hbar z.1).1)
    (fun t z => forwardNorm c.hbar t (freeTotal c.hbar z.1).1) hFree hT
  have hk := (K.symm.continuous.tendsto 0).comp ht
  rw [map_zero] at hk
  exact hk

end QG.Scalar.Fields
