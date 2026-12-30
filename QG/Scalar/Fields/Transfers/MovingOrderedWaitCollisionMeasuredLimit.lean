import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionActiveCompression
import QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

/-! Strong Cartesian row limits through both unchanged physical soft
lists and the complete count sum. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private tendsto_L2_zero_of_dominated from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinLimit

private theorem collisionFibre_tendsto {α X E G : Type*} {L : Filter α} [L.IsCountablyGenerated]
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : α → E →L[ℂ] G)
    {C : ℝ} (hC : ∀ t, ‖T t‖ ≤ C) (hT : ∀ v, Tendsto (fun t => T t v) L (𝓝 0))
    (u : Lp E 2 μ) :
    Tendsto (fun t => (T t).compLp u) L (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  let g (n : ℕ) := (T (t n)).compLp u
  have hCoe (n : ℕ) : ∀ᵐ x ∂μ, g n x = T (t n) (u x) :=
    (T (t n)).coeFn_compLp u
  have hDom (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ C * ‖u x‖ :=
    (hCoe n).mono fun x hx => by rw [hx]; exact (T (t n)).le_of_opNorm_le (hC _) _
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖g n x‖) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hCoe] with x hx
    simp only [hx]
    simpa only [norm_zero, Function.comp_def] using ((hT (u x)).comp ht).norm
  have hInt : Integrable (fun x => (C * ‖u x‖)^2) μ := by
    simpa only [mul_pow] using ((Lp.memLp u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (C^2)
  exact tendsto_L2_zero_of_dominated g hInt hDom hLim

theorem movingOrderedWait_collisionAnnularLift_tendsto {α : Type*} {L : Filter α}
    [L.IsCountablyGenerated] {V : Set Space3} {h r : ℝ} {p q a b : ℕ} (hV : MeasurableSet V)
    (T : α → CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    {C : ℝ} (hC : ∀ t, ‖T t‖ ≤ C) (hT : ∀ v, Tendsto (fun t => T t v) L (𝓝 0))
    (s : ℕ) (u : CollisionActiveL2 V h r (s+p) a) :
    Tendsto (fun t => movingOrderedWait_collisionAnnularLift hV (T t) s u) L (𝓝 0) := by
  let J := movingOrderedWait_collisionAnnularFubini hV h r s p a
  let K := movingOrderedWait_collisionAnnularFubini hV h r s q b
  have ht := collisionFibre_tendsto T hC hT (J u)
  have h₁ := (K.symm.continuous.tendsto 0).comp ht
  change Tendsto (fun t => K.symm ((T t).compLp (J u))) L (𝓝 0)
  rw [map_zero] at h₁
  exact h₁

theorem movingOrderedWait_collisionInactiveLift_tendsto {α : Type*} {L : Filter α}
    [L.IsCountablyGenerated] {V : Set Space3} {h r : ℝ} {p q a b : ℕ}
    (T : α → CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b)
    {C : ℝ} (hC : ∀ t, ‖T t‖ ≤ C) (hT : ∀ v, Tendsto (fun t => T t v) L (𝓝 0))
    (d : ℕ) (u : CollisionCartesianL2 V h r p a d) :
    Tendsto (fun t => movingOrderedWait_collisionInactiveLift (T t) d u) L (𝓝 0) := by
  let J := movingOrderedWait_collisionSpectatorFubini V h r p a d
  let K := movingOrderedWait_collisionSpectatorFubini V h r q b d
  have ht := collisionFibre_tendsto T hC hT (J u)
  have h₁ := (K.symm.continuous.tendsto 0).comp ht
  change Tendsto (fun t => K.symm ((T t).compLp (J u))) L (𝓝 0)
  rw [map_zero] at h₁
  exact h₁

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) {V : Set Space3} (hV : MeasurableSet V)
  {h r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r)

/-- A measured Cartesian coefficient on the ambient modes gives
the bounded two-count collision on the physical Fock space. -/
def movingOrderedWait_collisionOfMeasuredRow (o i b a l : ℕ)
    (T : Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b))))
    (hr : 1 ≤ r) (hB : 0 ≤ B) : Op H :=
  movingOrderedWait_collisionOfActiveRow F hV hSoft o i b a l
    (movingOrderedWait_collisionActiveCompress hV h r T) hr hB

theorem movingOrderedWait_collisionOfMeasuredRow_norm (o i b a l : ℕ)
    (T : Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b))))
    (hr : 1 ≤ r) (hB : 0 ≤ B) :
    ‖movingOrderedWait_collisionOfMeasuredRow F hV hSoft o i b a l T hr hB‖ ≤
      trialAnnularRowPrice B o i ‖T‖ := by
  exact (movingOrderedWait_collisionOfActiveRow_norm F hV hSoft o i b a l _ hr hB).trans
    (mul_le_mul_of_nonneg_left (movingOrderedWait_collisionActiveCompress_norm hV h r T)
      (Real.sqrt_nonneg _))

theorem movingOrderedWait_collisionOfActiveRow_tendsto {α : Type*} {L : Filter α}
    [L.IsCountablyGenerated] (o i b a l : ℕ)
    (T : α → CollisionActiveL2 V h r i (l+a) →L[ℂ] CollisionActiveL2 V h r o (l+b))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ t, ‖T t‖ ≤ C)
    (hT : ∀ v, Tendsto (fun t => T t v) L (𝓝 0))
    (hr : 1 ≤ r) (hB : 0 ≤ B) (v : H.E) :
    Tendsto (fun t => movingOrderedWait_collisionOfActiveRow F hV hSoft o i b a l (T t) hr hB v)
      L (𝓝 0) := by
  let A (t : α) (s : ℕ) := movingOrderedWait_collisionAnnularLift hV (T t) s
  let U (t : α) : CollisionCartesianRows V h r o i b a l :=
    fun s d => movingOrderedWait_collisionInactiveLift (A t s) d
  have hA (t s) : ‖A t s‖ ≤ C := (movingOrderedWait_collisionAnnularLift_norm hV (T t) s).trans (hC t)
  have hU (t s d) : ‖U t s d‖ ≤ C := (movingOrderedWait_collisionInactiveLift_norm (A t s) d).trans (hA t s)
  have hLim (s d u) : Tendsto (fun t => U t s d u) L (𝓝 0) :=
    movingOrderedWait_collisionInactiveLift_tendsto (fun t => A t s) (fun t => hA t s)
      (movingOrderedWait_collisionAnnularLift_tendsto hV T hC hT s) d u
  have h := movingOrderedWait_collisionCartesianSum_tendsto F hV hSoft o i b a l hr hB hC₀ U hU v hLim
  refine h.congr fun t => ?_
  have hU' (s d) : ‖U t s d‖ ≤ ‖T t‖ :=
    (movingOrderedWait_collisionInactiveLift_norm (A t s) d).trans
      (movingOrderedWait_collisionAnnularLift_norm hV (T t) s)
  exact (movingOrderedWait_collisionCartesianSum_hasSum F hV hSoft o i b a l hr hB hC₀ (U t) (hU t) v).unique
    (movingOrderedWait_collisionCartesianSum_hasSum F hV hSoft o i b a l hr hB (norm_nonneg (T t)) (U t) hU' v)

theorem movingOrderedWait_collisionOfMeasuredRow_tendsto {α : Type*} {L : Filter α}
    [L.IsCountablyGenerated] (o i b a l : ℕ)
    (T : α → Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b))))
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ t, ‖T t‖ ≤ C)
    (hT : ∀ v, Tendsto (fun t => T t v) L (𝓝 0))
    (hr : 1 ≤ r) (hB : 0 ≤ B) (v : H.E) :
    Tendsto (fun t => movingOrderedWait_collisionOfMeasuredRow F hV hSoft o i b a l (T t) hr hB v)
      L (𝓝 0) :=
  movingOrderedWait_collisionOfActiveRow_tendsto F hV hSoft o i b a l
    (fun t => movingOrderedWait_collisionActiveCompress hV h r (T t)) hC₀
    (fun t => (movingOrderedWait_collisionActiveCompress_norm hV h r (T t)).trans (hC t))
    (movingOrderedWait_collisionActiveCompress_tendsto hV h r T hT) hr hB v

end QG.Scalar.Fields
