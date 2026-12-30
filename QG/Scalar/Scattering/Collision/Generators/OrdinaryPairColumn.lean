import QG.Scalar.Scattering.Collision.Generators.OrdinaryPairTail
import QG.Scalar.Scattering.Collision.Generators.FullCollisionData

/-! Uniform operator-norm occupation tails for the higher ordinary pair column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- On a fixed lab-energy band the ordinary contribution from the incoming
two-particle space to counts exceeding (N) costs only the degree tail. -/
theorem FullCollisionCoreBounds.ordinaryPairColumn_tail_le
    (h : FullCollisionCoreBounds p A) {D : ℝ} (hD : 0 ≤ D) (N : ℕ)
    (hreserve : ∀ M (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
      ‖liftElement p (higherOrdinaryBlock A c (Ioi N)) M u v‖ ≤
        (∑' d, ordinaryDegreeBudget (c.vertex * D) 0 (Ioi N) d) * ‖u‖ * ‖v‖) :
    ‖x.F.number.P (Ioi (N : ℝ)) * h.ordinaryBandOperator D * collisionCompressionCut x D 2‖ ≤
      ∑' d, ordinaryDegreeBudget (c.vertex * D) 0 (Ioi N) d := by
  let Q := x.F.number.P (Ioi (N : ℝ))
  let B := h.ordinaryBandOperator D
  let C := ∑' d, ordinaryDegreeBudget (c.vertex * D) 0 (Ioi N) d
  have hC : 0 ≤ C := tsum_nonneg (ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro a
  let u := compressionInput x D 2 a
  let y := Q (B u)
  change ‖y‖ ≤ C * ‖a‖
  have hu := compressionInput_energy D 2 a
  have hc := compressionInput_count D 2 a
  have hdense :
      ∀ v : collisionCoreSubmodule x, ‖⟪(v : x.H.E), y⟫_ℂ‖ ≤ C * ‖a‖ * ‖v‖ := by
    intro v
    let w : collisionCoreSubmodule x := ⟨Q v, numberCutCore_mem (N : ℝ) v⟩
    let z := energyCutCore D w
    have hz (b : ℕ) (hb : b ≤ N) : x.F.wave b z =ᵐ[volume] 0 := by
      have hb' : ¬ (b : ℝ) ∈ Ioi (N : ℝ) := by simpa only [mem_Ioi, not_lt, Nat.cast_le] using hb
      have hw : x.F.wave b w =ᵐ[volume] 0 := by
        change ∀ᵐ k ∂volume, x.F.wave b (Q v) k = (0 : Spins b → ℂ)
        simpa only [w, Q, hb', ite_false] using x.F.count (Ioi (N : ℝ)) measurableSet_Ioi b v
      change x.F.wave b (x.F.charge.P (Prod.fst ⁻¹' Iic D) w) =ᵐ[volume] 0
      filter_upwards [x.F.particles (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) b w,
        hw] with k hk hzero
      simp only [hk, hzero, Pi.zero_apply, ite_self]
    obtain ⟨K, _, _, hK⟩ := z.property
    let M := max 2 K
    have he : ⟪(v : x.H.E), y⟫_ℂ = liftElement p (higherOrdinaryBlock A c (Ioi N)) M u z := by
      calc
        _ = ⟪(w : x.H.E), B u⟫_ℂ := by
          change ⟪(v : x.H.E), Q (B u)⟫_ℂ = ⟪Q v, B u⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, (x.F.number.symm _ measurableSet_Ioi).adjoint_eq]
        _ = collisionCoreElement p (higherOrdinaryBlock A c univ) (energyCutCore D u) w := by
          change ⟪(w : x.H.E), h.ordinaryBandOperator D u⟫_ℂ = _
          rw [h.ordinaryBandOperator_core]
          exact collisionLiftCoreOperator_inner _ _ _ _ _
        _ = collisionCoreElement p (higherOrdinaryBlock A c univ) u z :=
          collisionCoreElement_energyCut p _ D u w
        _ = liftElement p (higherOrdinaryBlock A c univ) M u z :=
          collisionCoreElement_eq p _ _ _ (finiteCount_mono (le_max_left _ _) hc)
            (finiteCount_mono (le_max_right _ _) hK)
        _ = _ := ordinaryPairTail_liftElement N M hc hz
    have hznorm : ‖z‖ ≤ ‖v‖ := (collisionCoreCut_norm_le D w).trans
      ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Ioi v)
    have hunorm : ‖u‖ ≤ ‖a‖ := collisionCompressionCut_contract D 2 a
    rw [he]
    exact (hreserve M u z hu (energyCutCore_mem D w)).trans (by gcongr <;> assumption)
  have hclosed : IsClosed {v : x.H.E | ‖⟪v, y⟫_ℂ‖ ≤ C * ‖a‖ * ‖v‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)
  have hs : collisionCore x ⊆ {v : x.H.E | ‖⟪v, y⟫_ℂ‖ ≤ C * ‖a‖ * ‖v‖} :=
    fun v hv => hdense ⟨v, hv⟩
  have hy : y ∈ closure (collisionCore x) := by rw [(dense_collisionCore x).closure_eq]; trivial
  have hh := closure_minimal hs hclosed hy
  change ‖⟪y, y⟫_ℂ‖ ≤ C * ‖a‖ * ‖y‖ at hh
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hh
  by_cases hy0 : ‖y‖ = 0
  · simpa only [hy0] using mul_nonneg hC (norm_nonneg a)
  · exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))

/-- The bounded ordinary column out of the pair sector has vanishing
high-count tail in operator norm on each fixed lab-energy band. -/
theorem FullCollisionCoreBounds.ordinaryPairColumn_tail_tendsto
    (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)
    {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun N : ℕ =>
      x.F.number.P (Ioi (N : ℝ)) * h.ordinaryBandOperator D * collisionCompressionCut x D 2)
      atTop (𝓝 0) :=
  squeeze_zero_norm (fun N => h.ordinaryPairColumn_tail_le hD N
    (fun M u v hu hv => hreserve (Ioi N) M D u v hD hu hv))
    (ordinaryDegreeBudget_tail_tendsto (mul_nonneg (vertex_pos c).le hD))

end QG.Scalar.Scattering
