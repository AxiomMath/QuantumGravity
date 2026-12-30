import QG.Scalar.Scattering.Collision.Generators.FullTruncatedSmallPower
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Powers

/-! Weighted finite-order expansion of either sign of the full collision group. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

private theorem homogeneous_graph_of_boundedEnergy {c : Constants} {x : Realized c}
    {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) {v : x.H.E} (hv : boundedEnergy x D v) :
    ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v w ∧ ‖w‖ ≤ D^q * ‖v‖ := by
  have hnull : x.F.energy.law v (Iic D)ᶜ = 0 := (lawZero _ measurableSet_Iic.compl v).mpr (by
    rw [x.F.totalEnergy _ measurableSet_Iic.compl]
    apply Boson.wave_eq_zero x.F
    intro n
    filter_upwards [x.F.particles (Prod.fst ⁻¹' (Iic D)ᶜ)
      (measurable_fst measurableSet_Iic.compl) n v, (boundedEnergy_iff D v).mp hv n] with k hk hvk
    rw [hk]
    by_cases he : (freeTotal c.hbar k).1 ∈ Iic D
    · exact ite_eq_right (fun h => h he)
    · have hgt : D < (freeTotal c.hbar k).1 := lt_of_not_ge he
      simp [hvk hgt])
  have hae : ∀ᵐ e ∂x.F.energy.law v, e ∈ Iic D := ae_iff.mpr hnull
  have hc : ∀ᵐ e ∂x.F.energy.law v, ‖radialFockEnergySymbol 0 q e‖ ≤ D^q * ‖(1 : ℂ)‖ := by
    filter_upwards [hae, positiveAE (fockEnergy_nonnegative x.F) v] with e he he₀
    simp only [radialFockEnergySymbol, zero_add, Complex.norm_real, norm_one, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg he₀ q)]
    exact Real.rpow_le_rpow he₀ he hq
  exact QG.Spectral.graphOfDomination (radialFockEnergySymbol_measurable 0 q) measurable_const
    (QG.Spectral.graphOne x.F.energy v) (Real.rpow_nonneg hD q) hc

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- On the bounded-energy, finite-count core the Taylor polynomial is valid for
either sign of the collision time, with the exact time factors in the remainder. -/
theorem fullCollision_signed_truncated_taylor_remainder_le (t : ℝ) (d n : ℕ)
    {D : ℝ} {N : ℕ} (u : collisionCoreSubmodule x) (hD : 0 ≤ D)
    (hU : c.vertex * D ≤ 1) (hu : boundedEnergy x D u) (hn : finiteCount x N u) :
    ‖(show x.H.E from collision h.fullSignedRealization t (u : x.H.E)) -
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
        (Complex.I ^ k • (t^k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E)))‖ ≤
      |t| * (c.vertex * D)^((d : ℝ)+3/4) * (∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j) * ‖u‖ +
        |t|^(n+1) * ‖((h.truncatedCoreStep hreserve d ^ (n+1)) u : x.H.E)‖ / ((n+1).factorial : ℝ) := by
  let F (L : ℕ) := h.fullBandCompression D L
  let T (L : ℕ) := h.truncatedBandCompression hreserve d D L
  let P := ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
    (Complex.I ^ k • (t^k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E)))
  let R := (c.vertex * D)^((d : ℝ)+3/4) * ∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j
  have hc (X : Op x.H) : t • (Complex.I • X) = Complex.I • (t • X) := smul_comm _ _ _
  have ht : Tendsto (fun L => exp (Complex.I • (t • F L)) (u : x.H.E)) atTop
      (𝓝 (collision h.fullSignedRealization t (u : x.H.E))) := by
    simpa only [F, hc] using h.fullBandCompression_exp_tendsto_on_energy t hu
  refine le_of_tendsto ((ht.sub_const P).norm) ?_
  filter_upwards [eventually_ge_atTop (N+(n+1)*(d+2))] with L hL
  have hpow (k : ℕ) (hk : k ≤ n+1) : ((t • T L)^k) (u : x.H.E) =
      t^k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E) := by
    rw [smul_pow, smul_apply]
    rw [h.truncatedBandCompression_pow_eq_core hreserve d D L N u hu hn k
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) N).trans hL)]
  have hP : (∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
      (Complex.I ^ k • (((t • T L)^k) (u : x.H.E)))) = P := by
    exact Finset.sum_congr rfl fun k hk => by rw [hpow k (Finset.mem_range.mp hk).le]
  let B := F L - T L
  have hB : IsSelfAdjoint B :=
    (h.fullBandCompression_selfAdjoint D L).sub (h.truncatedBandCompression_selfAdjoint hreserve d D L)
  have hT : IsSelfAdjoint (t • T L) :=
    (IsSelfAdjoint.all t).smul (h.truncatedBandCompression_selfAdjoint hreserve d D L)
  have hFB : t • T L + t • B = t • F L := by rw [← smul_add]; congr 1; unfold B; abel
  have hpert := boundedCollision_exp_add_sub_le (t • T L) (t • B) hT
    ((IsSelfAdjoint.all t).smul hB) (u : x.H.E)
  rw [hFB, norm_smul, Real.norm_eq_abs] at hpert
  have hTaylor := boundedCollision_taylor_remainder_le (t • T L) hT (u : x.H.E) n
  rw [hP, hpow (n+1) le_rfl, norm_smul, norm_pow, Real.norm_eq_abs] at hTaylor
  have hBbound : ‖B‖ ≤ R := h.truncatedBandCompression_error hreserve d hD hU L
  calc
    _ ≤ ‖exp (Complex.I • (t • F L)) (u : x.H.E) - exp (Complex.I • (t • T L)) (u : x.H.E)‖ +
      ‖exp (Complex.I • (t • T L)) (u : x.H.E) - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (|t| * R) * ‖u‖ + |t|^(n+1) *
        ‖((h.truncatedCoreStep hreserve d ^ (n+1)) u : x.H.E)‖ / ((n+1).factorial : ℝ) :=
      add_le_add (hpert.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBbound (abs_nonneg _)) (norm_nonneg _))) hTaylor
    _ = _ := by unfold R; ring

/-- The signed error is supported on the same physical energy band, and
applying the homogeneous energy graph gives the extra factor D^q. -/
theorem fullCollision_signed_truncated_taylor_homogeneous (t q : ℝ) (hq : 0 ≤ q)
    (d n : ℕ) {D : ℝ} {N : ℕ} (u : collisionCoreSubmodule x) (hD : 0 ≤ D)
    (hU : c.vertex * D ≤ 1) (hu : boundedEnergy x D u) (hn : finiteCount x N u) :
    let R := (show x.H.E from collision h.fullSignedRealization t (u : x.H.E)) -
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
        (Complex.I ^ k • (t^k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E)))
    ∃ w, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) R w ∧
      ‖w‖ ≤ D^q * (|t| * (c.vertex * D)^((d : ℝ)+3/4) *
        (∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j) * ‖u‖ +
        |t|^(n+1) * ‖((h.truncatedCoreStep hreserve d ^ (n+1)) u : x.H.E)‖ / ((n+1).factorial : ℝ)) := by
  intro R
  have hF := collision_energy h.fullSignedRealization_generator t (Iic D) measurableSet_Iic
    (u : x.H.E)
  change (show x.H.E from collision h.fullSignedRealization t (x.F.energy.P (Iic D) u)) =
    x.F.energy.P (Iic D) (show x.H.E from collision h.fullSignedRealization t (u : x.H.E)) at hF
  rw [hu] at hF
  have hR : boundedEnergy x D R := (mem_energyBelow D R).mp (Submodule.sub_mem _
    ((mem_energyBelow D _).mpr hF.symm) (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _
        ((mem_energyBelow D _).mpr (h.truncatedCoreStep_energy hreserve d D u hu k))))))
  obtain ⟨w, hw, hbound⟩ := homogeneous_graph_of_boundedEnergy hD hq hR
  exact ⟨w, hw, hbound.trans (mul_le_mul_of_nonneg_left
    (h.fullCollision_signed_truncated_taylor_remainder_le hreserve t d n u hD hU hu hn)
    (Real.rpow_nonneg hD q))⟩

end FullCollisionCoreBounds
end QG.Scalar.Scattering
