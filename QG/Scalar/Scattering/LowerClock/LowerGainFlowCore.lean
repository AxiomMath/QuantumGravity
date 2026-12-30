import QG.Scalar.Scattering.LowerClock.LowerGainSummation
import QG.Scalar.Scattering.LowerClock.LowerAngularClip
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialClosedWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing

/-! An error that decays at every input number on the collision core
extends boundedly after any clipped number power, uniformly in the clip. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Fields
open private rareReturn_countSlice rareReturn_countSlice_core rareReturn_countSlice_finite_sum
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private propSlice_idem propSlice_contract from QG.Scalar.Scattering.Clustering.ClusterPropagation
open private lowerClip_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerAngularClip

variable {c : Constants} {x : Realized c}

/-- A bounded output multiplier preserves decay in the input number. -/
theorem LowerCountDecay.left {Z : Op x.H} (h : LowerCountDecay x Z) (W : Op x.H) :
    LowerCountDecay x (W * Z) := by
  intro r
  obtain ⟨C, hC, hZ⟩ := h r
  refine ⟨‖W‖ * C, by positivity, fun n u hu => ?_⟩
  exact ((W.le_opNorm (Z u)).trans (mul_le_mul_of_nonneg_left (hZ n hu)
    (norm_nonneg _))).trans_eq (by rw [← mul_assoc, ← mul_div_assoc])

private theorem lowerGain_core_slices
    (Z : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (hZ : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u → ‖Z u‖ ≤ C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖)
    (r : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (u : collisionCoreSubmodule x) (a : ℝ), 0 ≤ a →
      (∀ n : ℕ, ‖x.F.number.P {(n : ℝ)} u‖ ≤ ((n : ℝ)+1)^r * a) →
        ‖Z u‖ ≤ K * a := by
  obtain ⟨C, hC, hbound⟩ := hZ (r+2)
  let w (n : ℕ) := 1 / ((n : ℝ)+1)^2
  have hw (n) : 0 ≤ w n := by dsimp [w]; positivity
  have hs : Summable w := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [w, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine ⟨C * ∑' n, w n, mul_nonneg hC (tsum_nonneg hw), ?_⟩
  intro u a ha hu
  obtain ⟨N, _, _, hN⟩ := u.property
  let v (n : ℕ) : collisionCoreSubmodule x :=
    ⟨rareReturn_countSlice n (u : x.H.E), (rareReturn_countSlice_core n u).1⟩
  have hv : ∑ n ∈ Finset.range (N+1), v n = u := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using rareReturn_countSlice_finite_sum (u : x.H.E) hN
  have hp (n : ℕ) : ‖Z (v n)‖ ≤ C * w n * a := by
    have h := hbound n (v n) (propSlice_idem n (u : x.H.E))
    refine (h.trans (mul_le_mul_of_nonneg_left (hu n) (by positivity))).trans_eq ?_
    dsimp only [w]
    rw [pow_add]
    field_simp
  rw [← hv, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hp n)).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun n _ => hw n)) hC) ha

private theorem lowerGain_core_extension
    (Z : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (hZ : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u → ‖Z u‖ ≤ C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖) :
    ∃ D : Op x.H, (∀ u : collisionCoreSubmodule x, D u = Z u) ∧
      ∀ r, ∃ C ≥ (0 : ℝ), ∀ L, ‖D.comp (radialClip (radialNumber x) 0 L r)‖ ≤ C := by
  obtain ⟨K, hK, hbound⟩ := lowerGain_core_slices Z hZ 0
  obtain ⟨D, _, hD⟩ := rareReturn_relative_factor (1 : Op x.H) Z hK
    (fun u => hbound u ‖(u : x.H.E)‖ (norm_nonneg _) (fun n => by
      rw [pow_zero, one_mul]
      exact propSlice_contract n _))
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨C, hC, hbound'⟩ := lowerGain_core_slices Z hZ r
  refine ⟨C, hC, fun L => ?_⟩
  let W := radialClip (radialNumber x) 0 L r
  refine (D.comp W).opNorm_le_bound hC (fun v => ?_)
  have hc : IsClosed {u : x.H.E | ‖D (W u)‖ ≤ C * ‖u‖} :=
    isClosed_le (D.continuous.comp W.continuous).norm (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hc (dense_collisionCore x v)
  intro u hu
  obtain ⟨N, b, he, hn⟩ := hu
  let z : collisionCoreSubmodule x := ⟨W u, N, b,
    lowerClip_boundedEnergy L r he, lowerClip_finiteCount L r hn⟩
  have hDz : D (W u) = Z z := hD z
  change ‖D (W u)‖ ≤ C * ‖u‖
  rw [hDz]
  apply hbound' z _ (norm_nonneg _)
  intro n
  have hs := radialClip_singleton (radialNumber x) 0 L r n u
  rw [show W ((radialNumber x).P {n} u) = (radialNumber x).P {n} (W u)
        from DFunLike.congr_fun (radialClip_commute_event (radialNumber x) 0 L r {n}).eq u,
      radialNumber_singleton] at hs
  change ‖x.F.number.P {(n : ℝ)} (W u)‖ ≤ _
  rw [hs, norm_smul, radialClipSymbol_norm, zero_max, Nat.cast_add, Nat.cast_one, add_comm]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ r) (propSlice_contract n u)
    (norm_nonneg _) (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr (min_le_right L n)) _

end QG.Scalar.Scattering
