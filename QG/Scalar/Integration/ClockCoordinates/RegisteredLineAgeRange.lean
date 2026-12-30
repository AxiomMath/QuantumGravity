import QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction
import QG.Scalar.Integration.ClockLines.RegisteredLineUnwind
import QG.Oscillator.Dynamics

/-! At every age the two summands fill exactly the allowed spatial
space. Their input phases differ and the two inverse phases must
be applied on their respective summands. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Schedule} {j : ℕ} {C : Spectrum completedHilbert}
    {P A : Op completedHilbert} {R D : completedHilbert.E →L[ℂ] E}

private theorem part_eq (T : completedHilbert.E →L[ℂ] E) (hT : ∀ v, ‖T v‖ = ‖P v‖)
    {v w : completedHilbert.E} (h : P v = P w) : T v = T w := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, hT, map_sub, h, sub_self, norm_zero]

/-- The two original coordinates suffice to compare the whole unwound field. -/
theorem lineUnwind_parts (s : Schedule) (j : ℕ)
    (hR : ∀ v, ‖R v‖ = ‖P v‖) (hD : ∀ v, ‖D v‖ = ‖A v‖)
    (comm : ∀ t : ℝ, Commute (C.bounded (forward 1 (-t))) P)
    {z u v : completedHilbert.E} (ho : P z = P u) (ha : A z = A v) (t : ℝ) :
    lineUnwind s j C R D z t = Real.sqrt (clockSpeed s j) •
      (R (C.bounded (forward 1 (-t)) u) + forward 1 (-t) (r j) • D v) := by
  let U := C.bounded (forward 1 (-t))
  have hc (a : completedHilbert.E) : P (U a) = U (P a) :=
    (DFunLike.congr_fun (comm t).eq a).symm
  have h : R (U z) = R (U u) := part_eq R hR (by rw [hc, hc, ho])
  change Real.sqrt (clockSpeed s j) • (R (U z) + forward 1 (-t) (r j) • D z) = _
  rw [h, part_eq D hD ha]

variable [CompleteSpace E] {W : Submodule ℂ E}

/-- Pointwise surjectivity at the physical speed. The added multiplicity
only has to cover the perpendicular space inside the momentum cut. -/
theorem lineUnwind_range (s : Schedule) (j : ℕ)
    (hP : IsStarProjection P) (hA : IsStarProjection A) (apart : P * A = 0)
    (hR : ∀ v, ‖R v‖ = ‖P v‖) (hRW : R.range ≤ W)
    (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ))
    (comm : ∀ t : ℝ, Commute (C.bounded (forward 1 (-t))) P) (t : ℝ) :
    Set.range (fun u => lineUnwind s j C R (lineAdditional e) u t) = (W : Set E) := by
  let D := lineAdditional e
  let k := forward 1 (-t) (r j)
  let b : ℂ := Real.sqrt (clockSpeed s j)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
    unfold clockSpeed gain r
    positivity)).ne'
  have hk : k ≠ 0 := norm_ne_zero_iff.mp (by rw [forwardNorm]; norm_num)
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    have hd : D u ∈ W ⊓ R.rangeᗮ := (lineAdditional_range e) ▸ ⟨u, rfl⟩
    change lineUnwind s j C R D u t ∈ W
    unfold lineUnwind
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact W.smul_mem b (W.add_mem (hRW ⟨_, rfl⟩) (W.smul_mem k hd.1))
  intro hw
  let y := b⁻¹ • w
  have hy : y ∈ W := W.smul_mem b⁻¹ hw
  have hsum : y = R (R.adjoint y) + D (D.adjoint y) :=
    lineAdditional_onto_sum e hA hRW hP hR hy
  obtain ⟨u, hu⟩ := (QG.Oscillator.waitUnitary 1 C (-t)).surjective (R.adjoint y)
  change C.bounded (forward 1 (-t)) u = R.adjoint y at hu
  let v := k⁻¹ • D.adjoint y
  have hv : k • D v = D (D.adjoint y) := by
    rw [show v = k⁻¹ • D.adjoint y from rfl, map_smul, smul_inv_smul₀ hk]
  have ap : A * P = 0 := by
    simpa only [star_mul, hA.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, star_zero]
      using congrArg star apart
  have ho : P (P u + A v) = P u := by
    rw [map_add, show P (P u) = P u from DFunLike.congr_fun hP.isIdempotentElem.eq u,
      show P (A v) = 0 from DFunLike.congr_fun apart v, add_zero]
  have ha : A (P u + A v) = A v := by
    rw [map_add, show A (A v) = A v from DFunLike.congr_fun hA.isIdempotentElem.eq v,
      show A (P u) = 0 from DFunLike.congr_fun ap u, zero_add]
  refine ⟨P u + A v, ?_⟩
  change lineUnwind s j C R (lineAdditional e) (P u + A v) t = w
  rw [lineUnwind_parts s j hR (lineAdditional_norm e) comm ho ha,
    RCLike.real_smul_eq_coe_smul (K := ℂ), hu]
  change b • (R (R.adjoint y) + k • D v) = w
  rw [hv, ← hsum]
  exact smul_inv_smul₀ hb w

end QG.Scalar.Integration.RegisteredClockBlocks
