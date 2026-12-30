import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Recovering the unbounded free frequency from white-space pairings. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

private theorem bounded_even_weight_real {w : Space3 → ℝ}
    (hw : Measurable w) (he : ∀ k, w (-k) = w k) (hb : ∀ k, |w k| ≤ 1)
    (v : realFrameSpace) : RealSection (weightedAmp (frameRep v) w) := by
  refine ⟨weighted_amp_of_bound (frameRep_real v).1 hw zero_le_one hb, ?_⟩
  filter_upwards [(frameRep_real v).2] with k hk
  funext i
  have hi : conj (frameRep v (-k) i) = frameRep v k i := congrFun hk i
  simp only [realMate, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, he, hi]

/-- The weak free-frequency identity determines the multiplier on the physical
Fourier representative. The two bounded weights have a common positive denominator. -/
theorem newton_shear_dual {a b : realFrameSpace}
    (h : ∀ v v' : realFrameSpace,
      frameRep v' =ᵐ[volume] weightedAmp (frameRep v) (fun k => -‖k‖) →
        ⟪a, v'⟫_ℝ = ⟪b, v⟫_ℝ) :
    frameRep b =ᵐ[volume] weightedAmp (frameRep a) (fun k => -‖k‖) := by
  let p (k : Space3) : ℝ := (1 + ‖k‖)⁻¹
  let q (k : Space3) : ℝ := -‖k‖ / (1 + ‖k‖)
  have hDen (k : Space3) : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
  have hDenPos (k : Space3) : 0 < 1 + ‖k‖ := zero_lt_one.trans_le (hDen k)
  have hpPos (k : Space3) : 0 < p k := inv_pos.mpr (hDenPos k)
  have hProduct (k : Space3) : q k = (-‖k‖) * p k := div_eq_mul_inv _ _
  have hp (v : realFrameSpace) : RealSection (weightedAmp (frameRep v) p) := by
    apply bounded_even_weight_real (by fun_prop) (fun k => by simp [p]) _ v
    intro k
    rw [abs_of_pos (hpPos k)]
    exact inv_le_one_of_one_le₀ (hDen k)
  have hq (v : realFrameSpace) : RealSection (weightedAmp (frameRep v) q) := by
    apply bounded_even_weight_real (by fun_prop) (fun k => by simp [q]) _ v
    intro k
    dsimp only [q]
    rw [abs_div, abs_neg, abs_of_nonneg (norm_nonneg k), abs_of_pos (hDenPos k)]
    exact (div_le_one (hDenPos k)).mpr (le_add_of_nonneg_left zero_le_one)
  let P (v : realFrameSpace) := realFrameOfAmp _ (hp v)
  let Q (v : realFrameSpace) := realFrameOfAmp _ (hq v)
  have hP (v : realFrameSpace) : frameRep (P v) =ᵐ[volume] weightedAmp (frameRep v) p :=
    realFrameOfAmp_rep _ (hp v)
  have hQ (v : realFrameSpace) : frameRep (Q v) =ᵐ[volume] weightedAmp (frameRep v) q :=
    realFrameOfAmp_rep _ (hq v)
  have hGraph (v : realFrameSpace) : frameRep (Q v) =ᵐ[volume]
      weightedAmp (frameRep (P v)) (fun k => -‖k‖) := by
    filter_upwards [hP v, hQ v] with k hkP hkQ
    rw [hkQ]
    change q k • frameRep v k = (-‖k‖) • frameRep (P v) k
    rw [hkP, hProduct]
    exact (smul_smul _ _ _).symm
  have hEq : P b = Q a := by
    apply ext_inner_right ℝ
    intro v
    rw [realFrame_inner_rep (P b), realFrame_inner_rep (Q a),
      realFrame_pair_congr (hP b) EventuallyEq.rfl,
      realFrame_pair_congr (hQ a) EventuallyEq.rfl, weighted_amp_pair, weighted_amp_pair,
      ← realFrame_pair_congr EventuallyEq.rfl (hP v),
      ← realFrame_pair_congr EventuallyEq.rfl (hQ v),
      ← realFrame_inner_rep, ← realFrame_inner_rep]
    exact (h (P v) (Q v) (hGraph v)).symm
  have hRep := hP b
  rw [hEq] at hRep
  filter_upwards [hRep.symm.trans (hQ a)] with k hk
  apply smul_right_injective _ (hpPos k).ne'
  change p k • frameRep b k = q k • frameRep a k at hk
  change p k • frameRep b k = p k • ((-‖k‖) • frameRep a k)
  rwa [smul_smul, mul_comm (p k), ← hProduct]

end QG.Scalar.Laboratory
