import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! Carry the one-sided square cutoff through both strong limits.
The loss in the threshold is a constant at exponent 17/20. -/

noncomputable section
open Filter Set NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {E : Spectrum H} {U V : Unitary H H}

def SquareMotion (E : Spectrum H) (U : Unitary H H) : Prop :=
  ∀ A ≥ (1 : ℝ), ∃ B ≥ A, ∀ N ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
    ∀ v, E.P (Iic (A*d^(17/20 : ℝ))) v = v →
      ‖E.P (Ioi (B*d^(17/20 : ℝ))) (U v)‖ ≤ d^(-N)*‖v‖

theorem SquareMotion.trans (hu : SquareMotion E U) (hv : SquareMotion E V) :
    SquareMotion E (U.trans V) := by
  intro A hA
  obtain ⟨B,hB,hu⟩ := hu A hA
  obtain ⟨C,hC,hv⟩ := hv B (hA.trans hB)
  refine ⟨C,hB.trans hC,?_⟩
  intro N hN
  filter_upwards [hu (N+1) (by positivity),hv (N+1) (by positivity),
    eventually_ge_atTop (2 : ℝ)] with d hu hv hd v h
  let P := E.P (Iic (B*d^(17/20 : ℝ)))
  let Q := E.P (Ioi (C*d^(17/20 : ℝ)))
  let w := P (U v)
  have hw : P w = w := by
    change (P * P) (U v) = w
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,inter_self]
  have hNw : ‖w‖ ≤ ‖v‖ := ((fromSpectral E).contract measurableSet_Iic (U v)).trans_eq (U.norm_map v)
  have hSplit : w + E.P (Ioi (B*d^(17/20 : ℝ))) (U v) = U v := by
    simpa only [compl_Iic] using outer_projection_compl E
      (measurableSet_Iic (a := B*d^(17/20 : ℝ))) (U v)
  have hError : ‖Q (V (U v)) - Q (V w)‖ ≤ d^(-(N+1))*‖v‖ := by
    rw [← map_sub,← map_sub,sub_eq_of_eq_add' hSplit.symm]
    exact ((fromSpectral E).contract measurableSet_Ioi _).trans
      ((V.norm_map _).trans_le (hu v h))
  have hd₀ : 0 < d := by linarith only [hd]
  refine (norm_le_norm_sub_add _ (Q (V w))).trans ((add_le_add hError
    ((hv w hw).trans (mul_le_mul_of_nonneg_left hNw (by positivity)))).trans ?_)
  rw [← add_mul,← two_mul,neg_add,Real.rpow_add hd₀,Real.rpow_neg_one]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  calc
    _ = (2/d)*d^(-N) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hd₀).mpr hd)

private theorem square_decay {θ a q : ℝ} (hθ : 0 < θ) (hq : 0 < q) :
    ∃ b ≥ a, ∀ N : ℝ, ∀ᶠ d : ℝ in atTop,
      Real.exp (θ*(a*d^(17/20 : ℝ)-q*(b*d^(17/20 : ℝ)))) ≤ d^(-N) := by
  let b := max a ((a+1)/q)
  have hb : a+1 ≤ q*b := by
    rw [mul_comm]
    exact (div_le_iff₀ hq).mp (le_max_right ..)
  refine ⟨b,le_max_left ..,fun N => ?_⟩
  let p := (17/20 : ℝ)
  have hp : 0 < p := by norm_num [p]
  have ht := (tendsto_rpow_atTop hp).eventually
    (isLittleO_exp_neg_mul_rpow_atTop hθ (-N/p)).eventuallyLE
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with d hd hd₀
  have h : ‖Real.exp (-θ*d^p)‖ ≤ ‖(d^p)^(-N/p)‖ := hd
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hd₀.le p) _),
    ← Real.rpow_mul hd₀.le,show p*(-N/p) = -N by field_simp] at h
  refine (Real.exp_le_exp.mpr ?_).trans h
  rw [← mul_assoc q,← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (show a-q*b ≤ -1 by linarith) hθ.le).trans_eq (mul_neg_one _))
      (by positivity)

local instance colourSquareRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- The second limit need only hold at the actual time. -/
theorem square_motion_limit (E : Spectrum H) (hE : E.nonnegative)
    {A : ℕ → ℕ → Op H} (hSelf : ∀ i j, IsSelfAdjoint (A i j))
    {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    {C θ₀ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ₀)
    (hBound : ∀ i j, ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ x y : H.E,
      let G := E.bounded (closingColourExpSymbol (D j) θ)
      let J := E.bounded (closingColourHalfEnergySymbol (D j))
      ‖⟪x, G (A i j y) - A i j (G y)⟫_ℂ‖ ≤ C*θ * (‖J x‖ * ‖J (G y)‖))
    (t : ℝ) (W : ℕ → Unitary H H)
    (hW : ∀ i v, Tendsto (fun j => exp (((t : ℂ)*Complex.I) • A i j) v) atTop (𝓝 (W i v)))
    (hU : ∀ v, Tendsto (fun i => W i v) atTop (𝓝 (U v))) :
    SquareMotion E U := by
  intro a ha
  let q := Real.exp (-(|t| * C))
  obtain ⟨b,hb,decay⟩ := square_decay (a := a) hθ (show 0 < q from Real.exp_pos _)
  refine ⟨b,hb,fun N _ => ?_⟩
  filter_upwards [decay N] with d hDecay v hv
  let top := b*d^(17/20 : ℝ)
  let P := E.P (Ioi top)
  have hProj : Continuous (fun u => ‖P u‖) := P.continuous.norm
  apply le_of_tendsto' ((hProj.tendsto _).comp (hU v))
  intro i
  apply le_of_tendsto ((hProj.tendsto _).comp (hW i v))
  filter_upwards [hD.eventually_ge_atTop 0,hD.eventually_ge_atTop top] with j hj hj'
  have h := rareReturn_closing_colour_exp_window_tail E hE (A i j) (hSelf i j)
    hC hθ.le hj hj' (hBound i j) t v hv
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul, mul_assoc θ₀, ← mul_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right hDecay (norm_nonneg v))

end QG.Scalar.Fields
