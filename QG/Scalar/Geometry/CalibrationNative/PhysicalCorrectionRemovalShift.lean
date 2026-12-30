import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionUncutRemoval

/-! Number powers and the true adjoint of a removal row with a fixed sector shift. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionRemovalShift
open ScalarModel Boson Boson.Removal Recognition QG.Spectral
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct
open PhysicalCorrectionSpectatorNumber
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert}

def HasShift (S : Sectors H) (d : ℕ) (R : H.E →L[ℂ] RemovalSpace) : Prop :=
  ∀ n (a : ℂ) v u, S.wave (d+n) v =ᵐ[volume] a • S.wave (d+n) u → R v n = a • R u n

private def weight (x : ℝ) : ℝ := 1 + max x 0

private theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  linarith [le_max_right x 0]

private theorem weight_continuous : Continuous weight := by
  unfold weight
  fun_prop

private def ratio (d m : ℕ) (x : ℝ) : ℂ := (((weight (x+d) / weight x)^m : ℝ) : ℂ)

private def reciprocalRatio (d m : ℕ) (x : ℝ) : ℂ := (((weight x / weight (x+d))^m : ℝ) : ℂ)

private theorem ratio_bound (d m : ℕ) (x : ℝ) : ‖ratio d m x‖ ≤ (1+(d : ℝ))^m := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hx : max (x+d) 0 ≤ max x 0 + d := by
    exact max_le (add_le_add_left (le_max_left x 0) _) (by positivity)
  have hWeight : weight (x+d) ≤ (1+(d : ℝ)) * weight x := by
    unfold weight
    nlinarith only [hx, mul_nonneg hd (le_max_right x 0)]
  rw [ratio, Complex.norm_real, Real.norm_of_nonneg (by positivity [weight_pos x, weight_pos (x+d)])]
  exact pow_le_pow_left₀ (div_nonneg (weight_pos _).le (weight_pos _).le)
    ((div_le_iff₀ (weight_pos _)).mpr hWeight) _

private theorem reciprocal_bound (d m : ℕ) (x : ℝ) : ‖reciprocalRatio d m x‖ ≤ 1 := by
  have hw : weight x ≤ weight (x+d) := by
    exact add_le_add_right (max_le_max (le_add_of_nonneg_right (Nat.cast_nonneg d)) le_rfl) _
  rw [reciprocalRatio, Complex.norm_real,
    Real.norm_of_nonneg (by positivity [weight_pos x, weight_pos (x+d)])]
  exact pow_le_one₀ (div_nonneg (weight_pos _).le (weight_pos _).le)
    ((div_le_one (weight_pos _)).mpr hw)

private theorem ratio_bb (d m : ℕ) : IsBoundedBorel (ratio d m) :=
  ⟨(((weight_continuous.comp (continuous_id.add continuous_const)).div
    weight_continuous (fun x => (weight_pos x).ne')).pow m).measurable.complex_ofReal,
    _, ratio_bound d m⟩

private theorem reciprocal_bb (d m : ℕ) : IsBoundedBorel (reciprocalRatio d m) :=
  ⟨((weight_continuous.div (weight_continuous.comp (continuous_id.add continuous_const))
    (fun x => (weight_pos (x+d)).ne')).pow m).measurable.complex_ofReal,
    _, reciprocal_bound d m⟩

private def invAt (m n : ℕ) : ℂ := (((1 + (n : ℝ))^m)⁻¹ : ℝ)

private theorem invAt_spec (m n : ℕ) : invAt m n * powerSymbol m n = 1 := by
  simp only [invAt, powerSymbol, Real.rpow_natCast, ← Complex.ofReal_mul]
  rw [inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

theorem inputInverse_wave (S : Sectors H) (h : ℝ) (m n : ℕ) (v : H.E) :
    S.wave n (graphInverse (S.fock h).number m v) =ᵐ[volume] invAt m n • S.wave n v := by
  have hg := (graphInverse_iff (number_nonnegative (S.fock h)) m _ _).mpr (rfl :
    graphInverse (S.fock h).number m v = graphInverse (S.fock h).number m v)
  filter_upwards [(S.number_graph (powerMeas m) _ _).mp hg n] with k hk
  simp only [Pi.smul_apply] at hk ⊢
  rw [hk, smul_smul, invAt_spec, one_smul]

private theorem outputInverse_apply (m n : ℕ) (v : RemovalSpace) :
    graphInverse number m v n = invAt m n • v n := by
  have hg := (graphInverse_iff PhysicalCorrectionSpectatorNumber.number_nonnegative m _ _).mpr
    (rfl : graphInverse number m v = graphInverse number m v)
  rw [(PhysicalCorrectionSpectatorNumber.number_graph (powerMeas m) _ _).mp hg n,
    smul_smul, invAt_spec, one_smul]

private theorem outputBounded_apply {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : RemovalSpace) (n : ℕ) :
    number.bounded f v n = f n • v n :=
  (PhysicalCorrectionSpectatorNumber.number_graph hf.1 _ _).mp (graphBounded number hf v) n

private theorem reciprocal_inv (d m n : ℕ) :
    invAt m n * reciprocalRatio d m n = invAt m (d+n) := by
  simp only [invAt, reciprocalRatio, weight, Nat.cast_add,
    max_eq_left (Nat.cast_nonneg (α := ℝ) n), ← Complex.ofReal_mul, Complex.ofReal_inj, div_pow, add_comm (n : ℝ) (d : ℝ)]
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ d + n)]
  field_simp

private theorem ratio_inv (d m n : ℕ) :
    ratio d m n * invAt m (d+n) = invAt m n := by
  simp only [invAt, ratio, weight, Nat.cast_add,
    max_eq_left (Nat.cast_nonneg (α := ℝ) n), ← Complex.ofReal_mul, Complex.ofReal_inj, div_pow, add_comm (n : ℝ) (d : ℝ)]
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ d + n)]
  field_simp

private theorem forward_shift (S : Sectors H) (h : ℝ) (d m : ℕ)
    {R : H.E →L[ℂ] RemovalSpace} (hR : HasShift S d R) :
    R.comp (graphInverse (S.fock h).number m) =
      (graphInverse number m).comp ((number.bounded (reciprocalRatio d m)).comp R) := by
  ext v : 1
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply]
  rw [hR n _ _ _ (inputInverse_wave S h m (d+n) v), outputInverse_apply,
    outputBounded_apply (reciprocal_bb d m), smul_smul, reciprocal_inv]

private theorem reverse_shift (S : Sectors H) (h : ℝ) (d m : ℕ)
    {R : H.E →L[ℂ] RemovalSpace} (hR : HasShift S d R) :
    (graphInverse number m).comp R =
      ((number.bounded (ratio d m)).comp R).comp (graphInverse (S.fock h).number m) := by
  ext v : 1
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply]
  rw [outputInverse_apply, outputBounded_apply (ratio_bb d m),
    hR n _ _ _ (inputInverse_wave S h m (d+n) v), smul_smul, ratio_inv]

/-- The unregularized row takes the first input graph coordinate. Its physical
adjoint is the first input number power applied to the bounded adjoint of R.
The two higher graph bounds follow from opposite transfers of the sector shift. -/
theorem shifted_row_paired_graph (S : Sectors H) (h : ℝ) (d m : ℕ)
    {R : H.E →L[ℂ] RemovalSpace} (hR : HasShift S d R) :
    let A := (S.fock h).number
    (∀ u z, Graph (A.power (m+1 : ℕ)) u z →
      number.graphBound m (R (graphInverse A m z)) (‖R‖ * ‖z‖)) ∧
    (∀ x z, Graph (number.power (m+1 : ℕ)) x z →
      ∃ y q, Graph (A.power 1) (R.adjoint x) y ∧ Graph (A.power m) y q ∧
       ‖q‖ ≤ (1+(d : ℝ))^(m+1) * ‖R‖ * ‖z‖) := by
  intro A
  have hA := number_nonnegative (S.fock h)
  have hN := PhysicalCorrectionSpectatorNumber.number_nonnegative
  constructor
  · intro u z _
    let B := (number.bounded (reciprocalRatio d m)).comp R
    refine ⟨B z, (graphInverse_iff hN m _ _).mpr (DFunLike.congr_fun (forward_shift S h d m hR) z), ?_⟩
    calc
      ‖B z‖ ≤ ‖number.bounded (reciprocalRatio d m)‖ * ‖R z‖ := (number.bounded _).le_opNorm _
      _ ≤ ‖R z‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (boundedNorm number (reciprocal_bb d m) zero_le_one (reciprocal_bound d m)) (norm_nonneg (R z))
      _ ≤ _ := R.le_opNorm z
  · intro x z hx
    let B := (number.bounded (ratio d (m+1))).comp R
    let q := B.adjoint z
    let y := graphInverse A m q
    have he := congrArg ContinuousLinearMap.adjoint (reverse_shift S h d (m+1) hR)
    change ((graphInverse number (m+1)).comp R).adjoint =
      (B.comp (graphInverse A (m+1))).adjoint at he
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at he
    have hSelfN : (graphInverse number (m+1)).adjoint = graphInverse number (m+1) :=
      graphInverse_self hN (m+1)
    have hSelfA : (graphInverse A (m+1)).adjoint = graphInverse A (m+1) :=
      graphInverse_self hA (m+1)
    rw [hSelfN, hSelfA] at he
    have hX := (graphInverse_iff hN (m+1) _ _).mp hx
    have hEq : R.adjoint x = graphInverse A (m+1) q := by
      rw [hX]
      exact DFunLike.congr_fun he z
    have hFirst : R.adjoint x = graphInverse A 1 y := by
      rw [hEq, Nat.add_comm m 1, graphInverse_add hA]
    refine ⟨y, q, ?_, (graphInverse_iff hA m _ _).mpr rfl, ?_⟩
    · simpa only [Nat.cast_one] using (graphInverse_iff hA 1 _ _).mpr hFirst
    · calc
        ‖q‖ ≤ ‖B.adjoint‖ * ‖z‖ := B.adjoint.le_opNorm z
        _ = ‖B‖ * ‖z‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (boundedNorm number (ratio_bb d (m+1)) (by positivity) (ratio_bound d (m+1))) (norm_nonneg _)))
          (norm_nonneg _)

end QG.Scalar.Geometry.PhysicalCorrectionRemovalShift
