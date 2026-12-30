import QG.Canonical.BlackHoles.ReleasedColumn
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Complete the occupied output on an orthogonal negative hard-energy box. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (Coefficients JointIndex)
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOutput

variable {c : Constants} {x : Realized c}

abbrev joint (μ : Measure Front.Fine) : Measure JointIndex :=
  μ.prod (volume : Measure (ℝ × ℝ × Space3))

/-- The unused vectors occupy negative hard energy, with a bounded interval in
the second frequency and a coordinate cube in momentum. -/
private def box : Set JointIndex :=
  univ ×ˢ (Ioo (-2 : ℝ) (-1) ×ˢ
    (Ioo (0 : ℝ) 1 ×ˢ ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) 1)))

private theorem box_measurable : MeasurableSet box :=
  MeasurableSet.univ.prod (measurableSet_Ioo.prod
    (measurableSet_Ioo.prod
      ((PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_ball)))

private theorem box_volume (μ : Measure Front.Fine) :
    joint μ box = μ univ * (1 * (1 * 8)) := by
  unfold box joint
  rw [Measure.prod_prod]
  change μ univ * ((volume : Measure ℝ).prod (volume : Measure (ℝ × Space3)))
    (Ioo (-2 : ℝ) (-1) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ _)) = _
  rw [Measure.prod_prod]
  change μ univ * (volume (Ioo (-2 : ℝ) (-1)) * ((volume : Measure ℝ).prod
    (volume : Measure Space3)) (Ioo (0 : ℝ) 1 ×ˢ _)) = _
  rw [Measure.prod_prod, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_ball.nullMeasurableSet, Real.volume_Ioo, Real.volume_Ioo,
    Real.volume_pi_ball _ zero_lt_one]
  norm_num

private theorem box_ne_top (μ : Measure Front.Fine) [IsFiniteMeasure μ] :
    joint μ box ≠ ⊤ := by
  rw [box_volume]
  exact ENNReal.mul_ne_top (measure_ne_top μ univ) (by norm_num)

private theorem box_real_pos (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    0 < (joint μ).real box := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, lt_top_iff_ne_top.mpr (box_ne_top μ)⟩
  rw [box_volume]
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero (Measure.measure_univ_ne_zero.mpr hμ) (by norm_num))

private def patch (μ : Measure Front.Fine) (v : x.H.E) : JointIndex → x.H.E :=
  box.indicator (fun _ => (Real.sqrt ((joint μ).real box))⁻¹ • v)

private theorem patch_memLp (μ : Measure Front.Fine) [IsFiniteMeasure μ] (v : x.H.E) :
    MemLp (patch μ v) 2 (joint μ) :=
  memLp_indicator_const _ box_measurable.nullMeasurableSet _ (.inr (box_ne_top μ))

private theorem patch_inner (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (v w : x.H.E) : (∫ p, ⟪patch μ v p, patch μ w p⟫_ℂ ∂joint μ) = ⟪v, w⟫_ℂ := by
  let m := (joint μ).real box
  let a := (Real.sqrt m)⁻¹
  have hm : 0 < m := box_real_pos μ hμ
  have ha : m * (a * a) = 1 := by
    change m * ((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) = 1
    rw [← _root_.sq, inv_pow, Real.sq_sqrt hm.le, mul_inv_cancel₀ hm.ne']
  calc
    _ = ∫ p, box.indicator (fun _ => ⟪a • v, a • w⟫_ℂ) p ∂joint μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ box <;> simp [patch, a, m, hp]
    _ = _ := by
      rw [integral_indicator_const _ box_measurable,
        RCLike.real_smul_eq_coe_smul (K := ℂ) a v, RCLike.real_smul_eq_coe_smul (K := ℂ) a w,
        inner_smul_real_left, inner_smul_real_right,
        smul_smul, smul_smul]
      change (m * a * a) • ⟪v, w⟫_ℂ = _
      rw [mul_assoc]
      rw [ha, one_smul]

private theorem input_split (P : Op x.H) (hP : IsStarProjection P) (v w : x.H.E) :
    ⟪P v, P w⟫_ℂ + ⟪v - P v, w - P w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have hp (z : x.H.E) : P (P z) = P z :=
    DFunLike.congr_fun hP.isIdempotentElem.eq z
  have ho (y z : x.H.E) : ⟪P y, z - P z⟫_ℂ = 0 := by
    rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, map_sub, hp, sub_self,
      inner_zero_right]
  have ho' : ⟪v - P v, P w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ho, map_zero]
  have hs (z : x.H.E) : P z + (z - P z) = z := by abel
  calc
    _ = ⟪P v + (v - P v), P w + (w - P w)⟫_ℂ := by
      rw [inner_add_left, inner_add_right, inner_add_right, ho, ho', add_zero, zero_add]
    _ = _ := by rw [hs, hs]

variable (μ : Measure Front.Fine)

private theorem occupied_inner (P : Op x.H) (A : x.H.E →L[ℂ] Lp x.H.E 2 (joint μ))
    (hA : ∀ v, ‖A v‖ = ‖P v‖) (v w : x.H.E) :
    ⟪A v, A w⟫_ℂ = ⟪P v, P w⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (A v) (A w),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (P v) (P w)]
  simp only [← map_smul, ← map_add, ← map_sub, hA]

variable [IsFiniteMeasure μ]

/-- The occupied analysis and the normalized constant complement form the
full coefficient representation on the common joint measure. -/
def output (hμ : μ ≠ 0) (P : Op x.H) (hP : IsStarProjection P)
    (A : x.H.E →L[ℂ] Lp x.H.E 2 (joint μ)) (hA : ∀ v, ‖A v‖ = ‖P v‖)
    (hSupport : ∀ v, ∀ᵐ p ∂joint μ, A v p ≠ 0 → 0 < p.2.1) :
    Coefficients (x := x) x.H JointIndex (joint μ) where
  read v p := A v p + patch μ (v - P v) p
  square v := MemLp.add (Lp.memLp (A v)) (patch_memLp μ (v - P v))
  inner v w := by
    have hpv := patch_memLp μ (v - P v)
    have hpw := patch_memLp μ (w - P w)
    have hPatch : Integrable (fun p => ⟪patch μ (v - P v) p, patch μ (w - P w) p⟫_ℂ)
        (joint μ) := by
      apply (L2.integrable_inner
        (hpv.toLp (patch μ (v - P v))) (hpw.toLp (patch μ (w - P w)))).congr
      filter_upwards [hpv.coeFn_toLp, hpw.coeFn_toLp] with p hv hw
      rw [hv, hw]
    calc
      _ = ∫ p, (⟪A v p, A w p⟫_ℂ + ⟪patch μ (v - P v) p, patch μ (w - P w) p⟫_ℂ)
          ∂joint μ := by
        apply integral_congr_ae
        filter_upwards [hSupport v, hSupport w] with p hv hw
        by_cases hp : p ∈ box
        · have hd : ¬ 0 < p.2.1 := not_lt_of_ge
            (le_trans (le_of_lt hp.2.1.2) (by norm_num))
          simp only [not_not.mp (mt hv hd), not_not.mp (mt hw hd), zero_add, inner_zero_left]
        · simp [patch, hp]
      _ = ⟪A v, A w⟫_ℂ + ⟪v - P v, w - P w⟫_ℂ := by
        rw [integral_add (L2.integrable_inner (A v) (A w)) hPatch,
          ← L2.inner_def, patch_inner μ hμ]
      _ = _ := by rw [occupied_inner μ P A hA, input_split P hP]

/-- The full witness retains the original occupied analysis on the working projection. -/
theorem output_read_project (hμ : μ ≠ 0) (P : Op x.H) (hP : IsStarProjection P)
    (A : x.H.E →L[ℂ] Lp x.H.E 2 (joint μ)) (hA : ∀ v, ‖A v‖ = ‖P v‖)
    (hSupport : ∀ v, ∀ᵐ p ∂joint μ, A v p ≠ 0 → 0 < p.2.1) (v : x.H.E) :
    (output μ hμ P hP A hA hSupport).read (P v) =ᵐ[joint μ] A v := by
  have hp : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
  have hz : A (P v - v) = 0 := by
    apply norm_eq_zero.mp
    rw [hA, map_sub, hp, sub_self, norm_zero]
  have he : A (P v) = A v := by rw [map_sub, sub_eq_zero] at hz; exact hz
  filter_upwards [] with p
  change A (P v) p + patch μ (P v - P (P v)) p = A v p
  simp [he, hp, patch]

/-- Momentum reversal fixes the fine label and both scalar frequencies. -/
def reverseMomentum : JointIndex ≃ᵐ JointIndex :=
  (MeasurableEquiv.refl Front.Fine).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg Space3)))

theorem reverseMomentum_preserving (μ : Measure Front.Fine) [IsFiniteMeasure μ] :
    MeasurePreserving reverseMomentum (joint μ) (joint μ) :=
  (MeasurePreserving.id μ).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure Space3))))

private abbrev mate (x : Realized c) : x.H.E →SL[starRingEnd ℂ] x.H.E :=
  RowMate.mateOp x.θ.boundary.symmetry

private theorem mate_norm (v : x.H.E) : ‖mate x v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re (x.θ.boundary.symmetry.anti v v)
  simpa only [RowMate.mateOp_apply, Complex.conj_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- Apply the same physical mate at input and output and reverse momentum. -/
def reflected (D : Coefficients (x := x) x.H JointIndex (joint μ)) :
    Coefficients (x := x) x.H JointIndex (joint μ) where
  read v p := mate x (D.read (mate x v) (reverseMomentum p))
  square v := by
    have h := (D.square (mate x v)).comp_measurePreserving (reverseMomentum_preserving μ)
    exact MemLp.of_le h
      ((mate x).continuous.comp_aestronglyMeasurable (MemLp.aestronglyMeasurable h))
      (.of_forall fun p => (mate_norm (D.read (mate x v) (reverseMomentum p))).le)
  inner v w := by
    change (∫ p, ⟪mate x (D.read (mate x v) (reverseMomentum p)),
      mate x (D.read (mate x w) (reverseMomentum p))⟫_ℂ ∂joint μ) = _
    simp_rw [RowMate.mateOp_apply, x.θ.boundary.symmetry.anti]
    rw [(reverseMomentum_preserving μ).integral_comp' (fun p =>
      conj ⟪D.read (x.θ.boundary.symmetry.mate v) p,
        D.read (x.θ.boundary.symmetry.mate w) p⟫_ℂ), integral_conj,
      D.inner, x.θ.boundary.symmetry.anti, Complex.conj_conj]

/-- The reversal formula holds pointwise, so it gives the a.e. Placement field. -/
theorem reflected_read_mate (D : Coefficients (x := x) x.H JointIndex (joint μ))
    (v : x.H.E) (p : JointIndex) :
    (reflected μ D).read (x.θ.boundary.symmetry.mate v) p =
      x.θ.boundary.symmetry.mate (D.read v (p.1, p.2.1, p.2.2.1, -p.2.2.2)) := by
  change x.θ.boundary.symmetry.mate
    (D.read (x.θ.boundary.symmetry.mate (x.θ.boundary.symmetry.mate v))
      (p.1, p.2.1, p.2.2.1, -p.2.2.2)) = _
  rw [x.θ.boundary.symmetry.involutive]

theorem reversal (D : Coefficients (x := x) x.H JointIndex (joint μ)) (P : Op x.H) (v : x.H.E) :
    (reflected μ D).read (x.θ.boundary.symmetry.mate (P v)) =ᵐ[joint μ]
      fun p => x.θ.boundary.symmetry.mate (D.read (P v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)) :=
  .of_forall (reflected_read_mate μ D (P v))

end QG.Scalar.Binding.OccupiedOutput
