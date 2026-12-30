import QG.Scalar.Laboratory.Communication.Apertures.CoherentIsometry

/-! The radius tail of an arbitrary coherent readout, in terms of the
actual physical occupation components of the input. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory.CoherentRadius

open ScalarModel ScalarModel.Lab CoherentIntegrals CoherentIsometry
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

theorem measurableSet_radiusTail {d : ℕ} (R : ℝ) :
    MeasurableSet {z : Readings d | R ^ 2 < radiusSq z} := by
  have h : Continuous (radiusSq (d := d)) := by unfold radiusSq; fun_prop
  exact measurableSet_lt measurable_const h.measurable

variable {c : Constants} {x : Realized c} {w : Field x} {d : ℕ}

private theorem occupation_hasSum (A : OscFrame w (Fin d)) (v : x.H.E) :
    HasSum (fun a => A.V a ((A.V a).toContinuousLinearMap.adjoint v)) v := by
  let T := columnsHilbertSum A.toColumns
  let U := T.linearIsometryEquiv
  have hCoord (a : Fin d → ℕ) : (A.V a).toContinuousLinearMap.adjoint v = U v a := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hu : U.symm (lp.single 2 a u) = A.V a u :=
      T.linearIsometryEquiv_symm_apply_single u
    change ⟪A.V a u, v⟫_ℂ = ⟪u, U v a⟫_ℂ
    rw [← hu, ← U.inner_map_map (U.symm (lp.single 2 a u)) v,
      U.apply_symm_apply, lp.inner_single_left]
  have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (U v)).map
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm.continuous
  change HasSum (fun a => U.symm (lp.single 2 a (U v a))) (U.symm (U v)) at h
  rw [U.symm_apply_apply] at h
  convert h using 1
  funext a
  rw [hCoord]
  exact (T.linearIsometryEquiv_symm_apply_single (U v a)).symm

private theorem finite_reading_integral {H : Hilbert}
    (s : Finset (Fin d → ℕ)) (u : (Fin d → ℕ) → H.E)
    (g : Readings d → ℝ) (ν : Measure (Readings d))
    (hg : ∀ a b, Integrable (fun z => (g z : ℂ) *
      (coefficient a z * conj (coefficient b z))) ν) :
    Integrable (fun z => g z * ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2) ν ∧
      (∫ z, g z * ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2 ∂ν) =
        (∑ a ∈ s, ∑ b ∈ s, ⟪u a, u b⟫_ℂ *
          (∫ z, (g z : ℂ) * (coefficient a z * conj (coefficient b z)) ∂ν) /
            (Real.pi : ℂ) ^ d).re := by
  let f (a b : Fin d → ℕ) (z : Readings d) :=
    ⟪u a, u b⟫_ℂ * ((g z : ℂ) * (coefficient a z * conj (coefficient b z))) /
      (Real.pi : ℂ) ^ d
  have hEntry (a b : Fin d → ℕ) : Integrable (f a b) ν :=
    ((hg a b).const_mul _).div_const _
  have hSum : Integrable (fun z => ∑ a ∈ s, ∑ b ∈ s, f a b z) ν :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hEntry a b
  have hEq (z : Readings d) :
      g z * ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2 =
        (∑ a ∈ s, ∑ b ∈ s, f a b z).re := by
    let v := ∑ a ∈ s, columnValue a (u a) z
    have hv : (g z : ℂ) * ⟪v, v⟫_ℂ = ∑ a ∈ s, ∑ b ∈ s, f a b z := by
      simp only [v, sum_inner]
      simp only [inner_sum, columnValue_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [f, mul_div_assoc, mul_left_comm (g z : ℂ)]
    rw [← hv, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hEq]
  refine ⟨hSum.re, ?_⟩
  change (∫ z, RCLike.re (∑ a ∈ s, ∑ b ∈ s, f a b z) ∂ν) = _
  rw [integral_re hSum, integral_finsetSum s (fun a _ =>
    integrable_finsetSum s fun b _ => hEntry a b)]
  simp_rw [integral_finsetSum s (fun b _ => hEntry _ b), f, integral_div, integral_const_mul]
  rfl

private theorem finite_event (A : OscFrame w (Fin d))
    {M : Instrument x.H x.H Unit (Readings d)} (hM : coherentMeter A M)
    (D : Set (Readings d)) (hD : MeasurableSet D) (s : Finset (Fin d → ℕ))
    (u : (Fin d → ℕ) → A.rem.E) :
    (⟪∑ a ∈ s, A.V a (u a), (M.event () D).pull 1 (∑ a ∈ s, A.V a (u a))⟫_ℂ).re =
      ∫ z in D, ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2 := by
  have h := (finite_reading_integral s u (fun _ => 1) (volume.restrict D)
    (fun a b => by simpa using (coefficient_inner_integrable a b).restrict (s := D))).2
  simp only [map_sum, sum_inner]
  simp only [inner_sum, hM D hD]
  simpa only [one_mul, Complex.ofReal_one] using h.symm

private theorem finite_radius_moment {H : Hilbert}
    (s : Finset (Fin d → ℕ)) (u : (Fin d → ℕ) → H.E) :
    (∫ z, radiusSq z * ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2) =
      ∑ a ∈ s, ((d : ℝ) + ∑ i, (a i : ℝ)) * ‖u a‖ ^ 2 := by
  rw [(finite_reading_integral s u radiusSq volume coefficient_radius_integrable).2]
  have hRow (a : Fin d → ℕ) (ha : a ∈ s) :
      (∑ b ∈ s, ⟪u a, u b⟫_ℂ *
        (if a = b then (Real.pi : ℂ) ^ d * (d + ∑ i, (a i : ℂ)) else 0) /
          (Real.pi : ℂ) ^ d) =
        ↑(((d : ℝ) + ∑ i, (a i : ℝ)) * ‖u a‖ ^ 2) := by
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [ite_eq_left rfl, ← mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    · intro b _ hba
      simp [Ne.symm hba]
  simp_rw [coefficient_radius_gram]
  rw [Finset.sum_congr rfl hRow, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem finite_radius_tail (A : OscFrame w (Fin d))
    {M : Instrument x.H x.H Unit (Readings d)} (hM : coherentMeter A M)
    {R : ℝ} (hR : 0 < R) (s : Finset (Fin d → ℕ)) (u : (Fin d → ℕ) → A.rem.E) :
    (⟪∑ a ∈ s, A.V a (u a), (M.event () {z | R ^ 2 < radiusSq z}).pull 1
      (∑ a ∈ s, A.V a (u a))⟫_ℂ).re ≤
      ∑ a ∈ s, ((d : ℝ) + ∑ i, (a i : ℝ)) * ‖u a‖ ^ 2 / R ^ 2 := by
  let D : Set (Readings d) := {z | R ^ 2 < radiusSq z}
  let f (z : Readings d) := ‖∑ a ∈ s, columnValue a (u a) z‖ ^ 2
  have hD : MeasurableSet D := measurableSet_radiusTail R
  have hf : Integrable f := by
    simpa only [one_mul] using (finite_reading_integral s u (fun _ => 1) volume
      (fun a b => by simpa using coefficient_inner_integrable a b)).1
  have hg : Integrable (fun z => radiusSq z * f z) :=
    (finite_reading_integral s u radiusSq volume coefficient_radius_integrable).1
  rw [finite_event A hM D hD, ← Finset.sum_div]
  change (∫ z in D, f z) ≤ _
  have h : R ^ 2 * (∫ z in D, f z) ≤ ∫ z, radiusSq z * f z := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hf.const_mul _).integrableOn hg.integrableOn hD
      (fun z hz => mul_le_mul_of_nonneg_right (le_of_lt hz) (sq_nonneg _))).trans ?_
    simpa only [setIntegral_univ] using setIntegral_mono_set (s := D) hg.integrableOn
      (Eventually.of_forall fun z => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)) (Eventually.of_forall fun _ _ => Set.mem_univ _)
  have hm : (∫ z, radiusSq z * f z) =
      ∑ a ∈ s, ((d : ℝ) + ∑ i, (a i : ℝ)) * ‖u a‖ ^ 2 := finite_radius_moment s u
  rw [← hm]
  exact (le_div_iff₀ (sq_pos_of_pos hR)).2 (by simpa only [mul_comm] using h)

/-- The radius tail for the specified coherent instrument, including
vectors with infinite occupation moment. -/
theorem coherent_radius_tail (A : OscFrame w (Fin d))
    {M : Instrument x.H x.H Unit (Readings d)} (hM : coherentMeter A M)
    (v : x.H.E) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((⟪v, (M.event () {z | R ^ 2 < radiusSq z}).pull 1 v⟫_ℂ).re) ≤
      ∑' a : Fin d → ℕ, ENNReal.ofReal (((d : ℝ) + ∑ i, (a i : ℝ)) *
        ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2 / R ^ 2) := by
  let E := (M.event () {z | R ^ 2 < radiusSq z}).pull 1
  let u (a : Fin d → ℕ) := (A.V a).toContinuousLinearMap.adjoint v
  have hCont : Continuous (fun y : x.H.E => ENNReal.ofReal ((⟪y, E y⟫_ℂ).re)) :=
    ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_id.inner (𝕜 := ℂ) E.continuous))
  apply le_of_tendsto (hCont.continuousAt.tendsto.comp (occupation_hasSum A v))
  refine Eventually.of_forall fun s => (ENNReal.ofReal_le_ofReal
    (finite_radius_tail A hM hR s u)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact ENNReal.sum_le_tsum s

end QG.Scalar.Measurements.Laboratory.CoherentRadius
