import QG.Scalar.Integration.Calibration.SelectedReceiverRows

/-! Cubic insertion errors after restoring the physical dyadic row weights. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Recognition QG.Scalar.Fields
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- The bounded narrow and wide insertions on the same entered columns
carry the exact opposite signs and reciprocal row weights. The normalized
wide insertion has the original correction divided by the squared radius. -/
theorem correctedReceiverRow_eq_normalized (h : Windows b) (y : x.H.E) (j : ℕ) :
    let u := freeWindow x (s.χ j) y
    let v := freeWindow x (fun t => h.ξ (t / r j)) y
    let N := ev u ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))
    let W := ev v (((((r j)⁻¹ : ℝ) : ℂ)^2) • h.correction j)
    corrected h j y = r j * (N.re - W.re) := by
  intro u v N W
  have hr : 0 < r j := by unfold r; positivity
  have hW : W.re = (r j)⁻¹ ^ 2 * (ev v (h.correction j)).re := by
    simp only [W, ev, smul_apply, inner_smul_right, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hW]
  unfold corrected
  change r j * N.re - (ev v (h.correction j)).re / r j = _
  field_simp [hr.ne']

/-- Restore the physical weights to two arbitrary uniform insertion errors
on the same finite aperture. -/
theorem correctedReceiverAperture_remainder {ι : Type}
    (h : Windows b) (I : Finset ℕ) (y : ι → x.H.E)
    {L K e g : ℝ} (hL : 0 < L) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hRadius : ∀ j ∈ I, r j ≤ K * L) (narrow wide : ℕ → ℝ)
    (hN : ∀ j ∈ I, let u i := freeWindow x (s.χ j) (y i)
      let N i := (ev (u i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
      Summable N ∧ |(∑' i, N i) - narrow j| ≤ e)
    (hW : ∀ j ∈ I, let v i := freeWindow x (fun t => h.ξ (t / r j)) (y i)
      let W i := (ev (v i) (((((r j)⁻¹ : ℝ) : ℂ)^2) • h.correction j)).re
      Summable W ∧ |(∑' i, W i) - wide j| ≤ g) :
    |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (y i)) - r j * (narrow j - wide j))| ≤
      (I.card : ℝ) * (c.mass * K * (e + g)) * L ^ 2 := by
  have hRow j (hj : j ∈ I) :
      |(∑' i, corrected h j (y i)) - r j * (narrow j - wide j)| ≤
        r j * ((e + g)) := by
    let u i := freeWindow x (s.χ j) (y i)
    let N i := (ev (u i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
    let v i := freeWindow x (fun t => h.ξ (t / r j)) (y i)
    let W i := (ev (v i) (((((r j)⁻¹ : ℝ) : ℂ)^2) • h.correction j)).re
    obtain ⟨hNs, hNe⟩ := hN j hj
    obtain ⟨hWs, hWe⟩ := hW j hj
    change Summable N at hNs
    change Summable W at hWs
    have hEq (i : ι) : corrected h j (y i) = r j * (N i - W i) :=
      correctedReceiverRow_eq_normalized h (y i) j
    simp_rw [hEq]
    rw [tsum_mul_left, hNs.tsum_sub hWs,
      show r j * ((∑' i, N i) - ∑' i, W i) - r j * (narrow j - wide j) =
        r j * (((∑' i, N i) - narrow j) - ((∑' i, W i) - wide j)) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r j by unfold r; positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hNe hWe))
      (by unfold r; positivity)
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_nonneg (mul_nonneg hL.le hm)]
  calc
    _ ≤ (L * c.mass) * ∑ j ∈ I, |(∑' i, corrected h j (y i)) - r j * (narrow j - wide j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mul_nonneg hL.le hm)
    _ ≤ (L * c.mass) * ∑ _j ∈ I, K * L * ((e + g)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le hm)
      exact Finset.sum_le_sum fun j hj => (hRow j hj).trans
        (mul_le_mul_of_nonneg_right (hRadius j hj) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring


/-- If the two normalized insertion errors are cubic in inverse scale,
the whole signed aperture trace has an inverse-scale bound in physical
units. The radius cap and cardinal bound refer to the same row set. -/
theorem correctedReceiverAperture_ordered_remainder
    (h : Windows b) (I : Finset ℕ) (y : ℕ → x.H.E)
    {L K e g : ℝ} (hL : 0 < L) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hRadius : ∀ j ∈ I, r j ≤ K * L) (narrow wide : ℕ → ℝ)
    (hN : ∀ j ∈ I, let u i := freeWindow x (s.χ j) (y i)
      let N i := (ev (u i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
      Summable N ∧ |(∑' i, N i) - narrow j| ≤ e / L ^ 3)
    (hW : ∀ j ∈ I, let v i := freeWindow x (fun t => h.ξ (t / r j)) (y i)
      let W i := (ev (v i) (((((r j)⁻¹ : ℝ) : ℂ)^2) • h.correction j)).re
      Summable W ∧ |(∑' i, W i) - wide j| ≤ g / L ^ 3) :
    |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (y i)) - r j * (narrow j - wide j))| ≤
      (I.card : ℝ) * (c.mass * K * (e + g)) / L := by
  have h := correctedReceiverAperture_remainder h I y hL (by positivity) (by positivity)
    hRadius narrow wide hN hW
  refine h.trans_eq ?_
  field_simp

end QG.Scalar.Integration
