import QG.Scalar.BlackHoles.Barriers.RadialWaves.ModeCurrent

/-! The mixed radial-time entry of the relative pressure. The trace term and
the full metric variation of the potential cancel from this entry. The
inverse calculation includes the horizon, where the shift equals one. -/

noncomputable section
open QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open QG.Canonical.BH.Late (product baseResponse lowerPotential)
open scoped ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

variable {Y : Plane → ℂ} {p : Plane} {b : ℝ → ℝ} {k : ℝ}

theorem mixed_product (h : DifferentiableAt ℝ Y p) (u v : Idx) :
    mixed (product Y) p u v =
      (fderiv ℝ Y p (planeUnit u) * conj (fderiv ℝ Y p (planeUnit v))).re := by
  have hbar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h.hasFDerivAt
  have h₁ : (fun q => part v (product Y q) p) =
      fun q => (Y q * conj (fderiv ℝ Y p (planeUnit v))).re := by
    funext q
    have hd := Complex.reCLM.hasFDerivAt.comp p (hbar.const_mul (Y q))
    exact DFunLike.congr_fun hd.fderiv (planeUnit v)
  change part u (fun q => part v (product Y q) p) p = _
  rw [h₁, part]
  let m := conj (fderiv ℝ Y p (planeUnit v))
  have hd := Complex.reCLM.hasFDerivAt.comp p (h.hasFDerivAt.mul_const m)
  change fderiv ℝ (Complex.reCLM ∘ (fun q => Y q * m)) p (planeUnit u) = _
  rw [hd.fderiv]
  change (m * fderiv ℝ Y p (planeUnit u)).re = _
  rw [mul_comm]

private theorem part_time_diag (hY : ModeHarmonicAt k Y p) (hr : 0 < p.2) :
    part 0 (fun q => product Y q q / q.2) p = 0 := by
  have h := hY.1.hasFDerivAt
  have hbar := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h
  have hg := Complex.reCLM.hasFDerivAt.comp p (h.mul hbar)
  let G : Radial := fun q => product Y q q
  have h₀ : fderiv ℝ G p (1,0) = 0 := by
    change fderiv ℝ (Complex.reCLM ∘ (Y * (Complex.conjCLE.toContinuousLinearMap ∘ Y))) p (1,0) = 0
    rw [hg.fderiv]
    simp [ContinuousLinearMap.comp_apply, hY.2, Complex.mul_re, Complex.mul_im]
    ring
  have hg' : DifferentiableAt ℝ G p := hg.differentiableAt
  have line : HasDerivAt (fun t => (t,p.2)) ((1,0) : Plane) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hq : DifferentiableAt ℝ (fun q : Plane => G q / q.2) p := by
    simp only [div_eq_mul_inv]
    exact hg'.mul (differentiableAt_snd.inv hr.ne')
  have h₁ := hq.hasFDerivAt.comp_hasDerivAt p.1 line
  have h₂ := (hg'.hasFDerivAt.comp_hasDerivAt p.1 line).div_const p.2
  change fderiv ℝ (fun q => G q / q.2) p (1,0) = 0
  exact (h₁.unique h₂).trans (by rw [h₀, zero_div])

theorem shifted_inverse (hb : step (fun r => (1-b r)/2) 3 5) (p : Plane) :
    (vacMetric 1 b p)⁻¹ =
      !![-((1 - b p.2 ^ 2) / (1 - 2 / p.2)), b p.2; b p.2, 1 - 2 / p.2] := by
  have hq : (1 - b p.2 ^ 2) / (1 - 2 / p.2) * (1 - 2 / p.2) = 1 - b p.2 ^ 2 := by
    by_cases h : 1 - 2 / p.2 = 0
    · have he : p.2 = 2 := by
        by_cases hp : p.2 = 0
        · simp [hp] at h
        · field_simp at h
          linarith
      have h₁ : b p.2 = 1 := by linarith [hb.2.2.2.1 p.2 (by linarith)]
      simp [h₁]
    · exact div_mul_cancel₀ _ h
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vacMetric, baseMetric, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith only [hq]

private theorem lowerPotential_column (i : ModeIndex) (g : Base)
    (hY : ModeHarmonicAt k Y p) (hr : 0 < p.2) :
    ∃ c : ℝ, ∀ u, lowerPotential g i (fun q => product Y q q) p u 0 = c * g p u 0 := by
  have hd : part 0 (fun q => if i.type = .scalar then product Y q q / q.2 else 0) p = 0 := by
    by_cases hs : i.type = .scalar
    · simpa only [hs, ite_true] using part_time_diag hY hr
    · simp [hs, part]
  have h₀ : part 0 Prod.snd p = 0 := by simp [part, planeUnit, fderiv_snd]
  unfold lowerPotential
  dsimp only [Matrix.of_apply]
  simp only [hd, h₀, zero_mul, mul_zero, add_zero, sub_zero]
  generalize (∑ a : Idx, (_ : ℝ)) - _ = c
  exact ⟨c / 2, fun u => by ring⟩

private theorem inverse_flux (hb : step (fun r => (1-b r)/2) 3 5)
    {M : Block2} {c : ℝ} (hc : ∀ u, M u 0 = c * vacMetric 1 b p u 0) :
    ((vacMetric 1 b p)⁻¹ * M) 1 0 = 0 := by
  rw [shifted_inverse hb]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hc, vacMetric, baseMetric]
  ring

private theorem current_algebra (A B : ℂ) (s m : ℝ) :
    s * ((-Complex.I * k * A) * conj (-Complex.I * k * A)).re +
      m * (B * conj (-Complex.I * k * A)).re =
      -k * (conj A * ((s : ℂ) * (-Complex.I * k * A) + (m : ℂ) * B)).im := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Both timelike and null coordinates give the same signed current.
This calculation includes the scalar part of the lowered potential. -/
theorem relative_pressure_flux (i : ModeIndex)
    (hb : step (fun r => (1-b r)/2) 3 5) (hr : 0 < p.2) (hY : ModeHarmonicAt k Y p) :
    4 * Real.pi * p.2 ^ 2 * baseResponse (vacMetric 1 b) i Y p 1 0 =
      -k * modeCurrent b Y p := by
  let g := vacMetric 1 b
  let T := mixed (product Y) p
  let c := contraction (g p)⁻¹ T / 2
  let L := lowerPotential g i (fun q => product Y q q) p
  have ht : ((g p)⁻¹ * (c • g p)) 1 0 = 0 :=
    inverse_flux (c := c) hb (fun _ => rfl)
  obtain ⟨t, h⟩ := lowerPotential_column i g hY hr
  have hl : ((g p)⁻¹ * L) 1 0 = 0 := inverse_flux hb h
  change 4 * Real.pi * p.2 ^ 2 * ((4 * Real.pi * p.2 ^ 2)⁻¹ *
    ((g p)⁻¹ * (T - c • g p + L)) 1 0) = _
  rw [mul_inv_cancel_left₀ (by positivity), Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_apply, Matrix.sub_apply, ht, hl, sub_zero, add_zero]
  unfold T g
  rw [shifted_inverse hb]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mixed_product hY.1, modeCurrent]
  simpa [planeUnit, hY.2] using current_algebra (k := k) (Y p)
    (fderiv ℝ Y p (0,1)) (b p.2) (1 - 2/p.2)

end QG.Scalar.Barriers
