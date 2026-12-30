import QG.ScalarModel.FitLaw

/-! The full Schrödinger Weyl action on the Lebesgue oscillator space of the exposition. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Oscillator

open ScalarModel

private theorem integrable_test_mul (u v : Test) :
    Integrable (fun x => u x * v x) volume :=
  (u.memLp 2 volume).integrable_mul (v.memLp 2 volume)

private theorem integrable_flat (u v : Slice) :
    Integrable (fun x => u.2 x * v.2 x +
      ∑ i, ∑ j, u.1.val i j x * v.1.val i j x) volume :=
  (integrable_test_mul _ _).add <|
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_test_mul _ _

theorem flat_add_right (u v w : Slice) : flat u (v + w) = flat u v + flat u w := by
  unfold flat
  rw [← integral_add (integrable_flat u v) (integrable_flat u w)]
  congr 1
  funext x
  simp only [Prod.snd_add, Prod.fst_add, Submodule.coe_add, Pi.add_apply,
    add_apply, mul_add, Finset.sum_add_distrib]
  abel

theorem flat_smul_right (u v : Slice) (r : ℝ) : flat u (r • v) = r • flat u v := by
  unfold flat
  rw [← integral_smul]
  congr 1
  funext x
  simp [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, Finset.mul_sum, mul_add]

variable {g s : ℕ}

@[simp] theorem project_add (B : Resolution g s) (u v : Slice) :
    B.project (u + v) = B.project u + B.project v := by
  simp only [Resolution.project, flat_add_right, ← WithLp.toLp_add]
  rfl

@[simp] theorem project_smul (B : Resolution g s) (r : ℝ) (u : Slice) :
    B.project (r • u) = r • B.project u := by
  simp only [Resolution.project, flat_smul_right, ← WithLp.toLp_smul]
  rfl

@[simp] theorem project_zero (B : Resolution g s) : B.project 0 = 0 := by
  simpa only [zero_smul] using project_smul B 0 (0 : Slice)

@[simp] theorem project_neg (B : Resolution g s) (u : Slice) :
    B.project (-u) = -B.project u := by
  rw [← neg_one_smul ℝ u, project_smul, neg_one_smul]

variable {n : ℕ}

private def translationIsometry (q : Coord n) : Osc n →ₗᵢ[ℂ] Osc n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - q) (measurePreserving_sub_right volume q)

private theorem translationIsometry_apply (q : Coord n) (f : Osc n) :
    ∀ᵐ x ∂volume, translationIsometry q f x = f (x - q) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume q)

/-- The unitary that translates a wave by a vector in the finite coordinate space. -/
def translation (q : Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.ofSurjective (translationIsometry q) fun f => by
    refine ⟨translationIsometry (-q) f, Lp.ext ?_⟩
    have shifted : ∀ᵐ x ∂volume, translationIsometry (-q) f (x - q) = f (x - q - -q) :=
      Filter.EventuallyEq.comp_tendsto (translationIsometry_apply (-q) f)
        (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
    filter_upwards [translationIsometry_apply q (translationIsometry (-q) f), shifted]
      with x h₁ h₂
    rw [h₁, h₂]
    simp

theorem translation_apply (q : Coord n) (f : Osc n) :
    ∀ᵐ x ∂volume, translation q f x = f (x - q) :=
  translationIsometry_apply q f

private theorem modulationMemLp (θ : Coord n → ℝ) (hθ : Measurable θ) (f : Osc n) :
    MemLp (fun x => Complex.exp (Complex.I * (θ x : ℂ)) * f x) 2 volume := by
  have hexp : Measurable (fun x => Complex.exp (Complex.I * (θ x : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp hθ))
  refine (Lp.memLp f).of_le (hexp.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
  simp [Complex.norm_exp_I_mul_ofReal]

private def modulationIsometry (θ : Coord n → ℝ) (hθ : Measurable θ) :
    Osc n →ₗᵢ[ℂ] Osc n where
  toFun f := (modulationMemLp θ hθ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(modulationMemLp θ hθ (f + g)).coeFn_toLp,
      (modulationMemLp θ hθ f).coeFn_toLp, (modulationMemLp θ hθ g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((modulationMemLp θ hθ f).toLp _) ((modulationMemLp θ hθ g).toLp _)]
      with x hfg hf hg h₁ h₂
    rw [hfg, h₂, h₁]
    simp only [Pi.add_apply, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(modulationMemLp θ hθ (c • f)).coeFn_toLp,
      (modulationMemLp θ hθ f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((modulationMemLp θ hθ f).toLp _)]
      with x hcf hf h₁ h₂
    simp only [RingHom.id_apply, hcf, h₁, h₂, hf, Pi.smul_apply, smul_eq_mul]
    ring
  norm_map' f := by
    change ‖(modulationMemLp θ hθ f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (modulationMemLp θ hθ f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
    exact .of_forall fun x => by simp [Complex.norm_exp_I_mul_ofReal]

private theorem modulationIsometry_apply (θ : Coord n → ℝ) (hθ : Measurable θ) (f : Osc n) :
    ∀ᵐ x ∂volume, modulationIsometry θ hθ f x = Complex.exp (Complex.I * (θ x : ℂ)) * f x :=
  (modulationMemLp θ hθ f).coeFn_toLp

/-- Multiplication by the unit-modulus exponential of a real measurable phase. -/
def modulation (θ : Coord n → ℝ) (hθ : Measurable θ) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.ofSurjective (modulationIsometry θ hθ) fun f => by
    refine ⟨modulationIsometry (-θ) hθ.neg f, Lp.ext ?_⟩
    filter_upwards [modulationIsometry_apply θ hθ (modulationIsometry (-θ) hθ.neg f),
      modulationIsometry_apply (-θ) hθ.neg f] with x h₁ h₂
    rw [h₁, h₂, ← mul_assoc, ← Complex.exp_add]
    simp [mul_neg]

theorem modulation_apply (θ : Coord n → ℝ) (hθ : Measurable θ) (f : Osc n) :
    ∀ᵐ x ∂volume, modulation θ hθ f x = Complex.exp (Complex.I * (θ x : ℂ)) * f x :=
  modulationIsometry_apply θ hθ f

/-- The Weyl displacement in coordinates, with the half-translation in its phase. -/
def weylCoord (hbar : ℝ) (q p : Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  (translation q).trans (modulation (fun x => ⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar)
    (by fun_prop))

theorem weylCoord_apply (hbar : ℝ) (q p : Coord n) (f : Osc n) :
    ∀ᵐ x ∂volume,
      weylCoord hbar q p f x =
        Complex.exp (Complex.I * (⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar : ℝ)) * f (x - q) := by
  rw [weylCoord, LinearIsometryEquiv.trans_apply]
  filter_upwards [modulation_apply _ _ (translation q f), translation_apply q f] with x hm ht
  rw [hm, ht]

theorem weylCoord_zero (hbar : ℝ) (f : Osc n) : weylCoord hbar 0 0 f = f := by
  apply Lp.ext
  filter_upwards [weylCoord_apply hbar 0 0 f] with x hx
  simpa using hx

private theorem weylCoord_phase {hbar : ℝ} (hh : 0 < hbar) (q p q' p' x : Coord n) :
    Complex.exp (Complex.I * (⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / hbar : ℝ)) *
      Complex.exp (Complex.I * (⟪p', x - q - (2 : ℝ)⁻¹ • q'⟫_ℝ / hbar : ℝ)) =
      phase hbar (⟪q, p'⟫_ℝ - ⟪p, q'⟫_ℝ) *
        Complex.exp (Complex.I * (⟪p + p', x - (2 : ℝ)⁻¹ • (q + q')⟫_ℝ / hbar : ℝ)) := by
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [smul_add, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_right,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [real_inner_comm q p']
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hhC]
  ring

theorem weylCoord_mul {hbar : ℝ} (hh : 0 < hbar) (q p q' p' : Coord n) (f : Osc n) :
    weylCoord hbar q p (weylCoord hbar q' p' f) =
      phase hbar (⟪q, p'⟫_ℝ - ⟪p, q'⟫_ℝ) • weylCoord hbar (q + q') (p + p') f := by
  apply Lp.ext
  have shifted : ∀ᵐ x ∂volume,
      weylCoord hbar q' p' f (x - q) =
        Complex.exp (Complex.I * (⟪p', x - q - (2 : ℝ)⁻¹ • q'⟫_ℝ / hbar : ℝ)) *
          f (x - q - q') :=
    Filter.EventuallyEq.comp_tendsto (weylCoord_apply hbar q' p' f)
      (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  filter_upwards [weylCoord_apply hbar q p (weylCoord hbar q' p' f), shifted,
    weylCoord_apply hbar (q + q') (p + p') f,
    Lp.coeFn_smul (phase hbar (⟪q, p'⟫_ℝ - ⟪p, q'⟫_ℝ)) (weylCoord hbar (q + q') (p + p') f)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄, Pi.smul_apply, h₃, smul_eq_mul, ← mul_assoc, ← mul_assoc,
    weylCoord_phase hh, sub_sub]

variable {H : Hilbert} {hbar : ℝ}

/-- Transport the full coordinate Weyl displacement to the system carrier. -/
def disp (_hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z : Label) : Unitary H H :=
  (U.trans (weylCoord hbar (B.project z.1) (B.project z.2))).trans U.symm

private theorem coord_disp (hh : 0 < hbar) (B : Resolution g s)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g + s)) (z : Label) (v : H.E) :
    U (disp hh B U z v) = weylCoord hbar (B.project z.1) (B.project z.2) (U v) := by
  simp only [disp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

theorem disp_apply (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z : Label) (v : H.E) :
    ∀ᵐ x : Coord (g + s) ∂volume,
      U (disp hh B U z v) x =
        Complex.exp (Complex.I *
          (⟪B.project z.2, x - (2 : ℝ)⁻¹ • B.project z.1⟫_ℝ / hbar : ℝ)) *
            U v (x - B.project z.1) := by
  rw [coord_disp]
  exact weylCoord_apply _ _ _ _

theorem disp_weyl (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z w : Label) (v : H.E) :
    disp hh B U z (disp hh B U w v) = phase hbar (B.skew z w) • disp hh B U (z + w) v := by
  apply U.injective
  simp only [coord_disp, map_smul, Resolution.skew, Prod.fst_add, Prod.snd_add, project_add]
  exact weylCoord_mul hh _ _ _ _ _

theorem disp_zero (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (v : H.E) : disp hh B U 0 v = v := by
  apply U.injective
  simp only [coord_disp, Prod.fst_zero, Prod.snd_zero, project_zero, weylCoord_zero]

theorem disp_cancel (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (z : Label) (v : H.E) : disp hh B U z (disp hh B U (-z) v) = v := by
  rw [disp_weyl, add_neg_cancel, disp_zero]
  have hskew : B.skew z (-z) = 0 := by
    simp only [Resolution.skew, Prod.fst_neg, Prod.snd_neg, project_neg, inner_neg_right,
      real_inner_comm (B.project z.1), sub_self]
  simp [hskew, phase]

end QG.Oscillator
