import QG.Oscillator.Dynamics
import QG.Oscillator.Basis
import QG.Oscillator.Displace

/-! The Stone field on the Hermite core, with its configuration and momentum signs. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal SchwartzMap LineDeriv

namespace QG.Oscillator

open ScalarModel

variable {n g s : ℕ} {H : Hilbert} {hbar : ℝ}

/-- The polynomial action of the signed linear field on the coordinates. -/
def fieldPoly (hbar : ℝ) (q p : Coord n) : Module.End ℂ (CorePoly n) :=
  ∑ i, (((p i / hbar : ℝ) : ℂ) • polyOp hbar (.inl i) -
    ((q i / hbar : ℝ) : ℂ) • polyOp hbar (.inr i))

private def angle (hbar : ℝ) (q p : Coord n) (t : ℝ) (x : Coord n) : ℝ :=
  t * (⟪p, x⟫_ℝ / hbar) - t ^ 2 * (⟪p, q⟫_ℝ / (2 * hbar))

private def angleDeriv (hbar : ℝ) (q p : Coord n) (t : ℝ) (x : Coord n) : ℝ :=
  ⟪p, x⟫_ℝ / hbar - 2 * t * (⟪p, q⟫_ℝ / (2 * hbar))

private theorem angle_eq (hbar : ℝ) (q p : Coord n) (t : ℝ) (x : Coord n) :
    angle hbar q p t x = ⟪t • p, x - (2 : ℝ)⁻¹ • (t • q)⟫_ℝ / hbar := by
  simp only [angle, real_inner_smul_left, inner_sub_right, real_inner_smul_right]
  ring

private def waveDeriv (hbar : ℝ) (q p : Coord n) (f : 𝓢(Coord n, ℂ))
    (t : ℝ) (x : Coord n) : ℂ :=
  Complex.exp (Complex.I * (angle hbar q p t x : ℂ)) *
    (Complex.I * (angleDeriv hbar q p t x : ℂ) * f (x - t • q) + (∂_{-q} f) (x - t • q))

private theorem wave_hasDerivAt (hbar : ℝ) (q p : Coord n) (f : 𝓢(Coord n, ℂ))
    (t : ℝ) (x : Coord n) :
    HasDerivAt (fun u => schwartzDisp hbar (u • q) (u • p) f x)
      (waveDeriv hbar q p f t x) t := by
  have ha : HasDerivAt (fun u => angle hbar q p u x) (angleDeriv hbar q p t x) t := by
    simpa [angle, angleDeriv, Pi.sub_def] using
      (((hasDerivAt_id' t).mul_const (⟪p, x⟫_ℝ / hbar)).sub
        (((hasDerivAt_id' t).pow 2).mul_const (⟪p, q⟫_ℝ / (2 * hbar))))
  have hf : HasDerivAt (fun u : ℝ => f (x - u • q)) ((∂_{-q} f) (x - t • q)) t := by
    rw [SchwartzMap.lineDerivOp_apply, (f.hasFDerivAt (x - t • q)).differentiableAt.lineDeriv_eq_fderiv]
    simpa only [Function.comp_def, one_smul] using
      (f.hasFDerivAt (x - t • q)).comp_hasDerivAt t
        (HasDerivAt.const_sub x ((hasDerivAt_id' t).smul_const q))
  convert (ha.ofReal_comp.const_mul Complex.I).cexp.mul hf using 1
  · funext u
    rw [schwartzDisp_apply, Pi.mul_apply, angle_eq]
  · unfold waveDeriv
    ring

private theorem shift_decay (k : ℕ) (f : 𝓢(Coord n, ℂ)) (q : Coord n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 → ∀ x,
      (1 + ‖x‖) ^ k * ‖f (x - t • q)‖ ≤ C := by
  let C := (1 + ‖q‖) ^ k *
    (2 ^ k * ((Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) f)
  refine ⟨C, by dsimp [C]; positivity, fun t ht x => ?_⟩
  have hdist : 1 + ‖x‖ ≤ (1 + ‖q‖) * (1 + ‖x - t • q‖) := by
    have hx : ‖x‖ ≤ ‖x - t • q‖ + ‖t • q‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - t • q) (t • q)
    rw [norm_smul] at hx
    have hterm := mul_le_of_le_one_left (norm_nonneg q) ht
    nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg (x - t • q))]
  calc
    (1 + ‖x‖) ^ k * ‖f (x - t • q)‖ ≤
        ((1 + ‖q‖) * (1 + ‖x - t • q‖)) ^ k * ‖f (x - t • q)‖ := by gcongr
    _ ≤ C := by
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_iteratedFDeriv_zero] using
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
          (le_refl k) (le_refl 0) f (x - t • q))

private theorem angleDeriv_bound (hbar : ℝ) (q p : Coord n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 → ∀ x,
      ‖angleDeriv hbar q p t x‖ ≤ C * (1 + ‖x‖) := by
  let a := ‖p‖ / ‖hbar‖
  let b := 2 * ‖⟪p, q⟫_ℝ / (2 * hbar)‖
  refine ⟨a + b, by dsimp [a, b]; positivity, fun t ht x => ?_⟩
  have ha : ‖⟪p, x⟫_ℝ / hbar‖ ≤ a * ‖x‖ := by
    rw [norm_div, div_mul_eq_mul_div, Real.norm_eq_abs (⟪p, x⟫_ℝ)]
    exact div_le_div_of_nonneg_right (abs_real_inner_le_norm p x) (norm_nonneg _)
  have hb : ‖2 * t * (⟪p, q⟫_ℝ / (2 * hbar))‖ ≤ b := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [b]
    gcongr
    linarith
  have hab : ‖angleDeriv hbar q p t x‖ ≤ a * ‖x‖ + b :=
    (norm_sub_le _ _).trans (add_le_add ha hb)
  refine hab.trans ?_
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  nlinarith [mul_nonneg hb0 (norm_nonneg x)]

private theorem waveDeriv_decay (k : ℕ) (hbar : ℝ) (q p : Coord n) (f : 𝓢(Coord n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 → ∀ x,
      (1 + ‖x‖) ^ k * ‖waveDeriv hbar q p f t x‖ ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := shift_decay (k + 1) f q
  obtain ⟨C₂, hC₂, h₂⟩ := shift_decay k (∂_{-q} f) q
  obtain ⟨C₃, hC₃, h₃⟩ := angleDeriv_bound hbar q p
  refine ⟨C₃ * C₁ + C₂, by positivity, fun t ht x => ?_⟩
  rw [waveDeriv, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  calc
    _ ≤ (1 + ‖x‖) ^ k * (‖angleDeriv hbar q p t x‖ * ‖f (x - t • q)‖ +
        ‖(∂_{-q} f) (x - t • q)‖) := by
      gcongr
      simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] using
        norm_add_le (Complex.I * (angleDeriv hbar q p t x : ℂ) * f (x - t • q))
          ((∂_{-q} f) (x - t • q))
    _ ≤ (1 + ‖x‖) ^ k * ((C₃ * (1 + ‖x‖)) * ‖f (x - t • q)‖ +
        ‖(∂_{-q} f) (x - t • q)‖) := by gcongr; exact h₃ t ht x
    _ = C₃ * ((1 + ‖x‖) ^ (k + 1) * ‖f (x - t • q)‖) +
        (1 + ‖x‖) ^ k * ‖(∂_{-q} f) (x - t • q)‖ := by rw [pow_succ]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h₁ t ht x) hC₃) (h₂ t ht x)

private theorem schwartzOrbit_hasDerivAt (hbar : ℝ) (q p : Coord n)
    (f F : 𝓢(Coord n, ℂ)) (hF : ∀ x, waveDeriv hbar q p f 0 x = F x) :
    HasDerivAt (fun t : ℝ => weylCoord hbar (t • q) (t • p) (f.toLp 2 volume))
      (F.toLp 2 volume) 0 := by
  let diff (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (schwartzDisp hbar (t • q) (t • p) f - f)
  obtain ⟨k, hk⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure (Coord n)))
  obtain ⟨C, hC, hbound⟩ := waveDeriv_decay k hbar q p f
  let w (x : Coord n) : ℝ := ((1 + ‖x‖) ^ k)⁻¹
  have hw : Integrable w volume := by
    convert hk using 1
    funext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hpoint (x : Coord n) : Tendsto (fun t => diff t x) (𝓝[≠] 0) (𝓝 (F x)) := by
    have ht := (wave_hasDerivAt hbar q p f 0 x).tendsto_slope_zero
    simpa only [diff, smul_apply, sub_apply, Complex.coe_smul, zero_add, hF, schwartzDisp_apply,
      zero_smul, sub_zero, inner_zero_left, zero_div, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul] using ht
  have hdec (t : ℝ) (ht : ‖t‖ ≤ 1) (x : Coord n) :
      ‖waveDeriv hbar q p f t x‖ ≤ C * w x := by
    rw [show C * w x = C / (1 + ‖x‖) ^ k from rfl, le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact hbound t ht x
  have hquot (t : ℝ) (ht : ‖t‖ ≤ 1) (x : Coord n) : ‖diff t x‖ ≤ C * w x := by
    have h₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have h₁ : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by simpa [Real.norm_eq_abs] using ht)
    have hm := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (wave_hasDerivAt hbar q p f u x).hasDerivWithinAt)
      (fun u hu => hdec u (by rw [Real.norm_eq_abs]; exact abs_le.mpr hu) x) h₀ h₁
    simp only [sub_zero, zero_smul, schwartzDisp_apply, inner_zero_left, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hm
    change ‖((t⁻¹ : ℝ) : ℂ) • (schwartzDisp hbar (t • q) (t • p) f x - f x)‖ ≤ _
    rw [Complex.coe_smul, norm_smul, norm_inv]
    by_cases ht0 : t = 0
    · subst t
      simpa only [norm_zero, inv_zero, zero_mul] using mul_nonneg hC (show 0 ≤ w x by
        dsimp [w]; positivity)
    · calc
        _ ≤ ‖t‖⁻¹ * (C * w x * ‖t‖) := mul_le_mul_of_nonneg_left
          (by simpa only [schwartzDisp_apply] using hm) (by positivity)
        _ = _ := by rw [mul_comm (C * w x), ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht0), one_mul]
  have hlimit := Recognition.sqDominated (fun t => (diff t).memLp 2 volume) (F.memLp 2 volume)
    (b := fun x => (2 * C) ^ 2 * w x) (hw.const_mul _) ?_
      (ae_of_all _ hpoint)
  · have hdiff (t : ℝ) : Recognition.sqRep volume (diff t) =
        t⁻¹ • (weylCoord hbar (t • q) (t • p) (f.toLp 2 volume) - f.toLp 2 volume) := by
      rw [Recognition.sqRepEq ((diff t).memLp 2 volume)]
      change (diff t).toLp 2 volume = _
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
      dsimp only [diff]
      rw [map_smul, map_sub, SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply,
        schwartzDisp_toLp, Complex.coe_smul]
      rfl
    have hFLp : Recognition.sqRep volume F = F.toLp 2 volume :=
      Recognition.sqRepEq (F.memLp 2 volume)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [zero_add, zero_smul, weylCoord_zero, hdiff, hFLp] using hlimit
  · have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ < 1 :=
      nhdsWithin_le_nhds ((continuous_norm.tendsto (0 : ℝ)).eventually_lt_const (by simp))
    filter_upwards [hnear] with t ht
    apply ae_of_all
    intro x
    have hw0 : 0 ≤ w x := by dsimp [w]; positivity
    have hw1 : w x ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    have hf := hdec 0 (by simp) x
    rw [hF] at hf
    calc
      ‖diff t x - F x‖ ^ 2 ≤ ((2 * C) * w x) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        have he := (norm_sub_le (diff t x) (F x)).trans (add_le_add (hquot t ht.le x) hf)
        linarith
      _ = (2 * C) ^ 2 * (w x * w x) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa using mul_le_mul_of_nonneg_left hw1 hw0

private theorem waveDeriv_core (hh : 0 < hbar) (q p : Coord n) (r : CorePoly n) (x : Coord n) :
    waveDeriv hbar q p (schwartzRealize hh r) 0 x =
      (Complex.I • schwartzRealize hh (fieldPoly hbar q p r)) x := by
  let f := schwartzRealize hh r
  let eval : CorePoly n →ₗ[ℂ] ℂ :=
    { toFun := fun p => schwartzRealize hh p x
      map_add' := fun p r => congrArg (fun f : 𝓢(Coord n, ℂ) => f x)
        ((schwartzEmbedding hh).map_add p r)
      map_smul' := fun c p => congrArg (fun f : 𝓢(Coord n, ℂ) => f x)
        ((schwartzEmbedding hh).map_smul c p) }
  have heval (v : Variable n) : eval (polyOp hbar v r) = canonical hbar v f x := by
    change schwartzRealize hh (polyOp hbar v r) x = _
    rw [schwartz_polyOp, schwartzCanonical_apply]
  have hp : ⟪p, x⟫_ℝ = ∑ i, p i * x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (p i)
  have hq : ∑ i : Fin n, q i • EuclideanSpace.single i (1 : ℝ) = q := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr q
  have hderiv : fderiv ℝ (⇑f) x q =
      ∑ i : Fin n, q i • fderiv ℝ (⇑f) x (EuclideanSpace.single i 1) := by
    calc
      _ = fderiv ℝ (⇑f) x (∑ i : Fin n, q i • EuclideanSpace.single i 1) :=
        congrArg _ hq.symm
      _ = _ := by simp only [map_sum, map_smul]
  simp only [waveDeriv, angle, angleDeriv, zero_mul, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_smul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    SchwartzMap.lineDerivOp_apply, smul_apply, smul_eq_mul]
  change Complex.I * (⟪p, x⟫_ℝ / hbar : ℝ) * f x + lineDeriv ℝ (⇑f) x (-q) =
    Complex.I * eval (fieldPoly hbar q p r)
  rw [(f.hasFDerivAt x).differentiableAt.lineDeriv_eq_fderiv, map_neg, hderiv, hp]
  simp only [fieldPoly, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sum, map_sub, map_smul, smul_eq_mul, heval, canonical, Finset.sum_div,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.real_smul]
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hhC]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The full Stone field acts on each Hermite vector by the signed linear polynomial. -/
theorem field_core (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (z : Label) (r : CorePoly (g+s)) :
    Graph (fields hh B U z).operator (core hh U r)
      (core hh U (fieldPoly hbar (B.project z.1) (B.project z.2) r)) := by
  apply ((fields_stone hh B U z).2 _ _).mp
  let q := B.project z.1
  let p := B.project z.2
  let f := schwartzRealize hh r
  let F := Complex.I • schwartzRealize hh (fieldPoly hbar q p r)
  have h := schwartzOrbit_hasDerivAt hbar q p f F (waveDeriv_core hh q p r)
  let V := U.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := V.hasFDerivAt.comp_hasDerivAt 0 h
  have hF : F.toLp 2 volume = Complex.I • hermiteLp hh (fieldPoly hbar q p r) := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume
      (Complex.I • schwartzRealize hh (fieldPoly hbar q p r)) = _
    rw [map_smul]
    rfl
  rw [hF] at hd
  convert hd using 1
  · funext t
    simp only [disp, LinearIsometryEquiv.trans_apply, Prod.smul_fst, Prod.smul_snd,
      project_smul, core_coord]
    rfl
  · change Complex.I • core hh U (fieldPoly hbar q p r) =
      U.symm (Complex.I • hermiteLp hh (fieldPoly hbar q p r))
    rw [map_smul]
    rfl

end QG.Oscillator
