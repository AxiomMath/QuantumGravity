import QG.Oscillator.Flights
import QG.Spectral.Displacement

/-! Comparison of complex-time flights on a segment in the closed right half-plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace QG.Oscillator

open ScalarModel QG.Spectral Recognition

variable {H : Hilbert}

def scaledDate (t : ℝ) (ζ : {z : ℂ // 0 ≤ z.re}) : {z : ℂ // 0 ≤ z.re} :=
  ⟨((max 0 t : ℝ) : ℂ) * ζ.val, by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      mul_nonneg (le_max_left 0 t) ζ.property⟩

@[simp] theorem scaledDate_one (ζ : {z : ℂ // 0 ≤ z.re}) : scaledDate 1 ζ = ζ := by
  apply Subtype.ext
  simp [scaledDate]

theorem continuous_scaledDate (ζ : {z : ℂ // 0 ≤ z.re}) :
    Continuous (fun t : ℝ => scaledDate t ζ) :=
  ((Complex.continuous_ofReal.comp (continuous_const.max continuous_id)).mul
    continuous_const).subtype_mk _

private def rayFactor (ζ : {z : ℂ // 0 ≤ z.re}) (t e : ℝ) : ℂ :=
  Complex.exp (-(scaledDate t ζ).val * (max 0 e : ℝ))

private def rayExp (ζ : {z : ℂ // 0 ≤ z.re}) (t e : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (-ζ.val * (max 0 e : ℝ)))

private theorem rayFactor_of_nonneg (ζ : {z : ℂ // 0 ≤ z.re}) {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    rayFactor ζ t e = rayExp ζ t e := by
  unfold rayFactor rayExp
  congr 1
  simp only [scaledDate, max_eq_right ht]
  ring

private theorem rayFactor_norm_le (ζ : {z : ℂ // 0 ≤ z.re}) (t e : ℝ) :
    ‖rayFactor ζ t e‖ ≤ 1 := by
  rw [rayFactor, Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scaledDate t ζ).property) (le_max_left _ _)

private theorem rayFactor_bb (ζ : {z : ℂ // 0 ≤ z.re}) (t : ℝ) :
    IsBoundedBorel (rayFactor ζ t) := by
  refine ⟨Continuous.measurable ?_, 1, rayFactor_norm_le ζ t⟩
  unfold rayFactor
  fun_prop

private theorem flight_scaled (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (t : ℝ) :
    flight E (scaledDate t ζ) = E.bounded (rayFactor ζ t) := rfl

@[simp] theorem flight_scaledDate_zero (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (x : H.E) :
    flight E (scaledDate 0 ζ) x = x := by
  have h : rayFactor ζ 0 = 1 := by
    funext e
    simp [rayFactor_of_nonneg ζ le_rfl, rayExp]
  rw [flight_scaled, h, boundedOne]

private theorem hasDerivAt_rayExp (ζ : {z : ℂ // 0 ≤ z.re}) (t e : ℝ) :
    HasDerivAt (fun s => rayExp ζ s e) ((-ζ.val * (max 0 e : ℝ)) * rayExp ζ t e) t := by
  simpa [rayExp, mul_comm] using
    (((hasDerivAt_id' t).ofReal_comp).mul_const (-ζ.val * (max 0 e : ℝ))).cexp

private theorem rayFactor_sub_le (ζ : {z : ℂ // 0 ≤ z.re}) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (e : ℝ) :
    ‖rayFactor ζ a e - rayFactor ζ t e‖ ≤ (‖ζ.val‖ * max 0 e) * ‖a - t‖ := by
  rw [rayFactor_of_nonneg ζ ha, rayFactor_of_nonneg ζ ht]
  exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_rayExp ζ s e).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (le_max_left _ _), ← rayFactor_of_nonneg ζ hs]
      exact mul_le_of_le_one_right (by positivity) (rayFactor_norm_le ζ s e))
    ht ha

private def rayQuotient (ζ : {z : ℂ // 0 ≤ z.re}) (t s : ℝ) : ℝ → ℂ :=
  ((s⁻¹ : ℝ) : ℂ) • (rayFactor ζ (t + s) - rayFactor ζ t)

private theorem rayQuotient_graph (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (t s : ℝ)
    (x : H.E) : Graph (E.mult (rayQuotient ζ t s)) x
      (s⁻¹ • (flight E (scaledDate (t + s) ζ) x - flight E (scaledDate t ζ) x)) := by
  have h₁ := graphBounded E (rayFactor_bb ζ (t + s)) x
  have h₂ := graphSmul (rayFactor_bb ζ t).1 (graphBounded E (rayFactor_bb ζ t) x) (-1)
  have h := graphAdd (rayFactor_bb ζ (t + s)).1 ((rayFactor_bb ζ t).1.const_smul (-1 : ℂ)) h₁ h₂
  simpa only [rayQuotient, flight_scaled, sub_eq_add_neg, neg_one_smul, Complex.coe_smul] using
    graphSmul ((rayFactor_bb ζ (t + s)).1.add ((rayFactor_bb ζ t).1.const_smul (-1 : ℂ))) h
      ((s⁻¹ : ℝ) : ℂ)

private theorem rayQuotient_bound (ζ : {z : ℂ // 0 ≤ z.re}) {t s e : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ t + s) (he : 0 ≤ e) : ‖rayQuotient ζ t s e‖ ≤ ‖ζ.val‖ * ‖freq e‖ := by
  by_cases h : s = 0
  · simpa [h, rayQuotient] using mul_nonneg (norm_nonneg ζ.val) (norm_nonneg (freq e))
  simp only [rayQuotient, Pi.smul_apply, Pi.sub_apply, norm_smul, Complex.norm_real, norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr h), mul_comm ‖s‖]
  simpa only [max_eq_right he, add_sub_cancel_left, freq, Complex.norm_real,
    Real.norm_of_nonneg he] using rayFactor_sub_le ζ ht hs e

private theorem flight_ray_preserves (E : Spectrum H) (ζ : {z : ℂ // 0 ≤ z.re}) (t : ℝ)
    {x y : H.E} (h : Graph E.operator x y) :
    Graph E.operator (flight E (scaledDate t ζ) x) (flight E (scaledDate t ζ) y) := by
  rw [flight_scaled]
  exact boundedPreserves freqMeas (rayFactor_bb ζ t) h

private theorem flight_ray_derivative {E : Spectrum H} (hE : E.nonnegative)
    (ζ : {z : ℂ // 0 ≤ z.re}) {t : ℝ} (ht : 0 < t) {x y : H.E} (h : Graph E.operator x y) :
    HasDerivAt (fun a => flight E (scaledDate a ζ) x)
      (-ζ.val • flight E (scaledDate t ζ) y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htgt := graphSmul ((rayFactor_bb ζ t).1.mul freqMeas)
    (boundedAfterGraph freqMeas (rayFactor_bb ζ t) h) (-ζ.val)
  rw [flight_scaled]
  have hnear : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), 0 < t + s := by
    have hc : Continuous (fun s : ℝ => t + s) := by fun_prop
    exact ((hc.tendsto 0).eventually (lt_mem_nhds (show 0 < t + 0 by simpa using ht))).filter_mono
      nhdsWithin_le_nhds
  have hInt := (E.domain freq freqMeas x).mp h.choose
  apply graphDominated (((rayFactor_bb ζ t).1.mul freqMeas).const_smul (-ζ.val))
    (fun s => (((rayFactor_bb ζ (t + s)).1.sub (rayFactor_bb ζ t).1).const_smul ((s⁻¹ : ℝ) : ℂ)))
    (fun s => rayQuotient_graph E ζ t s x) htgt (hInt.const_mul ((2 * ‖ζ.val‖) ^ 2))
  · filter_upwards [hnear] with s hs
    filter_upwards [positiveAE hE x] with e he
    have hd := rayQuotient_bound ζ ht.le hs.le he
    have hm : ‖((-ζ.val) • (rayFactor ζ t * freq)) e‖ ≤ ‖ζ.val‖ * ‖freq e‖ := by
      simp only [Pi.smul_apply, Pi.mul_apply, norm_smul, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (rayFactor_norm_le ζ t e))
        (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hd hm)) 2).trans_eq ?_
    ring
  · filter_upwards [positiveAE hE x] with e he
    have hv : (-ζ.val * (max 0 e : ℝ)) * rayExp ζ t e =
        ((-ζ.val) • (rayFactor ζ t * freq)) e := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, freq, max_eq_right he,
        rayFactor_of_nonneg ζ ht.le]
      ring
    rw [← hv]
    apply (hasDerivAt_rayExp ζ t e).tendsto_slope_zero.congr'
    filter_upwards [hnear] with s hs
    simp only [Pi.smul_apply, Pi.sub_apply, rayFactor_of_nonneg ζ hs.le,
      rayFactor_of_nonneg ζ ht.le, Complex.coe_smul]

private theorem flight_moving_derivative {E : Spectrum H} (hE : E.nonnegative)
    (ζ : {z : ℂ // 0 ≤ z.re}) {t : ℝ} (ht : t < 1) {f : ℝ → H.E} {v u : H.E}
    (hf : HasDerivAt f v t) (hu : Graph E.operator (f t) u) :
    HasDerivAt (fun a => flight E (scaledDate (1 - a) ζ) (f a))
      (flight E (scaledDate (1 - t) ζ) v + ζ.val • flight E (scaledDate (1 - t) ζ) u) t := by
  have hfixed : HasDerivAt (fun a => flight E (scaledDate (1 - a) ζ) (f t))
      (ζ.val • flight E (scaledDate (1 - t) ζ) u) t := by
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using
      (flight_ray_derivative hE ζ (sub_pos.mpr ht) hu).scomp_of_eq t
        ((hasDerivAt_id' t).const_sub 1) rfl
  have hdate : Tendsto (fun s : ℝ => scaledDate (1 - (t + s)) ζ) (𝓝[≠] (0 : ℝ))
      (𝓝 (scaledDate (1 - t) ζ)) := by
    have hc : Continuous (fun s : ℝ => 1 - (t + s)) := by fun_prop
    simpa only [Function.comp_def, add_zero] using
      (((continuous_scaledDate ζ).comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmove := ((continuous_flight E).tendsto (scaledDate (1 - t) ζ, v)).comp
    (hdate.prodMk_nhds hf.tendsto_slope_zero)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hmove.add hfixed.tendsto_slope_zero).congr fun s => ?_
  simp only [Function.comp_apply]
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_sub, ← smul_add, sub_add_sub_cancel]

theorem flight_segment {E F D : Spectrum H} (hE : E.nonnegative) (hF : F.nonnegative)
    (hD : D.nonnegative) {p : ℝ} (hp : 0 ≤ p) (ζ : {z : ℂ // 0 ≤ z.re}) (x : H.E)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ u v,
      Graph E.operator (flight F (scaledDate t ζ) x) u ∧
      Graph F.operator (flight F (scaledDate t ζ) x) v ∧
      D.graphBound p (flight E (scaledDate (1 - t) ζ) (u - v)) C) :
    D.graphBound p (flight E ζ x - flight F ζ x) (‖ζ.val‖ * C) := by
  obtain ⟨_, y, _, hy, _⟩ := h 0 le_rfl zero_le_one
  rw [flight_scaledDate_zero] at hy
  apply graphBound_of_displacementPowerCuts D hD hp
  intro n _
  let f (t : ℝ) := flight F (scaledDate t ζ) x
  let g (t : ℝ) := flight E (scaledDate (1 - t) ζ) (f t)
  let a (t : ℝ) := displacementPowerCut D p n (g t)
  have hf : Continuous f := (continuous_flight F).comp
    ((continuous_scaledDate ζ).prodMk continuous_const)
  have hg : Continuous g := (continuous_flight E).comp
    (((continuous_scaledDate ζ).comp (continuous_const.sub continuous_id)).prodMk hf)
  have ha : Continuous a := (displacementPowerCut D p n).continuous.comp hg
  let K : ℝ≥0 := ⟨‖ζ.val‖ * C, mul_nonneg (norm_nonneg _) hC⟩
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt a (deriv a t) t ∧ ‖deriv a t‖₊ ≤ K := by
    obtain ⟨u, v, hu, hv, z, hz, hCz⟩ := h t ht.1.le ht.2.le
    have he : flight F (scaledDate t ζ) y = v :=
      graphUnique (flight_ray_preserves F ζ t hy) hv
    have hdf : HasDerivAt f (-ζ.val • v) t := by
      simpa only [f, he] using flight_ray_derivative hF ζ ht.1 hy
    have hdg : HasDerivAt g (ζ.val • flight E (scaledDate (1 - t) ζ) (u - v)) t := by
      have hd := flight_moving_derivative hE ζ ht.2 hdf hu
      apply hd.congr_deriv
      simp only [neg_smul, map_neg, map_smul, map_sub, smul_sub]
      abel
    have hd := ((displacementPowerCut D p n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hdg
    have hda : HasDerivAt a
        (ζ.val • displacementPowerCut D p n (flight E (scaledDate (1 - t) ζ) (u - v))) t := by
      change HasDerivAt a (displacementPowerCut D p n
        (ζ.val • flight E (scaledDate (1 - t) ζ) (u - v))) t at hd
      rwa [map_smul] at hd
    refine ⟨by rw [hda.deriv]; exact hda, ?_⟩
    rw [hda.deriv]
    change ‖ζ.val • displacementPowerCut D p n (flight E (scaledDate (1 - t) ζ) (u - v))‖ ≤ ‖ζ.val‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((displacementPowerCut_norm_le D hD hp n hz).trans hCz) (norm_nonneg _)
  have hLip : LipschitzOnWith K a (Ioo (0 : ℝ) 1) :=
    (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hder t ht).1.hasDerivWithinAt) (fun t ht => (hder t ht).2)
  have hclosed := LipschitzOnWith.closure ha.continuousOn hLip
  rw [closure_Ioo zero_ne_one] at hclosed
  have hb := hclosed.dist_le_mul 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  change dist (a 0) (a 1) ≤ (‖ζ.val‖ * C) * dist (0 : ℝ) 1 at hb
  simpa only [a, g, f, dist_eq_norm, zero_sub, norm_neg, norm_one, mul_one,
    sub_self, sub_zero, flight_scaledDate_zero, scaledDate_one, ← map_sub] using hb

end QG.Oscillator
