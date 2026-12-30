import QG.Canonical.BlackHoles.PolygonView
import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The positive radial scale in the ordered sixteen-particle polygon coordinates of Volume
V. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (reserve)
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalPolygonScale

/-- The TT energy after subtracting the scalar energy. -/
def energy (a : Row) : ℝ := a.energy - ‖a.scalar‖

/-- The common shift per TT leg, from the exact measured momenta. -/
def center (a : Row) : Space3 := (16 : ℝ)⁻¹ • (a.momentum - a.scalar)

theorem norm_center (a : Row) : ‖center a‖ = ‖a.momentum - a.scalar‖ / 16 := by
  rw [center, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (16 : ℝ)⁻¹), div_eq_inv_mul]

private theorem rotate_norm {g : Mat3} (hg : spinFrame g) (u : Space3) :
    ‖rotate g u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : g.mulVec u ⬝ᵥ g.mulVec u = u ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hg.1, Matrix.one_mulVec]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [pow_two, dotProduct, rotate, WithLp.ofLp_toLp] using h

/-- The size and gap hypotheses on the normalized polygon and the
perturbative bounds on its physical row. -/
structure Margins (y : IdleLaw.Order) (a : Row) (m gap : ℝ) : Prop where
  frame : spinFrame a.frame
  normalized : (∑ j, ‖y j‖) = 1
  normPos : 0 < m
  gapPos : 0 < gap
  legNorm : ∀ j, m ≤ ‖y j‖
  legGap : ∀ j : Fin 15, ‖y j.castSucc‖ + gap ≤ ‖y j.succ‖
  energyPos : 0 < energy a
  momentum : ‖a.momentum - a.scalar‖ ≤ energy a / 2
  centerNorm : ‖center a‖ ≤ energy a * m / 8
  centerGap : ‖center a‖ ≤ energy a * gap / 8

private theorem leg_error {y : IdleLaw.Order} {a : Row} (hg : spinFrame a.frame)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (j : Fin 16) :
    |‖legs y a ρ j‖ - ρ * ‖y j‖| ≤ ‖center a‖ := by
  have h := abs_norm_sub_norm_le (legs y a ρ j) (ρ • rotate a.frame (y j))
  have hsub : legs y a ρ j - ρ • rotate a.frame (y j) = center a := by
    change center a + ρ • rotate a.frame (y j) - ρ • rotate a.frame (y j) = _
    abel
  rwa [hsub, norm_smul, Real.norm_of_nonneg hρ, rotate_norm hg] at h

/-- The height at any nonnegative scale differs from the scale by at
most the norm of the actual centred momentum. -/
theorem height_error {y : IdleLaw.Order} {a : Row} (hg : spinFrame a.frame)
    (hn : (∑ j, ‖y j‖) = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |height y a ρ - ρ| ≤ ‖a.momentum - a.scalar‖ := by
  have hs : (∑ j : Fin 16, ρ * ‖y j‖) = ρ := by rw [← Finset.mul_sum, hn, mul_one]
  unfold height
  calc
    _ = |∑ j : Fin 16, (‖legs y a ρ j‖ - ρ * ‖y j‖)| := by rw [Finset.sum_sub_distrib, hs]
    _ ≤ ∑ j : Fin 16, |‖legs y a ρ j‖ - ρ * ‖y j‖| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 16, ‖center a‖ := Finset.sum_le_sum fun j _ => leg_error hg hρ j
    _ = ‖a.momentum - a.scalar‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_center]
      ring

private theorem hasDerivAt_norm_of_ne {g : ℝ → Space3} {v : Space3} {t : ℝ}
    (hg : HasDerivAt g v t) (hn : ‖g t‖ ≠ 0) :
    HasDerivAt (fun u => ‖g u‖) (⟪g t, v⟫_ℝ / ‖g t‖) t := by
  have h := hg.norm_sq.sqrt (pow_ne_zero 2 hn)
  have he : (fun u => Real.sqrt (‖g u‖ ^ 2)) = fun u => ‖g u‖ :=
    funext fun u => Real.sqrt_sq (norm_nonneg (g u))
  rw [he, Real.sqrt_sq (norm_nonneg (g t)), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

private theorem continuous_height_fixed (y : IdleLaw.Order) (a : Row) :
    Continuous (height y a) := by
  unfold height legs
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.add (continuous_id.smul continuous_const)).norm

private theorem nonnegative_of_threshold {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : energy a / 2 ≤ ρ) : 0 ≤ ρ := by
  linarith only [h.energyPos, hρ]

private theorem leg_size {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : energy a / 2 ≤ ρ) (j : Fin 16) :
    energy a * m / 4 ≤ ‖legs y a ρ j‖ := by
  have hρ₀ := nonnegative_of_threshold h hρ
  have hm := mul_le_mul_of_nonneg_left (h.legNorm j) hρ₀
  have hmin := mul_le_mul_of_nonneg_right hρ h.normPos.le
  have herr := (abs_le.mp (leg_error (y := y) h.frame hρ₀ j)).1
  nlinarith only [hm, hmin, herr, h.centerNorm, mul_pos h.energyPos h.normPos]

private theorem leg_slope {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : energy a / 2 ≤ ρ) (j : Fin 16) :
    ‖y j‖ / 2 ≤ ⟪legs y a ρ j, rotate a.frame (y j)⟫_ℝ / ‖legs y a ρ j‖ := by
  let u := rotate a.frame (y j)
  have hun : ‖u‖ = ‖y j‖ := rotate_norm h.frame _
  have hρ₀ := nonnegative_of_threshold h hρ
  have hnorm : 0 < ‖legs y a ρ j‖ :=
    (show 0 < energy a * m / 4 by positivity [h.energyPos, h.normPos]).trans_le (leg_size h hρ j)
  have hcm : 3 * ‖center a‖ ≤ ρ * ‖u‖ := by
    have hm := mul_le_mul_of_nonneg_left (h.legNorm j) hρ₀
    have hmin := mul_le_mul_of_nonneg_right hρ h.normPos.le
    rw [hun]
    nlinarith only [hm, hmin, h.centerNorm, mul_pos h.energyPos h.normPos]
  have hupper : ‖legs y a ρ j‖ ≤ ‖center a‖ + ρ * ‖u‖ := by
    change ‖center a + ρ • u‖ ≤ _
    simpa only [norm_smul, Real.norm_of_nonneg hρ₀] using norm_add_le (center a) (ρ • u)
  have hinner : -(‖center a‖ * ‖u‖) ≤ ⟪center a, u⟫_ℝ :=
    (neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _)
  have hSum : ⟪legs y a ρ j, u⟫_ℝ = ⟪center a, u⟫_ℝ + ρ * (‖u‖ * ‖u‖) := by
    change ⟪center a + ρ • u, u⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]
  rw [← hun]
  apply (le_div_iff₀ hnorm).mpr
  have h₁ := mul_le_mul_of_nonneg_left hupper (norm_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right hcm (norm_nonneg u)
  nlinarith only [h₁, h₂, hSum, hinner]

theorem height_derivative {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : energy a / 2 ≤ ρ) :
    HasDerivAt (height y a) (∑ j, ⟪legs y a ρ j, rotate a.frame (y j)⟫_ℝ / ‖legs y a ρ j‖) ρ := by
  unfold height
  apply HasDerivAt.fun_sum
  intro j _
  have hf : HasDerivAt (legs y a · j) (rotate a.frame (y j)) ρ := by
    unfold legs
    simpa only [center, one_smul] using! (((hasDerivAt_id' ρ).smul_const
      (rotate a.frame (y j))).const_add (center a))
  have hn : ‖legs y a ρ j‖ ≠ 0 :=
    ((show 0 < energy a * m / 4 by positivity [h.energyPos, h.normPos]).trans_le (leg_size h hρ j)).ne'
  exact hasDerivAt_norm_of_ne hf hn

/-- The scale derivative is bounded below uniformly by one half
throughout the positive perturbative range. -/
theorem height_deriv_lower {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : energy a / 2 ≤ ρ) :
    (1 / 2 : ℝ) ≤ deriv (height y a) ρ := by
  rw [(height_derivative h hρ).deriv]
  have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 16))) => leg_slope h hρ j
  rwa [← Finset.sum_div, h.normalized] at hs

theorem height_strictMonoOn {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) : StrictMonoOn (height y a) (Ici (energy a / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_height_fixed y a).continuousOn ?_
  intro ρ hρ
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (height_deriv_lower h (interior_subset hρ))

private def PositiveRoot (y : IdleLaw.Order) (a : Row) (ρ : ℝ) : Prop :=
  0 < ρ ∧ height y a ρ = energy a

/-- Exact height has a unique positive root. Every positive solution
lies between the TT energy minus and plus the actual shift norm. -/
theorem existsUnique_positiveRoot {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) : ∃! ρ, 0 < ρ ∧ height y a ρ = energy a := by
  let d := energy a
  let p := ‖a.momentum - a.scalar‖
  have hl₀ : 0 ≤ d - p := by linarith only [h.momentum, h.energyPos]
  have hu₀ : 0 ≤ d + p := by positivity [h.energyPos, norm_nonneg (a.momentum - a.scalar)]
  have hlu : d - p ≤ d + p := by linarith only [norm_nonneg (a.momentum - a.scalar)]
  have hl := (abs_le.mp (height_error h.frame h.normalized hl₀)).2
  have hu := (abs_le.mp (height_error h.frame h.normalized hu₀)).1
  have hmem : d ∈ Icc (height y a (d - p)) (height y a (d + p)) :=
    ⟨by linarith only [hl], by linarith only [hu]⟩
  obtain ⟨ρ, hρ, he⟩ := intermediate_value_Icc hlu (continuous_height_fixed y a).continuousOn hmem
  have hρ₀ : 0 < ρ := by
    linarith only [hρ.1, h.momentum, h.energyPos]
  refine ⟨ρ, ⟨hρ₀, he⟩, ?_⟩
  intro τ hτ
  have hτl := (abs_le.mp (height_error h.frame h.normalized hτ.1.le)).2
  have hτbound : d / 2 ≤ τ := by linarith only [hτ.2, hτl, h.momentum]
  have hρbound : d / 2 ≤ ρ := by linarith only [hρ.1, h.momentum]
  exact (height_strictMonoOn h).injOn hτbound hρbound (hτ.2.trans he.symm)

/-- Use the unique exact positive solution where it exists. -/
def scale (y : IdleLaw.Order) (a : Row) : ℝ := by
  classical
  exact if h : ∃! ρ, PositiveRoot y a ρ then h.exists.choose else 0

theorem scale_spec {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) :
    0 < scale y a ∧ height y a (scale y a) = energy a := by
  have hex : ∃! ρ, PositiveRoot y a ρ := existsUnique_positiveRoot h
  rw [scale, dite_eq_left hex]
  exact hex.exists.choose_spec

theorem scale_eq_of_height {y : IdleLaw.Order} {a : Row} {m gap ρ : ℝ}
    (h : Margins y a m gap) (hρ : 0 < ρ) (he : height y a ρ = energy a) :
    scale y a = ρ := by
  obtain ⟨t, _, ht⟩ := existsUnique_positiveRoot h
  exact (ht _ (scale_spec h)).trans (ht _ ⟨hρ, he⟩).symm

theorem scale_bounds {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) :
    scale y a ∈ Icc (energy a - ‖a.momentum - a.scalar‖)
      (energy a + ‖a.momentum - a.scalar‖) := by
  have hs := scale_spec h
  have he := abs_le.mp (height_error h.frame h.normalized hs.1.le)
  rw [hs.2] at he
  exact ⟨by linarith only [he.2], by linarith only [he.1]⟩

private theorem scale_ge_half {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) : energy a / 2 ≤ scale y a := by
  linarith only [(scale_bounds h).1, h.momentum]

theorem scale_deriv_lower {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) : (1 / 2 : ℝ) ≤ deriv (height y a) (scale y a) :=
  height_deriv_lower h (scale_ge_half h)

theorem scale_leg_size {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) (j : Fin 16) : energy a * m / 4 ≤ ‖legs y a (scale y a) j‖ :=
  leg_size h (scale_ge_half h) j

/-- The common shift preserves successive gaps when it is small
relative to the TT energy times the gap margin. -/
theorem scale_ordered {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) : StrictMono (fun j => ‖legs y a (scale y a) j‖) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  have hs := (scale_spec h).1
  have h1 := (abs_le.mp (leg_error (y := y) h.frame hs.le j.castSucc)).2
  have h2 := (abs_le.mp (leg_error (y := y) h.frame hs.le j.succ)).1
  have hgap := mul_le_mul_of_nonneg_left (h.legGap j) hs.le
  have hbound := mul_le_mul_of_nonneg_right (scale_ge_half h) h.gapPos.le
  nlinarith only [h1, h2, hgap, hbound, h.centerGap, mul_pos h.energyPos h.gapPos]

theorem scale_high_legs {s : IdleLaw.Setting} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : Margins y a m gap) (hhigh : r s.1 ^ (4 / 5 : ℝ) < energy a * m / 4) :
    ∀ j, r s.1 ^ (4 / 5 : ℝ) < ‖legs y a (scale y a) j‖ :=
  fun j => hhigh.trans_le (scale_leg_size h j)

/-- Below the unique positive root the height is strictly below the
TT energy, including the part below the derivative estimate. -/
theorem height_lt_energy_iff {y : IdleLaw.Order} {a : Row} {m gap t : ℝ}
    (h : Margins y a m gap) (ht : 0 ≤ t) : height y a t < energy a ↔ t < scale y a := by
  by_cases hlow : t < energy a / 2
  · have he := (abs_le.mp (height_error h.frame h.normalized ht)).2
    exact iff_of_true (by linarith only [he, hlow, h.momentum])
      (hlow.trans_le (scale_ge_half h))
  · rw [← (scale_spec h).2]
    exact (height_strictMonoOn h).lt_iff_lt (not_lt.mp hlow) (scale_ge_half h)

theorem energy_lt_height_iff {y : IdleLaw.Order} {a : Row} {m gap t : ℝ}
    (h : Margins y a m gap) (ht : 0 ≤ t) : energy a < height y a t ↔ scale y a < t := by
  by_cases hlow : t < energy a / 2
  · have he := (abs_le.mp (height_error h.frame h.normalized ht)).2
    exact iff_of_false (by linarith only [he, hlow, h.momentum])
      (not_lt_of_ge (hlow.le.trans (scale_ge_half h)))
  · rw [← (scale_spec h).2]
    exact (height_strictMonoOn h).lt_iff_lt (scale_ge_half h) (not_lt.mp hlow)

private theorem continuous_energy : Continuous energy := by
  unfold energy Row.energy Row.scalar
  fun_prop

theorem continuous_height :
    Continuous (fun p : IdleLaw.Order × Row × ℝ => height p.1 p.2.1 p.2.2) := by
  unfold height
  refine continuous_finsetSum _ fun j _ => ?_
  have hf : Continuous (fun p : IdleLaw.Order × Row × ℝ => p.2.1.frame) := by
    unfold Row.frame
    fun_prop
  have hu : Continuous (fun p : IdleLaw.Order × Row × ℝ => p.1 j) :=
    (continuous_apply j).comp continuous_fst
  have hrot : Continuous (fun p : IdleLaw.Order × Row × ℝ => rotate p.2.1.frame (p.1 j)) :=
    (PiLp.continuous_toLp 2 _).comp (hf.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hu))
  have hc : Continuous (fun p : IdleLaw.Order × Row × ℝ => center p.2.1) := by
    unfold center Row.momentum Row.scalar
    fun_prop
  exact (hc.add (continuous_snd.snd.smul hrot)).norm

private theorem continuous_of_brackets {X : Type*} [TopologicalSpace X]
    {f e : X → ℝ} {H : X → ℝ → ℝ} (he : Continuous e)
    (hH : ∀ t, Continuous fun a => H a t) (hpos : ∀ a, 0 < f a)
    (hlo : ∀ a t, 0 ≤ t → (H a t < e a ↔ t < f a))
    (hhi : ∀ a t, 0 ≤ t → (e a < H a t ↔ f a < t)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let δ := min (f a / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos (hpos a)) (half_pos hε)
  have hlo₀ : 0 ≤ f a - δ := by
    have hh := min_le_left (f a / 2) (ε / 2)
    linarith only [hpos a, hh]
  have hhi₀ : 0 ≤ f a + δ := by linarith only [hpos a, hδ]
  have hleft : H a (f a - δ) < e a := (hlo a _ hlo₀).mpr (sub_lt_self _ hδ)
  have hright : e a < H a (f a + δ) := (hhi a _ hhi₀).mpr (lt_add_of_pos_right _ hδ)
  have hl : ∀ᶠ b in 𝓝 a, H b (f a - δ) < e b := (isOpen_lt (hH (f a - δ)) he).mem_nhds hleft
  have hr : ∀ᶠ b in 𝓝 a, e b < H b (f a + δ) := (isOpen_lt he (hH (f a + δ))).mem_nhds hright
  filter_upwards [hl, hr] with b hb₁ hb₂
  have hl' := (hlo b _ hlo₀).mp hb₁
  have hr' := (hhi b _ hhi₀).mp hb₂
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hl', hr', hδε, hε]

/-- The scale is continuous on every physical domain on which the
normalized polygon coordinates depend continuously on the row. -/
theorem scale_continuousOn {D : Set Row} {m gap : ℝ} {poly : Row → IdleLaw.Order}
    (hc : ContinuousOn poly D) (hm : ∀ a ∈ D, Margins (poly a) a m gap) :
    ContinuousOn (fun a => scale (poly a) a) D := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun a : D => scale (poly a) (a : Row))
  have hc' : Continuous (fun a : D => poly a) := continuousOn_iff_continuous_domRestrict.mp hc
  have hrow : Continuous (fun a : D => (a : Row)) := continuous_subtype_val
  have hh (t : ℝ) : Continuous (fun a : D => height (poly a) a t) := by
    let g : D → IdleLaw.Order × Row × ℝ := fun a => (poly a, ((a : Row), t))
    have hpair : Continuous g :=
      hc'.prodMk (hrow.prodMk (continuous_const : Continuous fun _ : D => t))
    have hccomp := Continuous.comp
      (g := fun p : IdleLaw.Order × Row × ℝ => height p.1 p.2.1 p.2.2) (f := g)
      continuous_height hpair
    exact hccomp
  have he : Continuous (fun a : D => energy a) := continuous_energy.comp hrow
  refine continuous_of_brackets (f := fun a : D => scale (poly a) a)
    (e := fun a : D => energy a) (H := fun a : D => height (poly a) a) he hh ?_ ?_ ?_
  · intro a
    exact (scale_spec (hm a a.property)).1
  · intro a t ht
    exact height_lt_energy_iff (hm a a.property) ht
  · intro a t ht
    exact energy_lt_height_iff (hm a a.property) ht

/-- A whole-row representative for one or more measurable coordinate domains. -/
def chartScale (D : Set Row) (poly : Row → IdleLaw.Order) : Row → ℝ := by
  classical
  exact D.piecewise (fun a => scale (poly a) a) 0

theorem chartScale_eq {D : Set Row} {poly : Row → IdleLaw.Order} {a : Row} (ha : a ∈ D) :
    chartScale D poly a = scale (poly a) a := by
  classical
  exact piecewise_eq_of_mem _ _ _ ha

theorem chartScale_measurable {D : Set Row} {poly : Row → IdleLaw.Order} {m gap : ℝ}
    (hD : MeasurableSet D) (hc : ContinuousOn poly D) (hm : ∀ a ∈ D, Margins (poly a) a m gap) :
    Measurable (chartScale D poly) := by
  classical
  exact (scale_continuousOn hc hm).measurable_piecewise continuousOn_const hD

/-- Closing the normalized shape preserves the exact total physical
momentum when the scalar momentum is included. -/
theorem momentum_sum {y : IdleLaw.Order} (a : Row) (closed : (∑ j, y j) = 0) (t : ℝ) :
    (∑ j, legs y a t j) + a.scalar = a.momentum := by
  have hsum : (∑ j, rotate a.frame (y j)) = 0 := by
    ext i
    have hz (b : Axis) : (∑ j, y j b) = 0 := by
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using
        congrArg (fun v : Space3 => v b) closed
    simp only [rotate, WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  simp only [legs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, hsum, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

private theorem rotate_neg (g : Mat3) (v : Space3) : rotate g (-v) = -rotate g v := by
  unfold rotate
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private theorem legs_reflect {mirror : IdleLaw.Shape41 → IdleLaw.Shape41} (y : IdleLaw.Order)
    (a : Row) (t : ℝ) : legs (-y) (reflect mirror a) t = -legs y a t := by
  funext j
  change _ • (-a.momentum - -a.scalar) + t • rotate a.frame (-y j) = _
  have hsub : -a.momentum - -a.scalar = -(a.momentum - a.scalar) := by abel
  rw [rotate_neg, hsub, smul_neg, smul_neg]
  change _ = -((16 : ℝ)⁻¹ • (a.momentum - a.scalar) + t • rotate a.frame (y j))
  abel

/-- The positive scale is exactly unchanged by the physical mirror. -/
theorem scale_reflect {mirror : IdleLaw.Shape41 → IdleLaw.Shape41} {y : IdleLaw.Order} {a : Row}
    {m gap : ℝ} (h : Margins y a m gap) :
    scale (-y) (reflect mirror a) = scale y a := by
  have he (t : ℝ) : height (-y) (reflect mirror a) t = height y a t := by
    unfold height
    rw [legs_reflect]
    simp only [Pi.neg_apply, norm_neg]
  have hd : energy (reflect mirror a) = energy a := by
    change a.energy - ‖-a.scalar‖ = a.energy - ‖a.scalar‖
    rw [norm_neg]
  have eq (t : ℝ) : PositiveRoot (-y) (reflect mirror a) t ↔ PositiveRoot y a t := by
    unfold PositiveRoot
    rw [he, hd]
  obtain ⟨t, ht, hu⟩ := existsUnique_positiveRoot h
  have hex : ∃! t, PositiveRoot (-y) (reflect mirror a) t :=
    ⟨t, (eq t).mpr ht, fun u hu' => hu u ((eq u).mp hu')⟩
  rw [scale, dite_eq_left hex]
  exact (hu _ ((eq _).mp hex.exists.choose_spec)).trans (hu _ (scale_spec h)).symm

/-- The physical row bounds follow from the dyadic mass window. The
threshold is independent of the schedule, collapse and entrance. -/
theorem eventually_mass_row_bounds (m gap : ℝ) (hm : 0 < m) (hg : 0 < gap) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
      ∀ a : Row, a.energy ∈ Icc (reserve s / 2) (2 * reserve s) →
      ‖a.momentum‖ ≤ r s.1 ^ (3 / 4 : ℝ) →
      ‖a.scalar‖ ≤ 2 * r s.1 ^ (11 / 20 : ℝ) →
      0 < energy a ∧ ‖a.momentum - a.scalar‖ ≤ energy a / 2 ∧
        ‖center a‖ ≤ energy a * m / 8 ∧ ‖center a‖ ≤ energy a * gap / 8 ∧
        r s.1 ^ (4 / 5 : ℝ) < energy a * m / 4 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hp (p : ℝ) (hp : 0 < p) := (tendsto_rpow_atTop hp).comp hr
  have hlog := hr.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 5 : ℝ))).bound
    (show 0 < (1 / 2 : ℝ) by norm_num))
  filter_upwards [hr.eventually_ge_atTop (3 * Real.exp 1),
    (hp (1 / 5) (by norm_num)).eventually_ge_atTop (2 * Real.log 3),
    (hp (1 / 10) (by norm_num)).eventually_ge_atTop (max 100 (max (100 / m) (100 / gap))),
    hlog] with j hR hlog3 hsep hlog s hsj hM a hE hP hξ
  let R := r j
  let M := s.2.1
  have hR₁ : 1 ≤ R := by
    have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hR, he]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hMlo : R / 3 ≤ M := by
    have h := hM.1
    change 0.45 * R ≤ M at h
    linarith only [h, hR₀]
  have hMhi : M ≤ 3 * R := by
    have h := hM.2
    change M ≤ 2.1 * R at h
    linarith only [h, hR₀]
  have hMexp : Real.exp 1 ≤ M := by linarith only [hR, hMlo]
  have hMpos := (Real.exp_pos 1).trans_le hMexp
  have hlogM : Real.log M ≤ R ^ (1 / 5 : ℝ) := by
    have hle := Real.log_le_log hMpos hMhi
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hR₀.ne'] at hle
    have hlog' := (le_abs_self _).trans hlog
    change Real.log R ≤ (1 / 2 : ℝ) * ‖R ^ (1 / 5 : ℝ)‖ at hlog'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hR₀.le _)] at hlog'
    change 2 * Real.log 3 ≤ R ^ (1 / 5 : ℝ) at hlog3
    linarith only [hle, hlog', hlog3]
  have hsqrt₀ : 0 < Real.sqrt (Real.log M) := by
    have hle := Real.log_le_log (Real.exp_pos 1) hMexp
    rw [Real.log_exp] at hle
    exact Real.sqrt_pos.2 (by linarith only [hle])
  have hprod₁ : R ^ (9 / 10 : ℝ) * R ^ (1 / 10 : ℝ) = R := by
    rw [← Real.rpow_add hR₀]
    norm_num
  have hsqrt : Real.sqrt (Real.log M) ≤ R ^ (1 / 10 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg hR₀.le _, ?_⟩
    rw [pow_two, ← Real.rpow_add hR₀, show (1 / 10 : ℝ) + 1 / 10 = 1 / 5 by norm_num]
    exact hlogM
  have hreserve : R ^ (9 / 10 : ℝ) / 3 ≤ reserve s := by
    change R ^ (9 / 10 : ℝ) / 3 ≤ M / Real.sqrt (Real.log M)
    apply (le_div_iff₀ hsqrt₀).mpr
    have hh := mul_le_mul_of_nonneg_left hsqrt
      (div_nonneg (Real.rpow_nonneg hR₀.le (9 / 10 : ℝ)) (by norm_num : 0 ≤ (3 : ℝ)))
    calc
      _ ≤ R ^ (9 / 10 : ℝ) / 3 * R ^ (1 / 10 : ℝ) := hh
      _ = R / 3 := by rw [div_mul_eq_mul_div, hprod₁]
      _ ≤ M := hMlo
  let T := R ^ (4 / 5 : ℝ)
  have hT : 0 < T := Real.rpow_pos_of_pos hR₀ _
  have hprod₂ : R ^ (1 / 10 : ℝ) * T = R ^ (9 / 10 : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_add hR₀, show (1 / 10 : ℝ) + 4 / 5 = 9 / 10 by norm_num]
  change max 100 (max (100 / m) (100 / gap)) ≤ R ^ (1 / 10 : ℝ) at hsep
  have h100 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hsep) hT.le
  have hscaled (k : ℝ) (hk : 0 < k) (hle : 100 / k ≤ R ^ (1 / 10 : ℝ)) :
      100 * T ≤ R ^ (9 / 10 : ℝ) * k := by
    calc
      _ ≤ (R ^ (1 / 10 : ℝ) * k) * T :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hle) hT.le
      _ = _ := by rw [mul_right_comm, hprod₂]
  have hmarg := hscaled m hm ((le_max_left _ _).trans ((le_max_right _ _).trans hsep))
  have hgap := hscaled gap hg ((le_max_right _ _).trans ((le_max_right _ _).trans hsep))
  rw [hprod₂] at h100
  rw [hsj] at hP hξ ⊢
  have hpT : ‖a.momentum‖ ≤ T :=
    hP.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num))
  have hξT : ‖a.scalar‖ ≤ 2 * T :=
    hξ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)) (by norm_num))
  have hd : R ^ (9 / 10 : ℝ) / 12 ≤ energy a := by
    unfold energy
    linarith only [hE.1, hreserve, hξT, h100, hT]
  have hshift : ‖a.momentum - a.scalar‖ ≤ 3 * T :=
    (norm_sub_le _ _).trans (by linarith only [hpT, hξT])
  have hd_m := mul_le_mul_of_nonneg_right hd hm.le
  have hd_g := mul_le_mul_of_nonneg_right hd hg.le
  refine ⟨by linarith only [hd, h100, hT], by linarith only [hd, h100, hshift, hT], ?_, ?_, ?_⟩
  · rw [norm_center]
    nlinarith only [hd_m, hshift, hmarg, hT]
  · rw [norm_center]
    nlinarith only [hd_g, hshift, hgap, hT]
  · change T < energy a * m / 4
    nlinarith only [hd_m, hmarg, hT]

/-- The physical row bounds hold uniformly for every canonical live
setting and every row in the original energy, momentum and scalar
windows. The dyad threshold depends only on the norm and gap margins. -/
theorem eventually_live_row_bounds {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (m gap : ℝ) (hm : 0 < m) (hg : 0 < gap) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ a : Row, a.energy ∈ Icc (reserve l.val / 2) (2 * reserve l.val) →
      ‖a.momentum‖ ≤ r l.val.1 ^ (3 / 4 : ℝ) →
      ‖a.scalar‖ ≤ 2 * r l.val.1 ^ (11 / 20 : ℝ) →
      0 < energy a ∧ ‖a.momentum - a.scalar‖ ≤ energy a / 2 ∧
        ‖center a‖ ≤ energy a * m / 8 ∧ ‖center a‖ ≤ energy a * gap / 8 ∧
        r l.val.1 ^ (4 / 5 : ℝ) < energy a * m / 4 := by
  filter_upwards [eventually_mass_row_bounds m gap hm hg] with j hj l hl
  exact hj l.val hl (by simpa only [hl] using l.property.2.1)

end QG.Scalar.Microscopic.PhysicalPolygonScale
