import QG.Scalar.BlackHoles.Barriers.RadialWaves.Wronskian
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Tortoise

/-! Propagation of exact Cauchy data from the incoming end and across
overlapping Taylor disks. The nonzero current supplies a global frame. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

def radialGerm (V : ℝ → ℝ) (k : ℝ) (f : Wave) (x : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧
  HasDerivAt (deriv f) (((V x : ℂ) - (k : ℂ)^2) * f x) x

def sameData (f g : Wave) (x : ℝ) := f x = g x ∧ deriv f x = deriv g x

variable {k : ℝ} {V : ℝ → ℝ} {f g : Wave} {x y : ℝ}

private theorem const_on_interval {u : Wave} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, HasDerivAt u 0 t) : u x = u y := by
  have hd : ∀ t ∈ uIcc x y, HasDerivAt u 0 t := by rwa [uIcc_of_le hxy]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simpa only [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] using he.symm

private theorem bracket_const (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, radialGerm V k f t)
    (hg : ∀ t ∈ Icc x y, radialGerm V k g t) :
    waveBracket f g x = waveBracket f g y := by
  refine const_on_interval hxy fun t ht => ?_
  have he := waveBracket_deriv (E := 0) (hf t ht).1 (hg t ht).1 (hf t ht).2
    (by rw [add_zero]; exact (hg t ht).2)
  simpa using he

private theorem ratio_const (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, radialGerm V k f t)
    (hg : ∀ t ∈ Icc x y, radialGerm V k g t)
    (hn : ∀ t ∈ Icc x y, f t ≠ 0) (hw : waveBracket f g y = 0) :
    g x / f x = g y / f y := by
  refine const_on_interval (u := fun t => g t / f t) hxy fun t ht => ?_
  have ht' : Icc t y ⊆ Icc x y := Icc_subset_Icc ht.1 le_rfl
  have he := (bracket_const ht.2 (fun z hz => hf z (ht' hz)) (fun z hz => hg z (ht' hz))).trans hw
  have hd := (hg t ht).1.hasDerivAt.div (hf t ht).1.hasDerivAt (hn t ht)
  have hsub : deriv g t * f t - g t * deriv f t = 0 := by
    unfold waveBracket at he
    linear_combination -he
  rw [hsub, zero_div] at hd
  exact hd

private theorem data_of_bracket (hn : f x ≠ 0) (hw : waveBracket f g x = 0)
    (he : g x / f x = 1) : sameData f g x := by
  have hv := (div_eq_one_iff_eq hn).mp he
  refine ⟨hv.symm, mul_left_cancel₀ hn ?_⟩
  unfold waveBracket at hw
  rw [hv, mul_comm (deriv f x)] at hw
  exact sub_eq_zero.mp hw

theorem propagate_data (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, radialGerm V k f t)
    (hg : ∀ t ∈ Icc x y, radialGerm V k g t)
    (hn : ∀ t ∈ Icc x y, f t ≠ 0) (h : sameData f g x) : sameData f g y := by
  have hw : waveBracket f g y = 0 := by
    rw [← bracket_const hxy hf hg, waveBracket, h.1, h.2, mul_comm, sub_self]
  refine data_of_bracket (hn _ (right_mem_Icc.mpr hxy)) hw ?_
  rw [← ratio_const hxy hf hg hn hw, ← h.1, div_self (hn _ (left_mem_Icc.mpr hxy))]

theorem incoming_data (hf : ∀ t ∈ Iic x, radialGerm V k f t)
    (hg : ∀ t ∈ Iic x, radialGerm V k g t)
    (hn : ∀ t ∈ Iic x, f t ≠ 0)
    (hi : asymptote f k atBot 1 0) (hj : asymptote g k atBot 1 0) : sameData f g x := by
  have hw : waveBracket f g x = 0 := by
    have hl := waveBracket_limit ((eventually_le_atBot x).mono fun t ht => (hf t ht).1)
      ((eventually_le_atBot x).mono fun t ht => (hg t ht).1) hi hj
    simp only [mul_zero, zero_mul, sub_zero] at hl
    apply tendsto_nhds_unique _ hl
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot x] with t ht
    exact (bracket_const ht (fun z hz => hf z hz.2) (fun z hz => hg z hz.2)).symm
  refine data_of_bracket (hn x self_mem_Iic) hw ?_
  let c := g x / f x
  have he : ∀ᶠ t in atBot, g t = c * f t := by
    filter_upwards [eventually_le_atBot x] with t ht
    exact (div_eq_iff (hn t ht)).mp (ratio_const ht (fun z hz => hf z hz.2)
      (fun z hz => hg z hz.2) (fun z hz => hn z hz.2) hw)
  have h₁ : Tendsto (fun t => f t - cis (k*t)) atBot (𝓝 0) := by simpa using hi.1
  have h₂ : Tendsto (fun t => g t - cis (k*t)) atBot (𝓝 0) := by simpa using hj.1
  have ht := (h₂.sub (h₁.const_mul c)).norm
  simp only [mul_zero, sub_zero, norm_zero] at ht
  have hzero : ‖c - 1‖ = 0 := by
    apply tendsto_nhds_unique _ ht
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with t ht
    rw [ht, show c * f t - cis (k*t) - c * (f t - cis (k*t)) =
      (c - 1) * cis (k*t) by ring, norm_mul, norm_cis, mul_one]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem jost_germ {s : Species} {l : ℕ} (j : Jost s l k) (x : ℝ) :
    radialGerm (fun u => radialV s l (radius u)) k j.χ x := by
  refine ⟨j.equation.1.differentiable (by decide) x,
    hasDerivAt_jost_deriv (V := fun u => radialV s l (radius u)) (z := k) j.equation.1 (fun u => ?_) x⟩
  simpa only [tortoise_radius] using j.equation.2 (radius u) (radius_gt u)

theorem jost_ne {s : Species} {l : ℕ} (hk : 0 < k) (j : Jost s l k) (x : ℝ) :
    j.χ x ≠ 0 := by
  have h := current_eq (V := fun u => radialV s l (radius u)) j.equation.1
    (fun u => by simpa only [tortoise_radius] using j.equation.2 (radius u) (radius_gt u)) j.inWave x
  intro he
  rw [he, map_zero, zero_mul, Complex.zero_im] at h
  exact hk.ne h

theorem jost_unique {s : Species} {l : ℕ} (hk : 0 < k) (j q : Jost s l k) :
    j.χ = q.χ ∧ j.A = q.A ∧ j.B = q.B := by
  have he : j.χ = q.χ := by
    funext x
    exact (incoming_data (x := x) (fun t _ => jost_germ j t) (fun t _ => jost_germ q t)
      (fun t _ => jost_ne hk j t) j.inWave q.inWave).1
  have ho := j.outWave
  rw [he] at ho
  have hd : ∀ᶠ x in atTop, DifferentiableAt ℝ q.χ x :=
    .of_forall (q.equation.1.differentiable (by decide))
  have hw (c d : ℂ) : j.A * d - j.B * c = q.A * d - q.B * c := by
    have heq : asymptote (planeField k c d) k atTop c d := by
      simp only [asymptote, planeField, add_sub_cancel_left, sub_self, deriv_const']
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    have hd' : ∀ᶠ x in atTop, DifferentiableAt ℝ (planeField k c d) x :=
      .of_forall fun x => (planeField_deriv k x c d).differentiableAt
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (by exact_mod_cast hk.ne')) (tendsto_nhds_unique (waveBracket_limit hd hd' ho heq)
        (waveBracket_limit hd hd' q.outWave heq))
  exact ⟨he, by simpa using hw 0 1, by simpa using hw 1 0⟩

theorem barrier_unique (F G : Barrier) {s : Species} {l : ℕ}
    (hs : validMode s l) (hk : 0 < k) : F.A s l k = G.A s l k ∧ F.B s l k = G.B s l k := by
  obtain ⟨j, hj, hj'⟩ := F.solutions s l hs k hk
  obtain ⟨q, hq, hq'⟩ := G.solutions s l hs k hk
  rw [hj, hq, hj', hq']
  exact (jost_unique hk j q).2

end QG.Scalar.Barriers
