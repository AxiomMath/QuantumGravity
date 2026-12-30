import QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential

/-! A common forbidden core and the monotone tails of the scalar and odd potentials. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers

private def axialPotential (a c r : ℝ) : ℝ := (1 - 2 / r) * (a / r^2 + c / r^3)

private def axialSlope (a c r : ℝ) : ℝ := -2 * a * r^2 + (6*a - 3*c) * r + 8*c

private theorem hasDerivAt_axialPotential (a c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (axialPotential a c) (axialSlope a c r / r^5) r := by
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / r^2) r := by
    simpa only [neg_div, one_div] using hasDerivAt_inv hr.ne'
  have hb := (hasDerivAt_const r (c := (1 : ℝ))).sub (hi.const_mul 2)
  have hq := ((hi.pow 2).const_mul a).add ((hi.pow 3).const_mul c)
  convert hb.mul hq using 1
  · ext x
    simp only [axialPotential, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply,
      div_eq_mul_inv, inv_pow]
  · norm_num [axialSlope, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, inv_pow]
    field_simp [hr.ne']
    ring

theorem decreasing_far_potential {a c : ℝ} (ha : 0 ≤ a) (hc : -a ≤ c) :
    AntitoneOn (fun r : ℝ => (1 - 2 / r) * (a / r^2 + c / r^3)) (Ici 6) := by
  have hd (r : ℝ) (hr : r ∈ Ici (6 : ℝ)) := hasDerivAt_axialPotential a c
    (show 0 < r by linarith [mem_Ici.mp hr])
  have hf : DifferentiableOn ℝ (axialPotential a c) (Ici 6) :=
    fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
  change AntitoneOn (axialPotential a c) (Ici 6)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuousOn
    (hf.mono interior_subset) fun r hr => ?_
  have hr' := interior_subset hr
  have h : 6 ≤ r := hr'
  have hpos : 0 < r := by linarith
  rw [(hd r hr').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  unfold axialSlope
  nlinarith only [mul_nonneg ha (show 0 ≤ 2*r^2-9*r+8 by nlinarith),
    mul_nonneg (show 0 ≤ a+c by linarith) (show 0 ≤ 3*r-8 by linarith)]

private theorem axialSlope_sign {a c : ℝ} (ha : 6 ≤ a) (hc : -6 ≤ c) :
    ∃ w > (2 : ℝ),
      (∀ r > (2 : ℝ), r ≤ w → 0 ≤ axialSlope a c r) ∧
      (∀ r ≥ w, axialSlope a c r ≤ 0) := by
  have ha₀ : 0 < a := by linarith
  let B := -2*a - 3*c
  let C := 4*a + 2*c
  have hC : 0 < C := by dsimp only [C]; linarith
  let D := B^2 + 8*a*C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hs := Real.sq_sqrt hD
  have hB : |B| < Real.sqrt D := by
    refine (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [sq_abs, hs]
    dsimp only [D]
    nlinarith only [mul_pos ha₀ hC]
  let t := (B + Real.sqrt D) / (4*a)
  have ht : 0 < t := div_pos (by linarith [neg_le_abs B]) (by positivity)
  have hroot : -2*a*t^2 + B*t + C = 0 := by
    dsimp only [t]
    field_simp
    dsimp only [D] at hs
    nlinarith only [hs]
  have hp : 0 < 2*a*t - B := by
    have h : 0 < (2*a*t - B) * t := by linarith only [hroot, hC]
    exact pos_of_mul_pos_left h ht.le
  have hfac (r : ℝ) : axialSlope a c r = (2 + t - r) * (2*a*(r - 2) + (2*a*t - B)) := by
    dsimp only [axialSlope, B, C] at hroot ⊢
    linear_combination hroot
  refine ⟨2 + t, by linarith, ?_, ?_⟩
  · intro r hr hw
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hw) (by positivity)
  · intro r hw
    have hr : 0 ≤ r - 2 := by linarith
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (by positivity)

private theorem axialPotential_unimodal {a c : ℝ} (ha : 6 ≤ a) (hc : -6 ≤ c) :
    ∃ w > (2 : ℝ), MonotoneOn (axialPotential a c) (Ioc 2 w) ∧
      AntitoneOn (axialPotential a c) (Ici w) := by
  obtain ⟨w, hw, hpos, hneg⟩ := axialSlope_sign ha hc
  have hd (r : ℝ) (hr : 2 < r) := hasDerivAt_axialPotential a c (by linarith : 0 < r)
  refine ⟨w, hw, ?_, ?_⟩
  · have hy : DifferentiableOn ℝ (axialPotential a c) (Ioc 2 w) := fun r hr =>
      (hd r hr.1).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 2 w) hy.continuousOn
      (hy.mono interior_subset) fun r hr => ?_
    have hh : r ∈ Ioc 2 w := interior_subset hr
    rw [(hd r hh.1).deriv]
    exact div_nonneg (hpos r hh.1 hh.2) (by have := hh.1; positivity)
  · have hy : DifferentiableOn ℝ (axialPotential a c) (Ici w) := fun r hr =>
      (hd r (hw.trans_le hr)).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici w) hy.continuousOn
      (hy.mono interior_subset) fun r hr => ?_
    have hh : r ∈ Ici w := interior_subset hr
    rw [(hd r (hw.trans_le hh)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hneg r hh) (by have := hw.trans_le hh; positivity)

private theorem axialPotential_core {a c r : ℝ} (ha : 6 ≤ a) (hc : -6 ≤ c)
    (hr₁ : 3 ≤ r) (hr₂ : r ≤ 4) : a / 72 ≤ axialPotential a c r := by
  have hr : 0 < r := by linarith
  have hB : (1 : ℝ) / 3 ≤ 1 - 2 / r := by
    have hdiv : 2 / r ≤ (2 : ℝ) / 3 := (div_le_div_iff₀ hr (by norm_num)).mpr (by linarith)
    linarith
  have hc' : -2 ≤ c / r := (le_div_iff₀ hr).mpr (by linarith)
  have hp : a / 24 ≤ a / r ^ 2 + c / r ^ 3 := by
    have he : a / r ^ 2 + c / r ^ 3 = (a + c/r) / r^2 := by
      field_simp
    rw [he, le_div_iff₀ (by positivity : 0 < r^2)]
    have hR : r^2 ≤ 16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr₂) (by linarith : 0 ≤ r+4)]
    have hm := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ a / 24)
    linarith
  calc
    a/72 = (1/3)*(a/24) := by ring
    _ ≤ (1 - 2/r)*(a/r^2+c/r^3) :=
      mul_le_mul hB hp (by positivity) (by linarith)
    _ = axialPotential a c r := rfl

private theorem angular_ge_six (l : ℕ) (hl : 2 ≤ l) :
    6 ≤ (l : ℝ) * (l + 1) := by
  have h : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  nlinarith [sq_nonneg ((l : ℝ) - 2)]

theorem radialV_unimodal {s : Species} {l : ℕ} (hs : s ≠ .polar) (hl : 2 ≤ l) :
    ∃ m, MonotoneOn (fun u => radialV s l (radius u)) (Iic m) ∧
      AntitoneOn (fun u => radialV s l (radius u)) (Ici m) := by
  let a : ℝ := (l : ℝ) * (l + 1)
  let c : ℝ := if s = .scalar then 2 else -6
  have hc : -6 ≤ c := by unfold c; split <;> norm_num
  have hpot : radialV s l = axialPotential a c := by
    cases s with
    | scalar => rfl
    | odd =>
      have hn : Species.odd ≠ .scalar := by decide
      funext r
      simp [radialV, axialPotential, a, c, hn, sub_eq_add_neg, neg_div]
    | polar => exact (hs rfl).elim
  obtain ⟨w, hw, hmono, hanti⟩ := axialPotential_unimodal (angular_ge_six l hl) hc
  have hlr (u : ℝ) (hu : u ≤ tortoise w) : radius u ≤ w := by
    rw [← radius_tortoise hw]
    exact strictMono_radius.monotone hu
  have hrr (u : ℝ) (hu : tortoise w ≤ u) : w ≤ radius u := by
    rw [← radius_tortoise hw]
    exact strictMono_radius.monotone hu
  refine ⟨tortoise w, ?_, ?_⟩
  · intro u hu v hv huv
    rw [hpot]
    exact hmono ⟨radius_gt u, hlr u hu⟩ ⟨radius_gt v, hlr v hv⟩ (strictMono_radius.monotone huv)
  · intro u hu v hv huv
    rw [hpot]
    exact hanti (hrr u hu) (hrr v hv) (strictMono_radius.monotone huv)

theorem radialV_core {s : Species} {l : ℕ} (hs : s ≠ .polar) (hl : 2 ≤ l)
    {u : ℝ} (hu : u ∈ Icc (tortoise 3) (tortoise 4)) :
    (l : ℝ) ^ 2 / 72 ≤ radialV s l (radius u) := by
  let a : ℝ := (l : ℝ) * (l + 1)
  have hr₁ : 3 ≤ radius u := by
    rw [← radius_tortoise (by norm_num : (2 : ℝ) < 3)]
    exact strictMono_radius.monotone hu.1
  have hr₂ : radius u ≤ 4 := by
    rw [← radius_tortoise (by norm_num : (2 : ℝ) < 4)]
    exact strictMono_radius.monotone hu.2
  have ha : (l : ℝ) ^ 2 / 72 ≤ a / 72 := by
    have h : 0 ≤ (l : ℝ) := by positivity
    dsimp only [a]
    nlinarith
  refine ha.trans ?_
  cases s with
  | scalar => exact axialPotential_core (angular_ge_six l hl) (c := 2) (by norm_num) hr₁ hr₂
  | odd =>
    have hh := axialPotential_core (angular_ge_six l hl) (c := -6) (by norm_num) hr₁ hr₂
    simpa [axialPotential, radialV, a, sub_eq_add_neg, neg_div] using hh
  | polar => exact (hs rfl).elim

theorem tortoise_core_length : 1 ≤ tortoise 4 - tortoise 3 := by
  have h := Real.log_nonpos (x := (3 : ℝ) / 2 - 1) (by norm_num) (by norm_num)
  unfold tortoise
  rw [show (4 : ℝ)/2 - 1 = 1 by norm_num, Real.log_one]
  linarith

/-- The core used for the certified high-angular-momentum tail. -/
theorem radialV_high_core {s : Species} {l : ℕ} (hs : s ≠ .polar) (hl : 18 ≤ l)
    {u : ℝ} (hu : u ∈ Icc (tortoise (5/2)) (tortoise 6)) :
    (l : ℝ)^2 / 54 ≤ radialV s l (radius u) := by
  let r := radius u
  let a : ℝ := (l : ℝ) * (l+1)
  have hr₀ : 0 < r := by dsimp only [r]; linarith [radius_gt u]
  have hr₁ : 5/2 ≤ r := by
    change 5/2 ≤ radius u
    rw [← radius_tortoise (by norm_num : (2 : ℝ) < 5/2)]
    exact strictMono_radius.monotone hu.1
  have hr₂ : r ≤ 6 := by
    change radius u ≤ 6
    rw [← radius_tortoise (by norm_num : (2 : ℝ) < 6)]
    exact strictMono_radius.monotone hu.2
  have hL : 18 ≤ (l : ℝ) := by exact_mod_cast hl
  have hsq : (5/2 : ℝ)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) hr₁ 2
  have hpoly : 0 ≤ (6-r)*(r^2+6*r-18) :=
    mul_nonneg (sub_nonneg.mpr hr₂) (by linarith)
  have hbase : (1 : ℝ)/54 ≤ (1 - 2/r)/r^2 := by
    have heq : (1 - 2/r)/r^2 = (r-2)/r^3 := by field_simp
    rw [heq, le_div_iff₀ (by positivity : 0 < r^3)]
    linarith
  have Vbound {c : ℝ} (hc : -6 ≤ c) : (l : ℝ)^2 / 54 ≤ axialPotential a c r := by
    have hcr : -3 ≤ c / r := (le_div_iff₀ hr₀).mpr (by linarith)
    have hcoeff : (l : ℝ)^2 ≤ a + c / r := by
      dsimp only [a]
      linarith
    have heq : axialPotential a c r = (a+c/r) * ((1-2/r)/r^2) := by
      unfold axialPotential
      field_simp
    rw [heq, div_eq_mul_inv]
    exact mul_le_mul hcoeff (by simpa only [one_div] using hbase) (by norm_num) (by linarith [sq_nonneg (l : ℝ)])
  cases s with
  | scalar => exact Vbound (c := 2) (by norm_num)
  | odd => simpa [axialPotential, radialV, a, r, sub_eq_add_neg, neg_div] using
      Vbound (c := -6) (by norm_num)
  | polar => exact (hs rfl).elim

theorem tortoise_high_core_length : tortoise 6 - tortoise (5/2) = 7/2 + 2*Real.log 8 := by
  have hlog : Real.log 8 = Real.log 2 - Real.log (1/4) := calc
    _ = Real.log (2 / (1/4)) := by norm_num
    _ = _ := Real.log_div (by norm_num) (by norm_num)
  unfold tortoise
  rw [show (6 : ℝ)/2 - 1 = 2 by norm_num, show (5/2 : ℝ)/2 - 1 = 1/4 by norm_num, hlog]
  ring

end QG.Scalar.Barriers
