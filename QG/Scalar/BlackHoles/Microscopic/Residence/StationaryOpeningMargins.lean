import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRoundedCode

/-! Uniform ordinary, crossing, and exterior port margins on the actual
dyadic mass windows. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Topology

namespace QG.Scalar.Microscopic

/-- The ordinary port estimates and the partner exterior margins hold
throughout each large dyad for meshes with the indicated design bounds.
The cutoff depends only on those bounds and the partner window constant. -/
theorem eventually_stationaryOpeningMargins (C H Cp ρ : ℝ) (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hCp : 1 ≤ Cp) (hρ : 0 < ρ) : ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting,
    s.1 = j → r j / 3 ≤ s.2.1 → s.2.1 ≤ 3 * r j → ∀ d : Mesh s,
    d.C ≤ C → d.high ≤ H → ρ ≤ d.rate →
    0 < length₂ s ∧ StationaryPortMargins d ∧
    PartnerCode.cutoff s < bandScale s / Cp ∧
    Cp * bandScale s + spacing s / 2 ≤ threshold s ∧
    d.C * Real.sqrt (length₂ s) ≤ threshold s ∧
    (10/9 : ℝ) * threshold s ≤ 2 * s.2.1 ∧
    ExteriorFallbackMargins d ∧
    3 * (Cp * bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow (p : ℝ) (hp : 0 < p) := (tendsto_rpow_atTop hp).comp hr
  have hlog := hr.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).bound
    (show 0 < 1 / (2 * C) by positivity))
  filter_upwards [hr.eventually_ge_atTop (max 4096 (3 * Real.exp 1)),
    (hpow (1/3) (by norm_num)).eventually_ge_atTop (max (H + 1) (max 2 (2 * (C * Real.log 3 + 1)))),
    (hpow (1/15) (by norm_num)).eventually_ge_atTop (Cp + 1),
    (hpow (1/2) (by norm_num)).eventually_ge_atTop (3 * Cp + 4),
    (hpow (1/10) (by norm_num)).eventually_ge_atTop (2 : ℝ),
    (hpow (9/10) (by norm_num)).eventually_ge_atTop (max 2 (Real.log 2 / ρ)), hlog]
    with j hj hcut hlo hhi hcross hrank hlog s he hR hR' d hd hhigh hrate
  subst j
  simp only [Function.comp_apply] at hcut hlo hhi hcross hrank
  have hr₁ : 1 ≤ r s.1 := by linarith [le_max_left (4096 : ℝ) (3 * Real.exp 1)]
  have hr₀ : 0 < r s.1 := zero_lt_one.trans_le hr₁
  have hM : Real.exp 1 ≤ s.2.1 := by linarith [le_max_right (4096 : ℝ) (3 * Real.exp 1)]
  have hM₀ : 0 < s.2.1 := (Real.exp_pos _).trans_le hM
  have hMs : 1 ≤ Real.log s.2.1 := by simpa using Real.log_le_log (Real.exp_pos 1) hM
  have hR₁ : 1 ≤ s.2.1 := (Real.one_le_exp (by norm_num)).trans hM
  have hL : 0 < length₂ s := by unfold length₂; positivity
  have hSqrt : Real.sqrt (length₂ s) = Real.log s.2.1 := Real.sqrt_sq (by linarith)
  have hsp := (partnerPort_mesh_spacing_margin (le_max_left _ _ |>.trans hj) hR)
  have hsp₁ : spacing s ≤ 1 := by
    have hw : partnerPortDigitScale s ≤ 1 := by
      unfold partnerPortDigitScale
      exact Real.rpow_le_one_of_one_le_of_nonpos hr₁ (by norm_num)
    linarith only [hsp.2,hw]
  let t := PartnerCode.cutoff s
  let u := bandScale s
  let v := threshold s
  have ht : 0 ≤ t := by dsimp [t,PartnerCode.cutoff]; positivity
  have hu : 1 ≤ u := by dsimp [u,bandScale]; exact Real.one_le_rpow hr₁ (by norm_num)
  have htV : t ≤ v := by
    dsimp [t,v,PartnerCode.cutoff,threshold]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
  have hlogSmall : C * Real.log (r s.1) ≤ t / 2 := by
    change ‖Real.log (r s.1)‖ ≤ 1 / (2 * C) * ‖(r s.1) ^ (1/3 : ℝ)‖ at hlog
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr₁), Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ r s.1 ^ (1/3 : ℝ) from ht)] at hlog
    have hC₀ : 0 < C := by linarith
    have hh := mul_le_mul_of_nonneg_left hlog hC₀.le
    change C * Real.log (r s.1) ≤ C * (1 / (2 * C) * t) at hh
    rwa [show C * (1 / (2 * C) * t) = t / 2 by field_simp] at hh
  have hlogUpper : Real.log s.2.1 ≤ Real.log 3 + Real.log (r s.1) := by
    have hl := Real.log_le_log hM₀ hR'
    rwa [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hr₀.ne'] at hl
  have hterminal : d.C * Real.sqrt (length₂ s) + spacing s / 2 ≤ t := by
    have hconst : 2 * (C * Real.log 3 + 1) ≤ t :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hcut)
    rw [hSqrt]
    have hh := mul_le_mul_of_nonneg_left hlogUpper (by linarith : 0 ≤ C)
    have hh' := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ Real.log s.2.1)
    linarith only [hconst,hlogSmall,hh,hh',hsp₁]
  have hm : StationaryPortMargins d := by
    have hCM := d.allowed.2.2.2.2.2.2.1
    refine ⟨?_,?_,hterminal⟩
    · have hh : d.high / s.2.1 ≤ H := (div_le_iff₀ hM₀).mpr
        (hhigh.trans (by nlinarith [mul_nonneg hH (sub_nonneg.mpr hR₁)]))
      linarith only [hh,hsp₁,show H + 1 ≤ t from (le_max_left _ _).trans hcut]
    · have hh : (1/5 : ℝ) / (d.C * Real.sqrt (length₂ s)) ≤ 1/5 := by
        rw [hSqrt]
        apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
        have hg := mul_le_mul (show 1 ≤ d.C from hCM.le) hMs (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ d.C)
        nlinarith only [hg]
      linarith only [hh,hsp₁,show (2 : ℝ) ≤ t from (le_max_left _ _).trans ((le_max_right _ _).trans hcut)]
  have hlo' : t < u / Cp := by
    apply (lt_div_iff₀ (by linarith)).mpr
    have hu' : u = t * r s.1 ^ (1/15 : ℝ) := by
      dsimp [u,t,bandScale,PartnerCode.cutoff]
      rw [← Real.rpow_add hr₀]
      norm_num
    rw [hu']
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le (by linarith : Cp < Cp + 1) hlo)
      (by dsimp [t,PartnerCode.cutoff]; positivity)
  have hv' : v = u * r s.1 ^ (1/2 : ℝ) := by
    dsimp [v,u,threshold,bandScale]
    rw [← Real.rpow_add hr₀]
    norm_num
  have hmarg : 3 * (Cp * u) + (7/2 : ℝ) * spacing s ≤ v := by
    rw [hv']
    have hh := mul_le_mul_of_nonneg_left hhi (by linarith : 0 ≤ u)
    linarith only [hh,hu,hsp₁]
  have hCross : (10/9 : ℝ) * v ≤ 2 * s.2.1 := by
    have he : v * r s.1 ^ (1/10 : ℝ) = r s.1 := by
      dsimp [v,threshold]
      rw [← Real.rpow_add hr₀]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hcross (show 0 ≤ v by dsimp [v,threshold]; positivity)
    rw [he] at hh
    linarith only [hh,hR,show 0 ≤ v by dsimp [v,threshold]; positivity]
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hrank
  refine ⟨hL,hm,hlo',?_,?_,hCross,⟨?_,?_⟩,hmarg⟩
  · nlinarith only [hmarg,hsp.1,mul_nonneg (by linarith : 0 ≤ Cp) (by linarith : 0 ≤ u)]
  · linarith only [hterminal,htV,hsp.1]
  · linarith only [hsp₁,hv2]
  · have hg : Real.log 2 ≤ v * ρ := (div_le_iff₀ hρ).mp ((le_max_right _ _).trans hrank)
    have hs : v ≤ v ^ 2 := by nlinarith only [hv2, mul_nonneg (by linarith : 0 ≤ v - 1) (by linarith : 0 ≤ v)]
    rw [mul_comm v ρ] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left hs hρ.le).trans (mul_le_mul_of_nonneg_right hrate (sq_nonneg _)))

end QG.Scalar.Microscopic
