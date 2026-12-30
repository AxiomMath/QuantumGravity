import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform compact-band estimate for the mass coordinate of the main-list drift. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic.MainMassDrift

open private cavityFrequency cavityTransmission cavityFrequency_pos cavityTransmission_bounds
  from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace

private theorem pow_card_exp_le {N : ℕ} {D B P : ℝ}
    (hD : 0 ≤ D) (hDB : D ≤ B) (hB : 1 ≤ B) (h : N * Real.log B ≤ P) :
    D ^ N ≤ Real.exp P := by
  calc
    _ ≤ B ^ N := pow_le_pow_left₀ hD hDB _
    _ = Real.exp (N * Real.log B) := by
      rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hB)]
    _ ≤ _ := Real.exp_le_exp.mpr h

private theorem curvature_factor_bound {xlo xhi dmin dmax : ℝ}
    (hdmin : 0 < dmin) (hlo : dmin ≤ xlo) (hhi : xhi ≤ dmax) :
    Real.exp xhi * (Real.exp xhi + 1) * Real.exp xhi / (Real.exp xlo - 1) ^ 3 ≤
      Real.exp dmax * (Real.exp dmax + 1) * Real.exp dmax / (Real.exp dmin - 1) ^ 3 := by
  have he := Real.exp_le_exp.mpr hhi
  have hb : 0 < Real.exp dmin - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hdmin)
  have hb' := sub_le_sub_right (Real.exp_le_exp.mpr hlo) 1
  refine div_le_div₀ (by positivity) ?_ (pow_pos hb _) (pow_le_pow_left₀ hb.le hb' _)
  exact mul_le_mul (mul_le_mul he (add_le_add_left he 1) (by positivity) (Real.exp_pos _).le)
    he (Real.exp_pos _).le (by positivity)

/-- On fixed positive main-design bands the literal expected debit error is uniformly
(O(L/M^2)). The mass-coordinate (O(L^3/M^2)) follows on the same range. The parameters
bound the rate, lower band and mass fraction away from zero and bound the upper band and
line count above. -/
theorem main_actualMean_productMean_uniform
    (ρ a x₀ H K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m →
      |actualMean g m s.2.1 - productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m)| ≤
        C * length₂ s / s.2.1 ^ 2 := by
  let rmax := 4 * Real.pi
  let N := K * (H / (2 * Real.pi) + 1) + 2
  let σ := ρ * x₀ ^ 2 / 40
  let xlo := ρ * x₀ * a
  let xhi := 6 * rmax * H
  let b := Real.exp xlo - 1
  let B := max 2 (1 - Real.exp (-xlo))⁻¹
  let A := N * Real.log B + 1
  let D := Real.exp xhi * (Real.exp xhi + 1) * Real.exp xhi / b ^ 3
  let P := N * H / b
  let U := 4 / (ρ * x₀)
  have hσ : 0 < σ := by unfold σ; positivity
  have hxlo : 0 < xlo := by unfold xlo; positivity
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr hxlo)
  have hN : 0 ≤ N := by unfold N; positivity
  have hB₂ : (2 : ℝ) ≤ B := le_max_left _ _
  have hB₁ : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 2).trans hB₂
  have hlogB := Real.log_nonneg hB₁
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hrmax : 0 < rmax := by unfold rmax; positivity
  let C := 16 + U + 2 * rmax * (N * H ^ 3 * D) + 2 * (2 + P)
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hAtop := Real.tendsto_exp_div_pow_atTop 1
  have hlarge := (Real.tendsto_log_atTop.eventually
    ((tendsto_atTop.1 hAtop (A / σ)).and (eventually_ge_atTop (1 : ℝ)))).and
    (eventually_ge_atTop (1 : ℝ))
  have hsmallExp : ∀ᶠ z : ℝ in atTop, z ^ (2 : ℕ) * Real.exp (-z) < σ ^ 2 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually (gt_mem_nhds (sq_pos_of_pos hσ))
  have hsqtop : Tendsto (fun M : ℝ => σ * M ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hσ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlarge.and (hsqtop.eventually hsmallExp))
  refine ⟨M₀, fun {s} hs d hrate hlo hmass hhi hcard {F} g m hm => ?_⟩
  let M := s.2.1
  let L := length₂ s
  let E := IdleLaw.mass s m
  let n := (g.slots.I m).card
  let t := d.rate * E / 4
  let e := Real.exp (-(σ * M ^ 2))
  let lo := d.rate * d.x₀ * d.low
  let hi := 6 * d.rate * d.high
  obtain ⟨⟨⟨hAM, hlog⟩, hM₁⟩, hsmall⟩ := hM₀ M hs
  have hM : 0 < M := zero_lt_one.trans_le hM₁
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ^ 2 = 1) ▸ pow_le_pow_left₀ zero_le_one hlog 2
  have hspace : 0 < spacing s := div_pos (by positivity) (mul_pos hM (zero_lt_one.trans_le hL))
  have hLogM : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM).trans (by linarith)
  have hLM : L ≤ M ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hlog) hLogM 2
  have hAL : A * L ≤ σ * M ^ 2 := by
    have hh := hAM
    change A / σ ≤ Real.exp (Real.log M) / Real.log M ^ 1 at hh
    rw [Real.exp_log hM, pow_one, le_div_iff₀ (zero_lt_one.trans_le hlog)] at hh
    have hAM' : A * Real.log M ≤ σ * M := by
      have h := mul_le_mul_of_nonneg_left hh hσ.le
      rwa [show σ * (A / σ * Real.log M) = A * Real.log M by field_simp] at h
    change A * Real.log M ^ 2 ≤ σ * M ^ 2
    calc
      _ = (A * Real.log M) * Real.log M := by ring
      _ ≤ (σ * M) * M := mul_le_mul hAM' hLogM (zero_le_one.trans hlog) (mul_nonneg hσ.le hM.le)
      _ = _ := by ring
  have he : M ^ 2 * e ≤ 1 / M ^ 2 := by
    change (σ * M ^ 2) ^ 2 * Real.exp (-(σ * M ^ 2)) < σ ^ 2 at hsmall
    have hh : σ ^ 2 * (M ^ 4 * e) < σ ^ 2 * 1 := calc
      _ = (σ * M ^ 2) ^ 2 * Real.exp (-(σ * M ^ 2)) := by unfold e; ring
      _ < σ ^ 2 := hsmall
      _ = _ := by ring
    rw [mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hσ)] at hh
    apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    exact hh.le.trans_eq' (by ring)
  have he' : e ≤ 1 / M ^ 2 := by
    exact (le_mul_of_one_le_left (Real.exp_nonneg _) (by nlinarith [sq_nonneg (M - 1)])).trans he
  have hr : 0 < d.rate := hρ.trans_le hrate
  have hrhi : d.rate ≤ rmax := d.allowed.2.2.2.2.1.2.le
  have hlo' : a ≤ d.low := hlo
  have hlow₀ : 0 < d.low := ha.trans_le hlo
  have hhi₀ : 0 < d.high := hlow₀.trans d.allowed.2.2.1
  have hx₀' : 0 < d.x₀ := hx₀.trans_le hmass
  have hE₁ : x₀ * M ≤ E := (mul_le_mul_of_nonneg_right hmass hM.le).trans hm.1
  have hE : 0 < E := (mul_pos hx₀ hM).trans_le hE₁
  have hEn : E ≤ 2 * M := hm.2
  have hm₀ : 0 < m := by
    by_contra! hz
    change 0 < IdleLaw.mass s m at hE
    rw [Nat.eq_zero_of_le_zero hz, IdleLaw.mass, Nat.cast_zero, zero_mul] at hE
    exact lt_irrefl _ hE
  have hscale : 2 * (σ * M ^ 2) ≤ d.rate * E ^ 2 / 20 := by
    have hsquares := pow_le_pow_left₀ (mul_nonneg hx₀.le hM.le) hE₁ 2
    have hh := mul_le_mul hrate hsquares (sq_nonneg _) hr.le
    unfold σ
    ring_nf at hh ⊢
    linarith only [hh]
  have hloBand : xlo ≤ lo :=
    mul_le_mul (mul_le_mul hrate hmass hx₀.le hr.le) hlo' ha.le (mul_nonneg hr.le hx₀'.le)
  have hhiBand : hi ≤ xhi := by
    unfold hi xhi
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrhi (by norm_num)) hhi hhi₀.le (by positivity)
  have hn : (n : ℝ) ≤ N * L := stationaryList_card_le g.slots hM hL hcard hhi m
  have hnB : n * Real.log B ≤ σ * M ^ 2 := calc
    _ ≤ N * L * Real.log B := mul_le_mul_of_nonneg_right hn hlogB
    _ ≤ A * L := by unfold A; nlinarith only [show 0 ≤ L from zero_le_one.trans hL]
    _ ≤ _ := hAL
  have hpow₂ := pow_card_exp_le (N := n) (D := 2) (by norm_num) hB₂ hB₁ hnB
  have hfloor₀ : 0 < 1 - Real.exp (-lo) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hxlo.trans_le hloBand)))
  have hfloorB : (1 - Real.exp (-lo))⁻¹ ≤ B := by
    refine (inv_anti₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hxlo))) ?_).trans
      (le_max_right _ _)
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hloBand)) _
  have hpowB := pow_card_exp_le (N := n) (inv_nonneg.mpr hfloor₀.le) hfloorB hB₁ hnB
  have hquart : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ e := by
    apply Real.exp_le_exp.mpr
    linarith only [hscale, show 0 ≤ σ * M ^ 2 by positivity]
  have htwenty : Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ n ≤ e := calc
    _ ≤ Real.exp (-(d.rate * E ^ 2 / 20)) * Real.exp (σ * M ^ 2) :=
      mul_le_mul_of_nonneg_left hpow₂ (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hscale])
  have hfloor : Real.exp (-(d.rate - d.rate / 10) * E ^ 2) * (1 - Real.exp (-lo))⁻¹ ^ n ≤ e := calc
    _ ≤ Real.exp (-(d.rate - d.rate / 10) * E ^ 2) * Real.exp (σ * M ^ 2) :=
      mul_le_mul_of_nonneg_left hpowB (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hscale, mul_nonneg hr.le (sq_nonneg E)]
  have htrace : cavityTraceBudget g m d.rate (d.x₀ * d.low) ≤ 4 * e := by
    unfold cavityTraceBudget
    rw [show d.rate * (d.x₀ * d.low) = lo by unfold lo; ring]
    linarith only [hquart, htwenty, hfloor]
  have ht : 0 < t := div_pos (mul_pos hr hE) (by norm_num)
  have hMU : M / t ≤ U := by
    have hbl : ρ * x₀ * M / 4 ≤ t := by
      unfold t
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [mul_assoc]
      exact mul_le_mul hrate hE₁ (mul_nonneg hx₀.le hM.le) hr.le
    unfold U
    rw [div_le_div_iff₀ ht (mul_pos hρ hx₀)]
    nlinarith only [hbl]
  have hTail : capTailBudget g m M ≤ U * e := by
    unfold capTailBudget
    change M / t * Real.exp (-t * E) * (2 : ℝ) ^ n ≤ _
    rw [mul_assoc]
    apply mul_le_mul hMU _ (by positivity) hU
    calc
      _ ≤ Real.exp (-t * E) * Real.exp (σ * M ^ 2) :=
        mul_le_mul_of_nonneg_left hpow₂ (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        unfold t
        nlinarith only [hscale, mul_nonneg hr.le (sq_nonneg E)]
  let c := 2 * d.rate * E
  have hμ : |productMean g m M c| ≤ P * L := by
    have hc : 0 < c := by unfold c; positivity
    have hpos : 0 ≤ productMean g m M c := by
      apply Finset.sum_nonneg
      intro i _
      have hω := cavityFrequency_pos g.slots hspace m i
      have hT := cavityTransmission_bounds g.slots F hspace hm₀ i
      exact mul_nonneg (mul_nonneg hM.le hω.le)
        (div_nonneg hT.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hω))).le)
    rw [abs_of_nonneg hpos]
    calc
      _ ≤ ∑ _i : g.slots.I m, H / b := by
        apply Finset.sum_le_sum
        intro i _
        have hω := cavityFrequency_pos g.slots hspace m i
        have hT := cavityTransmission_bounds g.slots F hspace hm₀ i
        have hi := ((g.slots.bands m i.val).mp i.property).2
        rw [ite_eq_left hm] at hi
        have hb₁ : xlo ≤ c * cavityFrequency g.slots m i := by
          have hx : lo ≤ d.rate * (E * cavityFrequency g.slots m i) := by
            unfold lo
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hi.2.1 hx₀'.le).trans (by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm.1 hω.le)) hr.le
          refine hloBand.trans (hx.trans ?_)
          unfold c
          nlinarith only [mul_nonneg (mul_nonneg hr.le hE.le) hω.le]
        have hden : b ≤ Real.exp (c * cavityFrequency g.slots m i) - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr hb₁) _
        have hh : M * cavityFrequency g.slots m i ≤ H := hi.2.2.trans hhi
        calc
          _ ≤ H * (1 / b) := mul_le_mul hh (div_le_div₀ (by norm_num) hT.2 hb hden)
            (div_nonneg hT.1 (hb.le.trans hden)) hH
          _ = _ := by ring
      _ = n * (H / b) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ P * L := (mul_le_mul_of_nonneg_right hn (div_nonneg hH hb.le)).trans_eq (by unfold P; ring)
  have hcurve : curvatureBudget n M (d.high / M) lo hi * (2 * d.rate) ≤
      (2 * rmax * (N * H ^ 3 * D)) * L / M ^ 2 := by
    have hbnd := curvature_factor_bound hxlo hloBand hhiBand
    have hdl : 0 ≤ Real.exp hi * (Real.exp hi + 1) * Real.exp hi / (Real.exp lo - 1) ^ 3 := by
      have hpos := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hxlo.trans_le hloBand))
      positivity
    unfold curvatureBudget
    calc
      _ ≤ (N * L * M * (H / M) ^ 3 * D) * (2 * rmax) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left hrhi (by norm_num)) (by positivity) (by positivity)
        apply mul_le_mul _ hbnd hdl (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_right hn hM.le)
          (pow_le_pow_left₀ (div_nonneg hhi₀.le hM.le) (div_le_div_of_nonneg_right hhi hM.le) _)
          (by positivity) (by positivity)
      _ = _ := by field_simp
  have hMEx : M * E ≤ 2 * M ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hEn hM.le]
  have htrace' : M * E * (2 * cavityTraceBudget g m d.rate (d.x₀ * d.low)) ≤
      16 * (1 / M ^ 2) := by
    have htrace₀ : 0 ≤ cavityTraceBudget g m d.rate (d.x₀ * d.low) := by
      unfold cavityTraceBudget
      rw [show d.rate * (d.x₀ * d.low) = lo by unfold lo; ring]
      positivity
    calc
      _ ≤ (2 * M ^ 2) * (2 * (4 * e)) := mul_le_mul hMEx
        (mul_le_mul_of_nonneg_left htrace (by norm_num)) (by positivity) (by positivity)
      _ = 16 * (M ^ 2 * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
  have htail' : capTailBudget g m M ≤ U * (1 / M ^ 2) :=
    hTail.trans (mul_le_mul_of_nonneg_left he' hU)
  have hgauss : (M * E + |productMean g m M c|) * (2 * Real.exp (-(d.rate * E ^ 2 / 4))) ≤
      (2 * (2 + P)) * (1 / M ^ 2) := by
    have hcoeff : M * E + |productMean g m M c| ≤ (2 + P) * M ^ 2 := by
      have hh := hμ.trans (mul_le_mul_of_nonneg_left hLM hP)
      linarith only [hMEx, hh]
    calc
      _ ≤ (2 + P) * M ^ 2 * (2 * e) :=
        mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hquart (by norm_num)) (by positivity) (by positivity)
      _ = 2 * (2 + P) * (M ^ 2 * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  refine (main_actualMean_productMean_error g hM (zero_lt_one.trans_le hL) hm).trans ?_
  have hRest : (16 + U + 2 * (2 + P)) * (1 / M ^ 2) ≤
      (16 + U + 2 * (2 + P)) * L / M ^ 2 := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) (sq_nonneg _)
  unfold C
  linarith only [htrace', htail', hcurve, hgauss, hRest,
    show (16 + U + 2 * rmax * (N * H ^ 3 * D) + 2 * (2 + P)) * L / M ^ 2 =
      (16 + U + 2 * (2 + P)) * L / M ^ 2 + (2 * rmax * (N * H ^ 3 * D)) * L / M ^ 2 by ring]

end QG.Scalar.Microscopic.MainMassDrift
