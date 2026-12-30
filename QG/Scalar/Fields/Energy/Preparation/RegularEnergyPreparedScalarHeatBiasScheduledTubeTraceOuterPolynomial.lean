import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeConstraintPrice
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Polynomial bounds for derivatives of the exact positive-radius constraint velocity. -/

noncomputable section

open Filter Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private State Forcing constraintVelocity velocityDomain open_velocityDomain
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeConstraintPrice

set_option maxHeartbeats 1800000

private abbrev Input := Forcing × State

private def valueCap (x : Input) : ℝ := max 1 ‖x‖

private def inverseCap (x : Input) : ℝ := max 1 (max x.1.1⁻¹ x.2.1⁻¹)

private theorem one_le_valueCap (x : Input) : 1 ≤ valueCap x := le_max_left _ _

private theorem one_le_inverseCap (x : Input) : 1 ≤ inverseCap x := le_max_left _ _

/-- Each derivative can add at most one reciprocal power to a scalar term. -/
private def OuterJet (n : ℕ) (f : Input → ℝ) (degree reciprocal : ℕ) : Prop :=
  ContDiffOn ℝ n f velocityDomain ∧ ∃ C ≥ (0 : ℝ), ∀ x ∈ velocityDomain, ∀ k ≤ n,
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * valueCap x ^ degree * inverseCap x ^ (reciprocal + k)

private theorem outerJet_weaken {n : ℕ} {f : Input → ℝ} {d e d' e' : ℕ}
    (hf : OuterJet n f d e) (hd : d ≤ d') (he : e ≤ e') : OuterJet n f d' e' := by
  obtain ⟨hSmooth, C, hC, hBound⟩ := hf
  refine ⟨hSmooth, C, hC, fun x hx k hk => (hBound x hx k hk).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_valueCap x) hd) hC)
    (pow_le_pow_right₀ (one_le_inverseCap x) (Nat.add_le_add_right he k))
    (pow_nonneg (zero_le_one.trans (one_le_inverseCap x)) _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans (one_le_valueCap x)) _))

private theorem outerJet_mul {n : ℕ} {f g : Input → ℝ} {d e d' e' : ℕ}
    (hf : OuterJet n f d e) (hg : OuterJet n g d' e') :
    OuterJet n (fun x => f x * g x) (d + d') (e + e') := by
  obtain ⟨hfs, C, hC, hF⟩ := hf
  obtain ⟨hgs, D, hD, hG⟩ := hg
  refine ⟨hfs.mul hgs, (2 : ℝ) ^ n * C * D, by positivity, ?_⟩
  intro x hx k hk
  let P := valueCap x
  let L := inverseCap x
  have hP : 0 ≤ P := zero_le_one.trans (one_le_valueCap x)
  have hL : 0 ≤ L := zero_le_one.trans (one_le_inverseCap x)
  have h := norm_iteratedFDerivWithin_mul_le hfs hgs open_velocityDomain.uniqueDiffOn hx
    (n := k) (by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ open_velocityDomain hx] at h
  refine h.trans ?_
  change _ ≤ (2 : ℝ) ^ n * C * D * P ^ (d + d') * L ^ (e + e' + k)
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (C * P ^ d * L ^ (e + i)) * (D * P ^ d' * L ^ (e' + (k - i))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hF x hx i (hi'.trans hk)
      · exact hG x hx (k - i) ((Nat.sub_le _ _).trans hk)
    _ = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (C * D * P ^ (d + d') * L ^ (e + e' + k)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [pow_add P, show e + e' + k = (e + i) + (e' + (k - i)) by omega, pow_add L]
      ring
    _ = (2 : ℝ) ^ k * (C * D * P ^ (d + d') * L ^ (e + e' + k)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ n * C * D * P ^ (d + d') * L ^ (e + e' + k) := by
      rw [show (2 : ℝ) ^ n * C * D * P ^ (d + d') * L ^ (e + e' + k) =
        (2 : ℝ) ^ n * (C * D * P ^ (d + d') * L ^ (e + e' + k)) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)

private theorem outerJet_add {n : ℕ} {f g : Input → ℝ} {d e : ℕ}
    (hf : OuterJet n f d e) (hg : OuterJet n g d e) :
    OuterJet n (fun x => f x + g x) d e := by
  obtain ⟨hfs, C, hC, hF⟩ := hf
  obtain ⟨hgs, D, hD, hG⟩ := hg
  refine ⟨hfs.add hgs, C + D, add_nonneg hC hD, fun x hx k hk => ?_⟩
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hx' := open_velocityDomain.mem_nhds hx
  rw [show (fun y => f y + g y) = f + g from rfl,
    iteratedFDeriv_add_apply ((hfs.contDiffAt hx').of_le hk') ((hgs.contDiffAt hx').of_le hk')]
  exact ((norm_add_le _ _).trans (add_le_add (hF x hx k hk) (hG x hx k hk))).trans_eq
    (by simp only [add_mul])

private theorem outerJet_sub {n : ℕ} {f g : Input → ℝ} {d e : ℕ}
    (hf : OuterJet n f d e) (hg : OuterJet n g d e) :
    OuterJet n (fun x => f x - g x) d e := by
  obtain ⟨hfs, C, hC, hF⟩ := hf
  obtain ⟨hgs, D, hD, hG⟩ := hg
  refine ⟨hfs.sub hgs, C + D, add_nonneg hC hD, fun x hx k hk => ?_⟩
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hx' := open_velocityDomain.mem_nhds hx
  rw [show (fun y => f y - g y) = f - g from rfl,
    iteratedFDeriv_sub_apply ((hfs.contDiffAt hx').of_le hk') ((hgs.contDiffAt hx').of_le hk')]
  exact ((norm_sub_le _ _).trans (add_le_add (hF x hx k hk) (hG x hx k hk))).trans_eq
    (by simp only [add_mul])

private theorem outerJet_const (n : ℕ) (c : ℝ) : OuterJet n (fun _ => c) 0 0 := by
  refine ⟨contDiffOn_const, ‖c‖, norm_nonneg _, fun x _ k _ => ?_⟩
  have hL := zero_le_one.trans (one_le_inverseCap x)
  obtain _ | k := k
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
    simpa only [Pi.zero_apply, norm_zero, pow_zero, mul_one] using
      mul_nonneg (norm_nonneg c) (pow_nonneg hL (0 + k.succ))

private theorem outerJet_sum {ι : Type*} {n d e : ℕ} (s : Finset ι) {f : ι → Input → ℝ}
    (hf : ∀ i ∈ s, OuterJet n (f i) d e) :
    OuterJet n (fun x => ∑ i ∈ s, f i x) d e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      outerJet_weaken (outerJet_const n 0) (Nat.zero_le d) (Nat.zero_le e)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using outerJet_add (hf i (Finset.mem_insert_self _ _))
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

private theorem outerJet_linear (n : ℕ) (f : Input →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) :
    OuterJet n f 1 0 := by
  refine ⟨f.contDiff.contDiffOn, 1, zero_le_one, fun x _ k _ => ?_⟩
  have hP := one_le_valueCap x
  have hL := one_le_inverseCap x
  obtain _ | _ | k := k
  · simp only [norm_iteratedFDeriv_zero, pow_one, one_mul, add_zero, pow_zero, mul_one]
    exact ((f.le_of_opNorm_le hf x).trans_eq (one_mul _)).trans (le_max_right _ _)
  · change ‖iteratedFDeriv ℝ 1 f x‖ ≤ _
    simp only [norm_iteratedFDeriv_one, f.fderiv, pow_one, one_mul, zero_add]
    exact hf.trans (one_le_mul_of_one_le_of_one_le hP hL)
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ f = fun _ => f from funext fun _ => f.fderiv,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
    simp only [Pi.zero_apply, norm_zero, pow_one, one_mul]
    exact mul_nonneg (zero_le_one.trans hP) (pow_nonneg (zero_le_one.trans hL) _)

private theorem outerJet_negative_power (n p : ℕ) (f : Input →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1)
    (hPos : ∀ x ∈ velocityDomain, 0 < f x)
    (hInv : ∀ x ∈ velocityDomain, (f x)⁻¹ ≤ inverseCap x) :
    OuterJet n (fun x => f x ^ (-(p : ℤ))) 0 p := by
  let w := fun y : ℝ => y ^ (-(p : ℤ))
  let a (k : ℕ) : ℝ := ‖∏ i ∈ Finset.range k, (-(p : ℝ) - i)‖
  let C := ∑ k ∈ Finset.range (n + 1), a k
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw : ContDiffOn ℝ n w (Ioi 0) := by
    intro y hy
    have hpow : ContDiffAt ℝ n (fun z : ℝ => z ^ p) y := contDiffAt_id.pow p
    have hinv : ContDiffAt ℝ n (fun z : ℝ => z⁻¹) (y ^ p) :=
      contDiffAt_inv ℝ (pow_ne_zero p (show 0 < y from hy).ne')
    rw [show w = (fun z : ℝ => z⁻¹) ∘ (fun z : ℝ => z ^ p) by
      funext z; simp only [w, zpow_neg, zpow_natCast, Function.comp_apply]]
    exact (hinv.comp y hpow).contDiffWithinAt
  have hMaps : MapsTo f velocityDomain (Ioi 0) := hPos
  refine ⟨hw.comp f.contDiff.contDiffOn hMaps, C, hC, ?_⟩
  intro x hx k hk
  have hx' : f x ∈ Ioi 0 := hPos x hx
  have hDomain : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hPre : IsOpen (f ⁻¹' Ioi 0) := hDomain.preimage f.continuous
  change ‖iteratedFDeriv ℝ k (w ∘ f) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen k hPre hx',
    f.iteratedFDerivWithin_comp_right hw hDomain.uniqueDiffOn hPre.uniqueDiffOn hx'
      (by exact_mod_cast hk), iteratedFDerivWithin_of_isOpen k hDomain hx']
  have hProd : (∏ _ : Fin k, ‖f‖) ≤ 1 := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow] using
      pow_le_pow_left₀ (norm_nonneg f) hf k
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hProd).trans ?_)
  have hExp : -(p : ℤ) - (k : ℤ) = -((p + k : ℕ) : ℤ) := by push_cast; ring
  have hInverse₀ := inv_nonneg.mpr (hPos x hx).le
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  change ‖deriv^[k] (fun y : ℝ => y ^ (-(p : ℤ))) (f x)‖ ≤ _
  rw [iter_deriv_zpow, hExp, zpow_neg, zpow_natCast, ← inv_pow, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hInverse₀ _), pow_zero, mul_one]
  simp only [Int.cast_neg, Int.cast_natCast]
  have hkC : a k ≤ C := Finset.single_le_sum (fun i _ => show 0 ≤ a i from norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact mul_le_mul hkC (pow_le_pow_left₀ hInverse₀ (hInv x hx) _) (pow_nonneg hInverse₀ _) hC

private def radiusSlot : Input →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Axis → ℝ))).comp (ContinuousLinearMap.fst ℝ Forcing State)

private def velocitySlot : Input →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (Axis → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Axis → ℝ)))).comp (ContinuousLinearMap.fst ℝ Forcing State)

private def gradientSlot (i : Axis) : Input →L[ℝ] ℝ :=
  (((ContinuousLinearMap.proj i : (Axis → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (Axis → ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Axis → ℝ)))).comp (ContinuousLinearMap.fst ℝ Forcing State)

private def conformalSlot : Input →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ Forcing State)

private def derivativeSlot : Input →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.snd ℝ Forcing State)

private def momentumSlot : Input →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.snd ℝ Forcing State)

private theorem radiusSlot_norm : ‖radiusSlot‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.1.1‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (le_max_left _ _).trans (le_max_left _ _)

private theorem velocitySlot_norm : ‖velocitySlot‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.1.2.1‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem gradientSlot_norm (i : Axis) : ‖gradientSlot i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.1.2.2 i‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (norm_le_pi_norm _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

private theorem conformalSlot_norm : ‖conformalSlot‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.2.1‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (le_max_left _ _).trans (le_max_right _ _)

private theorem derivativeSlot_norm : ‖derivativeSlot‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.2.2.1‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem momentumSlot_norm : ‖momentumSlot‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖x.2.2.2‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem radius_reciprocal_jet (n : ℕ) :
    OuterJet n (fun x => radiusSlot x ^ (-(1 : ℤ))) 0 1 :=
  outerJet_negative_power n 1 radiusSlot radiusSlot_norm (fun _ hx => hx.1)
    (fun _ _ => (le_max_left _ _).trans (le_max_right _ _))

private theorem conformal_reciprocal_jet (n : ℕ) :
    OuterJet n (fun x => conformalSlot x ^ (-(7 : ℤ))) 0 7 :=
  outerJet_negative_power n 7 conformalSlot conformalSlot_norm (fun _ hx => hx.2)
    (fun _ _ => (le_max_right _ _).trans (le_max_right _ _))

private def radialAcceleration (x : Input) : ℝ :=
  -2 * derivativeSlot x * radiusSlot x ^ (-(1 : ℤ)) -
    Real.pi * (∑ i : Axis, gradientSlot i x * gradientSlot i x) * conformalSlot x -
    (Real.pi * (velocitySlot x * velocitySlot x) +
      192 * Real.pi ^ 2 * (momentumSlot x * momentumSlot x)) * conformalSlot x ^ (-(7 : ℤ))

private def angularRate (x : Input) : ℝ :=
  -3 * momentumSlot x * radiusSlot x ^ (-(1 : ℤ)) - velocitySlot x * gradientSlot 0 x * 4⁻¹

private theorem accelerationJet (n : ℕ) : OuterJet n radialAcceleration 3 7 := by
  classical
  have hDrag : OuterJet n (fun x => -2 * derivativeSlot x * radiusSlot x ^ (-(1 : ℤ))) 1 1 :=
    outerJet_mul (outerJet_mul (outerJet_const n (-2)) (outerJet_linear n derivativeSlot derivativeSlot_norm))
      (radius_reciprocal_jet n)
  have hGrad : OuterJet n (fun x => ∑ i : Axis, gradientSlot i x * gradientSlot i x) 2 0 := by
    refine outerJet_sum Finset.univ fun i _ => ?_
    have hi := outerJet_linear n (gradientSlot i) (gradientSlot_norm i)
    exact outerJet_mul hi hi
  have hCoupling :
      OuterJet n (fun x => Real.pi * (∑ i : Axis, gradientSlot i x * gradientSlot i x) * conformalSlot x) 3 0 :=
    outerJet_mul (outerJet_mul (outerJet_const n Real.pi) hGrad)
      (outerJet_linear n conformalSlot conformalSlot_norm)
  have hV := outerJet_linear n velocitySlot velocitySlot_norm
  have hJ := outerJet_linear n momentumSlot momentumSlot_norm
  have hV₀ : OuterJet n (fun x => Real.pi * (velocitySlot x * velocitySlot x)) 2 0 :=
    outerJet_mul (outerJet_const n Real.pi) (outerJet_mul hV hV)
  have hJ₀ : OuterJet n (fun x => 192 * Real.pi ^ 2 * (momentumSlot x * momentumSlot x)) 2 0 :=
    outerJet_mul (outerJet_const n (192 * Real.pi ^ 2)) (outerJet_mul hJ hJ)
  have hMatter : OuterJet n (fun x => (Real.pi * (velocitySlot x * velocitySlot x) +
      192 * Real.pi ^ 2 * (momentumSlot x * momentumSlot x)) * conformalSlot x ^ (-(7 : ℤ))) 2 7 :=
    outerJet_mul (outerJet_add hV₀ hJ₀) (conformal_reciprocal_jet n)
  unfold radialAcceleration
  exact outerJet_sub (outerJet_sub (outerJet_weaken hDrag (by decide) (by decide))
      (outerJet_weaken hCoupling le_rfl (by decide))) (outerJet_weaken hMatter (by decide) le_rfl)

private theorem angularRateJet (n : ℕ) : OuterJet n angularRate 3 7 := by
  have hDrag : OuterJet n (fun x => -3 * momentumSlot x * radiusSlot x ^ (-(1 : ℤ))) 1 1 :=
    outerJet_mul (outerJet_mul (outerJet_const n (-3)) (outerJet_linear n momentumSlot momentumSlot_norm))
      (radius_reciprocal_jet n)
  have hSource : OuterJet n (fun x => velocitySlot x * gradientSlot 0 x * 4⁻¹) 2 0 :=
    outerJet_mul (outerJet_mul (outerJet_linear n velocitySlot velocitySlot_norm)
      (outerJet_linear n (gradientSlot 0) (gradientSlot_norm 0))) (outerJet_const n (4⁻¹))
  unfold angularRate
  exact outerJet_sub (outerJet_weaken hDrag (by decide) (by decide))
    (outerJet_weaken hSource (by decide) (by decide))

private theorem constraintVelocity_slots :
    constraintVelocity = fun x => (derivativeSlot x, radialAcceleration x, angularRate x) := by
  funext x
  simp only [constraintVelocity, radialAcceleration, angularRate, radiusSlot, velocitySlot, gradientSlot,
    conformalSlot, derivativeSlot, momentumSlot, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, zpow_neg, zpow_ofNat, pow_one,
    div_eq_mul_inv, pow_two]

private theorem bound_constraintVelocity (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ velocityDomain, ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k constraintVelocity x‖ ≤ C * valueCap x ^ 3 * inverseCap x ^ (7 + k) := by
  obtain ⟨hDs, C₁, hC₁, hFirst⟩ := outerJet_weaken (d' := 3) (e' := 7)
    (outerJet_linear n derivativeSlot derivativeSlot_norm) (by decide) (by decide)
  obtain ⟨hAs, C₂, _, hSecond⟩ := accelerationJet n
  obtain ⟨hJs, C₃, _, hThird⟩ := angularRateJet n
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, hC₁.trans (le_max_left _ _), fun x hx k hk => ?_⟩
  have hx' := open_velocityDomain.mem_nhds hx
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hda := (hDs.contDiffAt hx').of_le hk'
  have haa := (hAs.contDiffAt hx').of_le hk'
  have hja := (hJs.contDiffAt hx').of_le hk'
  rw [constraintVelocity_slots, iteratedFDeriv_prodMk hda (haa.prodMk hja) le_rfl,
    ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_prodMk haa hja le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  have hP : 0 ≤ valueCap x := zero_le_one.trans (one_le_valueCap x)
  have hL : 0 ≤ inverseCap x := zero_le_one.trans (one_le_inverseCap x)
  have hLift {K : ℝ} (hK : K ≤ C) :
      K * valueCap x ^ 3 * inverseCap x ^ (7 + k) ≤
        C * valueCap x ^ 3 * inverseCap x ^ (7 + k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (pow_nonneg hP _)) (pow_nonneg hL _)
  exact max_le ((hFirst x hx k hk).trans (hLift (le_max_left _ _)))
    (max_le ((hSecond x hx k hk).trans (hLift ((le_max_left _ _).trans (le_max_right _ _))))
      ((hThird x hx k hk).trans (hLift ((le_max_right _ _).trans (le_max_right _ _)))))

/-- At fixed order `n`, the exact positive-radius scalar constraint velocity
costs at most a cubic in the forcing/state norm cap and order `n+7` in the
sum of the reciprocals of the two positive floors. -/
theorem regularHeatScheduledTube_constraint_outer_polynomial (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {M lR lU : ℝ}, 0 < lR → 0 < lU →
      ∀ x : Forcing × State, ‖x‖ ≤ M → lR ≤ x.1.1 → lU ≤ x.2.1 →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k constraintVelocity x‖ ≤
        K * (1 + M) ^ 3 * (1 + lR⁻¹ + lU⁻¹) ^ (n + 7) := by
  obtain ⟨K, hK, hBound⟩ := bound_constraintVelocity n
  refine ⟨K, hK, ?_⟩
  intro M lR lU hR hU x hx hRadius hConformal k hk
  have hM := (norm_nonneg _).trans hx
  have hxD : x ∈ velocityDomain := ⟨hR.trans_le hRadius, hU.trans_le hConformal⟩
  have hValue : valueCap x ≤ 1 + M := max_le (by linarith) (hx.trans (by linarith))
  have hRI := inv_nonneg.mpr hR.le
  have hUI := inv_nonneg.mpr hU.le
  have hInv : inverseCap x ≤ 1 + lR⁻¹ + lU⁻¹ := max_le (by linarith)
    (max_le ((inv_anti₀ hR hRadius).trans (by linarith))
      ((inv_anti₀ hU hConformal).trans (by linarith)))
  have hValue₀ := zero_le_one.trans (one_le_valueCap x)
  have hInv₀ := zero_le_one.trans (one_le_inverseCap x)
  refine (hBound x hxD k hk).trans (mul_le_mul ?_ ?_ (pow_nonneg hInv₀ _) (by positivity))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hValue₀ hValue _) hK
  · exact (pow_le_pow_left₀ hInv₀ hInv _).trans
      (pow_le_pow_right₀ ((one_le_inverseCap x).trans hInv) (by omega))

end QG.Scalar.Fields
