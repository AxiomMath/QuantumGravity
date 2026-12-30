import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerPotentialJets
import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform optical-factor and inverse square-root jets for the original
scalar barrier on the physical crossing window. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Microscopic

open private exteriorWeight exteriorWeight_nonneg exteriorWeight_le_one
  from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerPotentialJets
open private integrable_exteriorFactor from QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential

private theorem rpow_comp_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hpos : ∀ x, (0 : ℝ) < f x) (p : ℝ) :
    deriv (fun x => f x ^ p) = fun x => p * (f x ^ (p - 1) * deriv f x) := by
  funext x
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos x).ne')).comp x
    (hf x).hasDerivAt
  exact (hd.congr_deriv (by ring)).deriv

private theorem rpow_norm_bound (p : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ Icc (1 / 2 : ℝ) 2, ‖y ^ p‖ ≤ A := by
  have hcont : ContinuousOn (fun y : ℝ => y ^ p) (Icc (1 / 2 : ℝ) 2) :=
    fun y hy => (Real.contDiffAt_rpow_const_of_ne
      (n := ∞) (p := p) ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le hy.1).ne').continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨A, (norm_nonneg _).trans (hA 1 (by norm_num)), hA⟩

private theorem rpow_sub_one_bound (p : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ Icc (1 / 2 : ℝ) 2, ‖y ^ p - 1‖ ≤ A * ‖y - 1‖ := by
  obtain ⟨A, hA, hA'⟩ := rpow_norm_bound (p - 1)
  have hd (y : ℝ) (hy : y ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivAt (fun t : ℝ => t ^ p) (p * y ^ (p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le hy.1).ne')
  refine ⟨‖p‖ * A, mul_nonneg (norm_nonneg _) hA, fun y hy => ?_⟩
  have hbd (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
      ‖deriv (fun u : ℝ => u ^ p) t‖ ≤ ‖p‖ * A := by
    rw [(hd t ht).deriv, norm_mul]
    exact mul_le_mul_of_nonneg_left (hA' t ht) (norm_nonneg _)
  simpa only [Real.one_rpow] using
    (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).differentiableAt) hbd (show (1 : ℝ) ∈ Icc (1 / 2) 2 by norm_num) hy

/-- All powers of a smooth family with values in a fixed positive interval
inherit the common weight on every positive derivative. -/
private theorem rpow_jet_bound {ι : Type*} (f : ι → ℝ → ℝ) (w : ℝ → ℝ)
    (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hval : ∀ i x, f i x ∈ Icc (1 / 2 : ℝ) 2)
    (hjet : ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ n, ∀ i x,
      ‖iteratedDeriv k (deriv (f i)) x‖ ≤ A * w x) :
    ∀ n : ℕ, ∀ p : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ n, ∀ i x,
      ‖iteratedDeriv k (fun y => f i y ^ p) x‖ ≤ A * (if k = 0 then 1 else w x) := by
  have hpos (i : ι) (x : ℝ) : 0 < f i x :=
    (show (0 : ℝ) < 1 / 2 by norm_num).trans_le (hval i x).1
  intro n
  induction n with
  | zero =>
    intro p
    obtain ⟨A, hA, hA'⟩ := rpow_norm_bound p
    refine ⟨A, hA, fun k hk i x => ?_⟩
    have hzero : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa [hzero] using hA' (f i x) (hval i x)
  | succ n ih =>
    intro p
    obtain ⟨A, hA, hA'⟩ := ih p
    obtain ⟨B, hB, hB'⟩ := ih (p - 1)
    obtain ⟨D, hD, hD'⟩ := hjet n
    let L : ℝ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B * D
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
    refine ⟨max A (‖p‖ * L), hA.trans (le_max_left _ _), fun k hk i x => ?_⟩
    by_cases hkn : k ≤ n
    · have hweight : 0 ≤ (if k = 0 then 1 else w x) := by split; exacts [zero_le_one, hw₀ x]
      exact (hA' k hkn i x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hweight)
    · have he : k = n + 1 := by omega
      subst k
      have hpow : ContDiffAt ℝ n (fun y => f i y ^ (p - 1)) x :=
        ((hf i).rpow_const_of_ne (fun y => (hpos i y).ne')).contDiffAt.of_le (by exact_mod_cast le_top)
      have hderiv : ContDiffAt ℝ n (deriv (f i)) x := by
        have hd : ContDiff ℝ ((n : ℕ∞) + 1) (f i) :=
          (hf i).of_le (by exact_mod_cast le_top)
        exact hd.deriv'.contDiffAt
      have hdiff := (hf i).differentiable (by simp)
      simp only [Nat.succ_ne_zero, ite_false, iteratedDeriv_succ',
        rpow_comp_deriv hdiff (hpos i), iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hpow hderiv,
        norm_mul]
      calc
        ‖p‖ * ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            iteratedDeriv k (fun y => f i y ^ (p - 1)) x *
            iteratedDeriv (n - k) (deriv (f i)) x‖
          ≤ ‖p‖ * (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * B * D) * w x) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            have hweight : (if k = 0 then (1 : ℝ) else w x) ≤ 1 := by split <;> simp_all
            have hi := (hB' k hk' i x).trans
              (mul_le_of_le_one_right hB hweight)
            have hj := hD' (n - k) (Nat.sub_le n k) i x
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_assoc,
              mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hi hj (norm_nonneg _)
              hB) (Nat.cast_nonneg _)
        _ = (‖p‖ * L) * w x := by rw [← Finset.sum_mul, mul_assoc]
        _ ≤ max A (‖p‖ * L) * w x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hw₀ x)

private def normalizedPotential (l : ℕ) (z x : ℝ) : ℝ :=
  (z ^ 2)⁻¹ * radialPotential (centrifugal l) 2 x

private def opticalRadicand (l : ℕ) (z x : ℝ) : ℝ :=
  1 - normalizedPotential l z x

/-- The optical speed for the original scalar potential. -/
def physicalPartnerOpticalSpeed (l : ℕ) (z x : ℝ) : ℝ :=
  Real.sqrt (1 - radialPotential (centrifugal l) 2 x / z ^ 2)

/-- The reciprocal square root of the physical optical speed. -/
def physicalPartnerOpticalInverseRoot (l : ℕ) (z x : ℝ) : ℝ :=
  physicalPartnerOpticalSpeed l z x ^ (-(1 / 2) : ℝ)

private theorem opticalSpeed_eq (l : ℕ) (z : ℝ) :
    physicalPartnerOpticalSpeed l z = fun x => opticalRadicand l z x ^ (1 / 2 : ℝ) := by
  funext x
  simp [physicalPartnerOpticalSpeed, Real.sqrt_eq_rpow, opticalRadicand, normalizedPotential,
    div_eq_mul_inv, mul_comm]

private theorem opticalInverseRoot_eq (l : ℕ) {z : ℝ}
    (hz : ∀ x, 0 ≤ opticalRadicand l z x) :
    physicalPartnerOpticalInverseRoot l z = fun x => opticalRadicand l z x ^ (-(1 / 4) : ℝ) := by
  funext x
  simp only [physicalPartnerOpticalInverseRoot, opticalSpeed_eq, ← Real.rpow_mul (hz x)]
  norm_num

private def potentialRatio (l : ℕ) (z : ℝ) : ℝ :=
  (1 + (l : ℝ)) ^ 2 / z ^ 2

private theorem normalizedPotential_bound (n : ℕ) :
    ∃ A > (0 : ℝ), ∀ (l : ℕ) (z x : ℝ),
      ‖iteratedDeriv n (normalizedPotential l z) x‖ ≤ A * potentialRatio l z * exteriorWeight x := by
  obtain ⟨A, hA, hb⟩ := physicalPartnerPotentialJet_bound n
  refine ⟨A, hA, fun l z x => ?_⟩
  have hz : 0 ≤ (z ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  unfold normalizedPotential
  rw [iteratedDeriv_const_mul_field, norm_mul, Real.norm_of_nonneg hz]
  calc
    (z ^ 2)⁻¹ * ‖iteratedDeriv n (radialPotential (centrifugal l) 2) x‖
      ≤ (z ^ 2)⁻¹ * (A * (1 + (l : ℝ)) ^ 2 * exteriorWeight x) :=
        mul_le_mul_of_nonneg_left (hb l x) hz
    _ = A * potentialRatio l z * exteriorWeight x := by
      unfold potentialRatio
      rw [div_eq_mul_inv]
      ring

private theorem opticalRadicand_smooth (l : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (opticalRadicand l z) :=
  contDiff_const.sub (contDiff_const.mul (physicalPartnerPotential_smooth l))

private theorem opticalRadicand_deriv_bound {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ (l : ℕ) (z x : ℝ), potentialRatio l z ≤ δ →
      ‖iteratedDeriv k (deriv (opticalRadicand l z)) x‖ ≤ K * exteriorWeight x := by
  choose A hA hA' using normalizedPotential_bound
  let K : ℝ := (∑ k ∈ Finset.range (n + 1), A (k + 1)) * δ
  refine ⟨K, mul_nonneg (Finset.sum_nonneg fun k _ => (hA (k + 1)).le) hδ,
    fun k hk l z x hratio => ?_⟩
  unfold opticalRadicand
  rw [← iteratedDeriv_succ', iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg, norm_neg]
  have hkA : A (k + 1) ≤ ∑ j ∈ Finset.range (n + 1), A (j + 1) :=
    Finset.single_le_sum (fun j _ => (hA (j + 1)).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine (hA' (k + 1) l z x).trans (mul_le_mul_of_nonneg_right ?_ (exteriorWeight_nonneg x))
  exact mul_le_mul hkA hratio (by unfold potentialRatio; positivity)
    (Finset.sum_nonneg fun j _ => (hA (j + 1)).le)

private theorem opticalRadicand_small :
    ∃ δ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ (l : ℕ) (z x : ℝ), potentialRatio l z ≤ δ →
      opticalRadicand l z x ∈ Icc (1 / 2 : ℝ) 2 ∧
        ‖opticalRadicand l z x - 1‖ ≤ B * exteriorWeight x := by
  obtain ⟨A, hA, hb⟩ := normalizedPotential_bound 0
  refine ⟨1 / (2 * A), by positivity, 1 / 2, by norm_num, fun l z x hz => ?_⟩
  have hprod : A * potentialRatio l z ≤ 1 / 2 := by
    calc
      A * potentialRatio l z ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left hz hA.le
      _ = 1 / 2 := by field_simp
  have hpoint : ‖normalizedPotential l z x‖ ≤ (1 / 2) * exteriorWeight x := by
    simpa only [iteratedDeriv_zero] using
      (hb l z x).trans (mul_le_mul_of_nonneg_right hprod (exteriorWeight_nonneg x))
  have hhalf : ‖normalizedPotential l z x‖ ≤ 1 / 2 := hpoint.trans
    (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (exteriorWeight_le_one x) (by norm_num : (0 : ℝ) ≤ 1 / 2)))
  constructor
  · rw [Real.norm_eq_abs, abs_le] at hhalf
    constructor
    · change 1 / 2 ≤ 1 - normalizedPotential l z x
      linarith [hhalf.2]
    · change 1 - normalizedPotential l z x ≤ 2
      linarith [hhalf.1]
  · simpa only [opticalRadicand, sub_sub_cancel_left, norm_neg] using hpoint

private theorem potentialRatio_eventually_small {C δ : ℝ} (hC : 1 < C) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊,
      ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
        potentialRatio l z ≤ δ := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow : Tendsto (fun j => r j ^ (7/40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/40)).comp hr
  filter_upwards [hr.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (9 * C / Real.sqrt δ)] with j hj hj'
  intro l hl z hz
  have hrj : 0 < r j := zero_lt_one.trans_le hj
  have hCp : 0 < C := zero_lt_one.trans hC
  have hsqrt : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hzpos : 0 < z := (div_pos (Real.rpow_pos_of_pos hrj _) hCp).trans hz.1
  have hsmall : 1 ≤ r j ^ (9/8 : ℝ) := Real.one_le_rpow hj (by norm_num)
  have hceil : (⌈r j ^ (9/8 : ℝ)⌉₊ : ℝ) ≤ r j ^ (9/8 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hrj.le _)).le
  have hcast : (l : ℝ) ≤ 4 * (⌈r j ^ (9/8 : ℝ)⌉₊ : ℝ) := by exact_mod_cast hl
  have hdeg : 1 + (l : ℝ) ≤ 9 * r j ^ (9/8 : ℝ) := by linarith
  have hlarge : 9 * C ≤ Real.sqrt δ * r j ^ (7/40 : ℝ) :=
    mul_comm (Real.sqrt δ) _ ▸ (div_le_iff₀ hsqrt).mp hj'
  have hsplit : r j ^ (9/8 : ℝ) * r j ^ (7/40 : ℝ) = r j ^ (13/10 : ℝ) := by
    rw [← Real.rpow_add hrj]
    norm_num
  have hb : 1 + (l : ℝ) ≤ Real.sqrt δ * z := by
    refine hdeg.trans ?_
    calc
      9 * r j ^ (9/8 : ℝ) ≤ Real.sqrt δ * (r j ^ (13/10 : ℝ) / C) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hCp).2
        calc
          9 * r j ^ (9/8 : ℝ) * C = r j ^ (9/8 : ℝ) * (9 * C) := by ring
          _ ≤ r j ^ (9/8 : ℝ) * (Real.sqrt δ * r j ^ (7/40 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hrj.le _)
          _ = Real.sqrt δ * r j ^ (13/10 : ℝ) := by rw [← hsplit]; ring
      _ ≤ Real.sqrt δ * z := mul_le_mul_of_nonneg_left hz.1.le hsqrt.le
  apply (div_le_iff₀ (sq_pos_of_pos hzpos)).2
  calc
    (1 + (l : ℝ)) ^ 2 ≤ (Real.sqrt δ * z) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    _ = δ * z ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]

/-- The order-zero jet is centered at its common limit one. Positive orders
are the ordinary tortoise derivatives. -/
def physicalPartnerOpticalJet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv n f x - if n = 0 then 1 else 0

private theorem opticalRadicand_power_jet_bound {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hsmall : ∀ (l : ℕ) (z x : ℝ), potentialRatio l z ≤ δ →
      opticalRadicand l z x ∈ Icc (1 / 2 : ℝ) 2 ∧
        ‖opticalRadicand l z x - 1‖ ≤ B * exteriorWeight x)
    (n : ℕ) (p : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (z x : ℝ), potentialRatio l z ≤ δ →
      ‖physicalPartnerOpticalJet n (fun y => opticalRadicand l z y ^ p) x‖ ≤ K * exteriorWeight x := by
  cases n with
  | zero =>
    obtain ⟨A, hA, ha⟩ := rpow_sub_one_bound p
    refine ⟨A * B, mul_nonneg hA hB, fun l z x hz => ?_⟩
    have hlo := hsmall l z x hz
    simpa only [physicalPartnerOpticalJet, iteratedDeriv_zero, ↓reduceIte, mul_assoc] using
      (ha _ hlo.1).trans (mul_le_mul_of_nonneg_left hlo.2 hA)
  | succ n =>
    let I := {v : ℕ × ℝ // potentialRatio v.1 v.2 ≤ δ}
    let f (i : I) : ℝ → ℝ := opticalRadicand i.val.1 i.val.2
    have hv (i : I) (x : ℝ) : f i x ∈ Icc (1 / 2 : ℝ) 2 :=
      (hsmall i.val.1 i.val.2 x i.property).1
    have hj (q : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ q, ∀ (i : I) (x : ℝ),
        ‖iteratedDeriv k (deriv (f i)) x‖ ≤ A * exteriorWeight x := by
      obtain ⟨A, hA, h⟩ := opticalRadicand_deriv_bound hδ q
      exact ⟨A, hA, fun k hk i x => h k hk _ _ x i.property⟩
    obtain ⟨K, hK, h⟩ := rpow_jet_bound f exteriorWeight exteriorWeight_nonneg
      exteriorWeight_le_one (fun i => opticalRadicand_smooth _ _) hv hj (n + 1) p
    refine ⟨K, hK, fun l z x hz => ?_⟩
    let i : I := ⟨(l, z), hz⟩
    have hp := h (n + 1) le_rfl i x
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simpa only [physicalPartnerOpticalJet, hne, ite_false, sub_zero] using hp

private theorem exteriorWeight_tendsto_atBot : Tendsto exteriorWeight atBot (𝓝 0) := by
  have hq := tendsto_radius_atBot.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  have hb : Tendsto (fun x => 1 - 2 / radius x) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div tendsto_radius_atBot (by norm_num : (2 : ℝ) ≠ 0) :
        Tendsto _ _ (𝓝 ((2 : ℝ) / 2)))
  change Tendsto (fun x => (1 - 2 / radius x) * (radius x)⁻¹ ^ 2) atBot (𝓝 0)
  simpa only [zero_mul] using hb.mul (hq.pow 2)

private theorem exteriorWeight_tendsto_atTop : Tendsto exteriorWeight atTop (𝓝 0) := by
  have hq : Tendsto (fun x => (radius x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_radius_atTop
  have hb : Tendsto (fun x => 1 - 2 / radius x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_radius_atTop :
        Tendsto (fun x => (2 : ℝ) / radius x) atTop (𝓝 0))
  change Tendsto (fun x => (1 - 2 / radius x) * (radius x)⁻¹ ^ 2) atTop (𝓝 0)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hb.mul (hq.pow 2)

/-- A centered optical jet has a common pointwise and Lebesgue L¹ bound,
with a pointwise majorant decaying at both ends of the tortoise line. -/
structure PhysicalPartnerOpticalJetBounds (C : ℝ) (f : ℝ → ℝ) : Prop where
  weighted : ∀ x, ‖f x‖ ≤ C * ((1 - 2 / radius x) * (radius x)⁻¹ ^ 2)
  sup_norm : ∀ x, ‖f x‖ ≤ C
  integrable : Integrable f
  integral_norm : (∫ x : ℝ, ‖f x‖) ≤ C
  atBot_zero : Tendsto f atBot (𝓝 0)
  atTop_zero : Tendsto f atTop (𝓝 0)

/-- The uncentered jet tends to one at order zero and to zero at positive
orders, at both ends of the tortoise line. -/
theorem PhysicalPartnerOpticalJetBounds.limits {C : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (h : PhysicalPartnerOpticalJetBounds C (physicalPartnerOpticalJet n f)) :
    Tendsto (iteratedDeriv n f) atBot (𝓝 (if n = 0 then 1 else 0)) ∧
      Tendsto (iteratedDeriv n f) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  let a : ℝ := if n = 0 then 1 else 0
  have huncenter (F : Filter ℝ) (ht : Tendsto (physicalPartnerOpticalJet n f) F (𝓝 0)) :
      Tendsto (iteratedDeriv n f) F (𝓝 a) := by
    have he : (fun x => physicalPartnerOpticalJet n f x + a) = iteratedDeriv n f := by
      funext x
      exact sub_add_cancel _ _
    have ht' := ht.add_const a
    rwa [he, zero_add] at ht'
  exact ⟨huncenter _ h.atBot_zero, huncenter _ h.atTop_zero⟩

private theorem opticalJetBounds_of_weight {K T : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hTK : K ≤ T) (hT : K * (∫ x : ℝ, exteriorWeight x) ≤ T) (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ K * exteriorWeight x) : PhysicalPartnerOpticalJetBounds T f := by
  have hdom : Integrable (fun x => K * exteriorWeight x) := integrable_exteriorFactor.const_mul K
  have hi := hdom.mono' hf.aestronglyMeasurable (.of_forall h)
  have hlim (F : Filter ℝ) (hw : Tendsto exteriorWeight F (𝓝 0)) : Tendsto f F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun x => norm_nonneg _) h
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hw
  refine ⟨fun x => (h x).trans (mul_le_mul_of_nonneg_right hTK (exteriorWeight_nonneg x)),
    fun x => (h x).trans ?_, hi, ?_, hlim _ exteriorWeight_tendsto_atBot, hlim _ exteriorWeight_tendsto_atTop⟩
  · exact (mul_le_of_le_one_right hK (exteriorWeight_le_one x)).trans hTK
  · calc
      ∫ x : ℝ, ‖f x‖ ≤ ∫ x : ℝ, K * exteriorWeight x := integral_mono hi.norm hdom h
      _ = K * ∫ x : ℝ, exteriorWeight x := integral_const_mul K _
      _ ≤ T := hT

/-- In the physical crossing window the exact optical speed is bounded
below by one half. Both it and its reciprocal square root are smooth.
For each order their centered jets obey a uniform bound in the fixed
exterior weight, have uniformly bounded Lebesgue L¹ norms, and tend to
zero at both ends. At order zero the uncentered limit is one. -/
theorem physicalPartnerOpticalJets :
    ∃ K : ℕ → ℝ, (∀ n, 0 < K n) ∧ ∀ C > (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊,
        ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
          (∀ x, 1 / 2 ≤ physicalPartnerOpticalSpeed l z x) ∧
          ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z) ∧
          ContDiff ℝ ∞ (physicalPartnerOpticalInverseRoot l z) ∧
          ∀ n : ℕ,
            PhysicalPartnerOpticalJetBounds (K n)
              (physicalPartnerOpticalJet n (physicalPartnerOpticalSpeed l z)) ∧
            PhysicalPartnerOpticalJetBounds (K n)
              (physicalPartnerOpticalJet n (physicalPartnerOpticalInverseRoot l z)) := by
  obtain ⟨δ, hδ, B, hB, hsmall⟩ := opticalRadicand_small
  choose A hA hA' using fun n => opticalRadicand_power_jet_bound hδ.le hB hsmall n (1 / 2)
  choose D hD hD' using fun n => opticalRadicand_power_jet_bound hδ.le hB hsmall n (-(1 / 4))
  let M : ℝ := max 1 (∫ x : ℝ, exteriorWeight x)
  let K : ℕ → ℝ := fun n => (A n + D n + 1) * M
  have hM : 1 ≤ M := le_max_left _ _
  have hMi : (∫ x : ℝ, exteriorWeight x) ≤ M := le_max_right _ _
  have hsum (n : ℕ) : 0 < A n + D n + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (hA n) (hD n)) zero_lt_one
  have hK (n : ℕ) : 0 < K n := mul_pos (hsum n) (zero_lt_one.trans_le hM)
  have hmajor {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (hED : E ≤ A n + D n + 1) :
      E ≤ K n ∧ E * (∫ x : ℝ, exteriorWeight x) ≤ K n := by
    refine ⟨?_, (mul_le_mul_of_nonneg_left hMi hE).trans
      (mul_le_mul_of_nonneg_right hED (zero_le_one.trans hM))⟩
    exact hED.trans (le_mul_of_one_le_right (hsum n).le hM)
  refine ⟨K, hK, fun C hC => ?_⟩
  filter_upwards [potentialRatio_eventually_small hC hδ] with j hj l hl z hz
  have hr := hj l hl z hz
  have hfrac (x : ℝ) : 1 / 2 ≤ opticalRadicand l z x := (hsmall l z x hr).1.1
  have hpos (x : ℝ) : 0 < opticalRadicand l z x :=
    (show (0 : ℝ) < 1 / 2 by norm_num).trans_le (hfrac x)
  have ha : ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z) := by
    rw [opticalSpeed_eq]
    exact (opticalRadicand_smooth l z).rpow_const_of_ne fun x => (hpos x).ne'
  have hb : ContDiff ℝ ∞ (physicalPartnerOpticalInverseRoot l z) := by
    rw [opticalInverseRoot_eq l (fun x => (hpos x).le)]
    exact (opticalRadicand_smooth l z).rpow_const_of_ne fun x => (hpos x).ne'
  refine ⟨fun x => ?_, ha, hb, fun n => ?_⟩
  · change 1 / 2 ≤ Real.sqrt (1 - radialPotential (centrifugal l) 2 x / z ^ 2)
    rw [Real.le_sqrt (by norm_num) (by
      simpa [opticalRadicand, normalizedPotential, div_eq_mul_inv, mul_comm] using (hpos x).le)]
    simpa [opticalRadicand, normalizedPotential, div_eq_mul_inv, mul_comm] using
      ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2).trans (hfrac x))
  · have hAk := hmajor (hA n) (by linarith [hD n])
    have hDk := hmajor (hD n) (by linarith [hA n])
    have hcont {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
        Continuous (physicalPartnerOpticalJet n g) :=
      (hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)).sub continuous_const
    refine ⟨opticalJetBounds_of_weight (hA n) hAk.1 hAk.2 (hcont ha) ?_,
      opticalJetBounds_of_weight (hD n) hDk.1 hDk.2 (hcont hb) ?_⟩
    · rw [opticalSpeed_eq]
      exact fun x => hA' n l z x hr
    · rw [opticalInverseRoot_eq l (fun x => (hpos x).le)]
      exact fun x => hD' n l z x hr

end QG.Scalar.Microscopic
