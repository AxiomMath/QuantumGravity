import QG.Scalar.Measurements.Area.Traces.ModeRadial
import QG.Scalar.Measurements.Area.Traces.RadialAdjointL2

/-! Full-line moments of the vacuum radial degree-lowering operators. -/

noncomputable section

open MeasureTheory Set
open QG.Scalar.Measurements.Area.Cone

namespace QG.Scalar.Measurements.Stations

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private profileKernel profileResolvent profileCayley from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private expDilation_integ from QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
open private lower_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial

set_option autoImplicit false

private theorem stationFlatMoments_dilation {g : ℝ → ℝ} (hg : Continuous g)
    (hgi : Integrable g) {α β : ℝ} (hαβ : 0 < α + β) :
    let F (s r : ℝ) := Real.exp (-α*s) * g (Real.exp (β*s)*r)
    Integrable (fun r => ∫ s, F s r ∂positiveTime) ∧
      (∫ r, ∫ s, F s r ∂positiveTime) = (α+β)⁻¹ * ∫ r, g r := by
  intro F
  have hF : Integrable (Function.uncurry F) (positiveTime.prod volume) :=
    expDilation_integ hg hgi hαβ
  refine ⟨hF.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hF]
  have hLine (s : ℝ) : (∫ r, F s r) = Real.exp (-(α+β)*s) * ∫ r, g r := by
    unfold F
    rw [integral_const_mul, Measure.integral_comp_mul_left g,
      abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg, smul_eq_mul, ← mul_assoc,
      ← Real.exp_add, show -α*s + -(β*s) = -(α+β)*s by ring]
  simp_rw [hLine]
  rw [integral_mul_const]
  change (∫ s in Ioi (0 : ℝ), Real.exp (-(α+β)*s)) * (∫ r, g r) = _
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hαβ), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- A single degree-lowering step multiplies the full-line moment by its
explicit Cayley factor. -/
theorem stationFlatMoments_lower (k n : ℕ) (hk : 0 < k) {f : ℝ → ℝ} (hf : GramData f)
    {B : ℝ} (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, lower k f r * r^n) =
      (1 - 2*(k : ℝ)/((k : ℝ)+(n : ℝ)+1)) * ∫ r : ℝ, f r * r^n := by
  let g (r : ℝ) := f r * r^n
  have hg : Continuous g := hf.continuous.mul (continuous_id.pow n)
  have hgCompact : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := B)) ?_
    intro r hr
    exact ⟨le_of_not_gt fun h => hr (by simp [g,h₀ r h.le]),
      le_of_not_gt fun h => hr (by simp [g,hB r h])⟩
  have hgI : Integrable g := hg.integrable_of_hasCompactSupport hgCompact
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let β : ℝ := (k : ℝ)⁻¹
  let α : ℝ := 1 + (n : ℝ)*β
  have hαβ : 0 < α + β := by
    dsimp [α,β]
    positivity
  have hPoint (r : ℝ) :
      profileResolvent (k : ℝ) f r * r^n =
        ∫ s, Real.exp (-α*s) * g (Real.exp (β*s)*r) ∂positiveTime := by
    rw [profileResolvent, ← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    have hβ : β*s = s/(k : ℝ) := by simp [β,div_eq_mul_inv,mul_comm]
    have hExp : Real.exp (-α*s) * Real.exp (β*s)^n = Real.exp (-s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [α]
      ring
    simp only [profileKernel, g, mul_pow]
    rw [← hβ, ← hExp]
    ring
  obtain ⟨hRI,hRE⟩ := stationFlatMoments_dilation hg hgI hαβ
  simp_rw [← hPoint] at hRI hRE
  have hCoef : (α+β)⁻¹ = (k : ℝ)/((k : ℝ)+(n : ℝ)+1) := by
    have hDen : 0 < (k : ℝ)+(n : ℝ)+1 := by positivity
    apply (eq_div_iff hDen.ne').mpr
    have hMul : (α+β)*(k : ℝ) = (k : ℝ)+(n : ℝ)+1 := by
      dsimp [α,β]
      rw [add_mul, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hk'.ne', mul_one]
    rw [← hMul, ← mul_assoc, inv_mul_cancel₀ hαβ.ne', one_mul]
  have hLower (r : ℝ) : lower k f r * r^n = g r - 2*(profileResolvent (k : ℝ) f r * r^n) := by
    unfold lower profileCayley g
    ring
  simp_rw [hLower]
  rw [integral_sub hgI (hRI.const_mul 2), integral_const_mul, hRE, hCoef]
  change _ = (1 - 2*(k : ℝ)/((k : ℝ)+(n : ℝ)+1)) * ∫ r, g r
  ring

private theorem stationFlatMoments_lowerAll_factor (l n : ℕ) {f : ℝ → ℝ} (hf : GramData f)
    {B : ℝ} (hBpos : 0 ≤ B) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, lowerAll l f r * r^n) =
      (∏ k ∈ Finset.range l, (1 - 2*((k+1 : ℕ) : ℝ)/(((k+1 : ℕ) : ℝ)+(n : ℝ)+1))) *
      ∫ r : ℝ, f r * r^n := by
  induction l generalizing f with
  | zero => simp [lowerAll]
  | succ l ih =>
    have hk := Nat.succ_pos l
    obtain ⟨h₀',hB'⟩ := lower_preserves_support (l+1) hk hBpos h₀ hB
    rw [lowerAll, ih (hf.lower (l+1) hk) h₀' hB',
      stationFlatMoments_lower (l+1) n hk hf h₀ hB, Finset.prod_range_succ, mul_assoc]

/-- All monomial moments below the original degree vanish after lowering
to degree zero, over the full Lebesgue measure on the real line. -/
theorem stationFlatMoments_lowerAll (l n : ℕ) (hn : n < l) {f : ℝ → ℝ} (hf : GramData f)
    {B : ℝ} (hBpos : 0 < B) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, lowerAll l f r * r^n) = 0 := by
  rw [stationFlatMoments_lowerAll_factor l n hf hBpos.le h₀ hB]
  have hFactor : (1 - 2*((n+1 : ℕ) : ℝ)/(((n+1 : ℕ) : ℝ)+(n : ℝ)+1)) = 0 := by
    push_cast
    rw [show (n : ℝ) + 1 + (n : ℝ) + 1 = 2*((n : ℝ)+1) by ring,
      div_self (by positivity), sub_self]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) hFactor, zero_mul]

end QG.Scalar.Measurements.Stations
