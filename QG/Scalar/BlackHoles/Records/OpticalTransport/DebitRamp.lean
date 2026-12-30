import QG.Canonical.BlackHoles.Powered

/-! Initial values, derivatives and terminal cancellation of the canonical debit. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH MeasureTheory
open QG.ScalarModel.BH.Driven (Mesh Lw loadTime)
open QG.Canonical.BH.Driven (Debit debit debit₀)

variable {c : Constants} {x : Realized c} {w : QG.ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {d : Mesh} {U : QG.Canonical.BH.GeometryRead B i R}
variable (k : Debit (d := d) U)

private theorem debitFall_continuous : Continuous k.ψ := by
  have hc : Continuous (fun s : ℝ => 1 - k.ψ s) := (k.ramps.1.2.1 0).continuous
  have hone : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have h : Continuous (fun s : ℝ => 1 - (1 - k.ψ s)) := hone.sub hc
  simpa only [sub_sub_cancel] using h

private theorem debitFall_zero {v : ℝ} (hv : 6 ≤ v) : k.ψ v = 0 := by
  linarith [k.ramps.1.2.2.2.2 v hv]

private theorem hasDerivAt_scaled_primitive {g : ℝ → ℝ} (hg : Continuous g) (q s : ℝ) :
    HasDerivAt (fun u => ∫ v in (0 : ℝ)..(u / q), g v) (g (s / q) / q) s := by
  have hprimitive := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 (s / q)) hg.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt
  simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
    hprimitive.comp s ((hasDerivAt_id s).div_const q)

/-- Differentiate both ramp primitives at their respective time scales. -/
theorem debit_hasDerivAt (hR : 0 < R) (s : ℝ) :
    HasDerivAt (debit d k)
      (-deriv U.ret (loadTime R) * k.ψ (s / Lw d R) -
        (debit₀ B d i R + (-deriv U.ret (loadTime R)) * Lw d R *
          (∫ v in Set.Ioi (0 : ℝ), k.ψ v)) * (k.φ (s / R ^ 2) / R ^ 2)) s := by
  let p := -deriv U.ret (loadTime R)
  let b := debit₀ B d i R
  let A := b + p * Lw d R * (∫ v in Set.Ioi (0 : ℝ), k.ψ v)
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hfall := hasDerivAt_scaled_primitive (debitFall_continuous k) (Lw d R) s
  have hreturn := hasDerivAt_scaled_primitive (k.ramps.2.1 0).continuous (R ^ 2) s
  have hscale : p * Lw d R * (k.ψ (s / Lw d R) / Lw d R) =
      p * k.ψ (s / Lw d R) := by
    rw [mul_assoc, mul_div_cancel₀ _ hL.ne']
  have hderiv := ((hfall.const_mul (p * Lw d R)).const_add b).sub (hreturn.const_mul A)
  rw [hscale] at hderiv
  exact hderiv

theorem differentiable_debit (hR : 0 < R) : Differentiable ℝ (debit d k) :=
  fun s => (debit_hasDerivAt k hR s).differentiableAt

theorem debit_zero : debit d k 0 = debit₀ B d i R := by
  simp [debit]

/-- The return ramp vanishes at zero and the fall ramp is initially one. -/
theorem debit_initial_derivative (hR : 0 < R) :
    deriv (debit d k) 0 = -deriv U.ret (loadTime R) := by
  have hψ : k.ψ 0 = 1 := by
    linarith [k.ramps.1.2.2.2.1 0 (by norm_num)]
  have hφ : k.φ 0 = 0 := by
    by_contra h
    have hpos := (k.ramps.2.2.2.2 (subset_closure h)).1
    norm_num at hpos
  rw [(debit_hasDerivAt k hR 0).deriv]
  simp [hψ, hφ]

private theorem debitFall_integral_complete {z : ℝ} (hz : 6 ≤ z) :
    (∫ v in (0 : ℝ)..z, k.ψ v) = ∫ v in Set.Ioi (0 : ℝ), k.ψ v := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_
  intro v hv
  have hvz : z < v :=
    lt_of_not_ge fun hvz => hv.2 ⟨hv.1, hvz⟩
  exact debitFall_zero k (hz.trans hvz.le)

private theorem debitReturn_integral_complete {z : ℝ} (hz : 1 ≤ z) :
    (∫ v in (0 : ℝ)..z, k.φ v) = 1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset, k.ramps.2.2.2.1]
  intro v hv
  obtain ⟨hl, hu⟩ := k.ramps.2.2.2.2 (subset_closure hv)
  exact ⟨by linarith, by linarith⟩

/-- After both scaled ramps have completed, the debit cancels exactly. -/
theorem debit_after_return (hR : 0 < R) (hseparation : 6 * Lw d R ≤ R ^ 2)
    {s : ℝ} (hs : R ^ 2 ≤ s) : debit d k s = 0 := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hfall : 6 ≤ s / Lw d R :=
    (le_div_iff₀ hL).2 (hseparation.trans hs)
  have hreturn : 1 ≤ s / R ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).2 (by simpa only [one_mul] using hs)
  rw [debit, debitFall_integral_complete k hfall, debitReturn_integral_complete k hreturn,
    mul_one, sub_self]

end QG.Scalar.Records
