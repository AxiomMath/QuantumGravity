import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpFixedRows
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

/-! The sharp fixed-row estimate from the actual assignment's narrow transfer. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition ContinuousLinearMap
open QG.Canonical.BindingRanges
open scoped Topology Classical

namespace QG.Scalar.Binding

open private mass_pos projection_add_compl from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p}

private theorem narrow_fixed_cut (u : ℝ) {s t a : ℝ} (h : u < s - a)
    (w : x.H.E)
    (hw : ‖x.J w - x.D.energy.P (Icc (c.mass * (s - a)) (c.mass * (t + a))) (x.J w)‖ ≤ a * ‖w‖) :
    ‖pullOp x.J (x.D.energy.P (Iic (c.mass * u))) w‖ ≤ a * ‖w‖ := by
  let S := Iic (c.mass * u)
  let T := Icc (c.mass * (s - a)) (c.mass * (t + a))
  have hST : S ∩ T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨hS, hT⟩
    exact (not_le_of_gt (mul_lt_mul_of_pos_left h (mass_pos (c := c)))) (hT.1.trans hS)
  have hz : x.D.energy.P S (x.D.energy.P T (x.J w)) = 0 := by
    change (x.D.energy.P S * x.D.energy.P T) (x.J w) = 0
    rw [← x.D.energy.inter _ _ measurableSet_Iic measurableSet_Icc, hST]
    exact (lawZero _ MeasurableSet.empty _).mp measure_empty
  change ‖x.J.symm (x.D.energy.P S (x.J w))‖ ≤ _
  rw [x.J.symm.norm_map, ← sub_zero (x.D.energy.P S (x.J w)), ← hz, ← map_sub]
  exact ((fromSpectral x.D.energy).toEvents.contract measurableSet_Iic _).trans hw

private theorem narrow_cut_adjoint (u : ℝ) :
    (pullOp x.J (x.D.energy.P (Iic (c.mass * u)))).adjoint =
      pullOp x.J (x.D.energy.P (Iic (c.mass * u))) := by
  have h : (x.D.energy.P (Iic (c.mass * u))).adjoint = x.D.energy.P (Iic (c.mass * u)) :=
    x.D.energy.symm _ measurableSet_Iic
  simp only [pullOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul]
  have hu (U : Unitary x.H x.H) : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  simp only [ContinuousLinearMap.star_eq_adjoint, hu, LinearIsometryEquiv.symm_symm, h, mul_assoc]

private theorem narrow_eventually_lower_edge {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ scale k ∧ scale k / 2 ≤ scale k - 8 * (scale k)^(3/4:ℝ) ∧
      ∀ u ≥ (0 : ℝ), (1 + η) * u < scale k → u < scale k - 8 * (scale k)^(3/4:ℝ) - (scale k)⁻¹ := by
  let γ := η / (2 * (1 + η))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγhalf : γ ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + η))).mpr
    linarith
  have hγeq : 1 - 2 * γ = (1 + η)⁻¹ := by dsimp [γ]; field_simp; ring
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (8 / γ)] with k hk hlarge
  let a := scale k
  have ha : 1 ≤ a := one_le_pow₀ hk
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hka : (k : ℝ) ≤ a := by
    simpa only [a, scale, pow_one] using pow_le_pow_right₀ hk (by decide : 1 ≤ (4 : ℕ))
  have h8 : 8 ≤ γ * (k : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hγ).mp hlarge
  have hp : a^(3/4:ℝ) = (k : ℝ)^3 := by
    change (((k : ℝ)^4)^(3/4:ℝ)) = _
    rw [← Real.rpow_natCast_mul hk₀ 4]
    norm_num [Real.rpow_natCast]
  have hLoss : 8 * a^(3/4:ℝ) ≤ γ * a := by
    rw [hp]
    calc
      _ ≤ (γ * (k : ℝ)) * (k : ℝ)^3 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = γ * a := by dsimp [a, scale]; ring
  have hHalf : a / 2 ≤ a - 8 * a^(3/4:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hγhalf (zero_le_one.trans ha)
    linarith only [hh, hLoss]
  have hinv : a⁻¹ ≤ γ * a := by
    have h1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    exact h1.trans ((by norm_num : (1 : ℝ) ≤ 8).trans
      (h8.trans (mul_le_mul_of_nonneg_left hka hγ.le)))
  refine ⟨ha, hHalf, fun u _ hu => ?_⟩
  have hu' : u < (1 - 2 * γ) * a := by
    rw [hγeq, ← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 1 + η), mul_comm]
    exact hu
  linarith only [hu', hLoss, hinv]

/-- The norm bound is uniform in the true cutoff below the fixed row by a
positive multiplicative margin. -/
theorem sharpNarrow_eventually_fixedRow {η : ℝ} (hη : 0 < η) (C : Compression M) :
    ∀ᶠ k : ℕ in atTop, ∀ u ≥ (0 : ℝ), (1 + η) * u < scale k →
      ‖C.fixed k * pullOp x.J (x.D.energy.P (Iic (c.mass * u)))‖ ≤ 2 * (scale k)⁻¹ := by
  have haTop : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have haTop₂ : Tendsto (fun k => 2 * scale k) atTop atTop :=
    haTop.const_mul_atTop (by norm_num)
  filter_upwards [narrow_eventually_lower_edge hη,
    haTop.eventually (M.narrow 1 (by norm_num)),
    haTop₂.eventually (M.narrow 1 (by norm_num))] with k hk hna hnb
  intro u hu huk
  let a := scale k
  let l := a - 8 * a^(3/4:ℝ)
  let A := M.compressed
  let P := C.fixed k
  let Q := pullOp x.J (x.D.energy.P (Iic (c.mass * u)))
  have ha : 0 < a := zero_lt_one.trans_le hk.1
  have hl : l ≤ a := sub_le_self _ (by positivity)
  have hlu : u < l - a⁻¹ := hk.2.2 u hu huk
  have hP : IsStarProjection P := ⟨(C.fixedProjection k).2, (C.fixedProjection k).1⟩
  have hsplit (v : x.H.E) :
      let S := Iic (2 * a)
      let w₁ := A.P S (P v)
      let w₂ := A.P Sᶜ (P v)
      P v = w₁ + w₂ := (projection_add_compl A measurableSet_Iic (P v)).symm
  have hpart (v : x.H.E) {S B : Set ℝ} (hS : MeasurableSet S) (hB : MeasurableSet B)
      (hSB : Icc l (4 * a) ∩ S ⊆ B) :
      M.fixed (A.P S (P v)) = A.P S (P v) ∧
        A.P B (A.P S (P v)) = A.P S (P v) := by
    have hcomm : P (A.P S (P v)) = A.P S (P (P v)) :=
      congrArg (fun T : Op x.H => T (P v)) (C.blockSpectral k S hS).eq
    have hblock : A.P (Icc l (4 * a)) (P v) = P v :=
      congrArg (fun T : Op x.H => T v) (C.blockSpectrum k)
    have he : B ∩ (S ∩ Icc l (4 * a)) = S ∩ Icc l (4 * a) :=
      inter_eq_right.mpr fun z hz => hSB ⟨hz.2, hz.1⟩
    refine ⟨?_, ?_⟩
    · have hpv : P (P v) = P v :=
        congrArg (fun T : Op x.H => T v) (C.fixedProjection k).2
      rw [hpv] at hcomm
      rw [← hcomm]
      exact C.fixesBlock k (A.P S (P v))
    · conv_lhs => rw [← hblock]
      change (A.P B * (A.P S * A.P (Icc l (4 * a)))) (P v) = _
      rw [← A.inter _ _ hS measurableSet_Icc, ← A.inter _ _ hB
        (hS.inter measurableSet_Icc), he, A.inter _ _ hS measurableSet_Icc]
      exact congrArg (A.P S) hblock
  have hcontract (v : x.H.E) {S : Set ℝ} (hS : MeasurableSet S) :
      ‖A.P S (P v)‖ ≤ ‖v‖ :=
    ((fromSpectral A).toEvents.contract hS _).trans (by simpa only [one_mul] using P.le_of_opNorm_le hP.norm_le v)
  have hQP : ‖Q * P‖ ≤ 2 * a⁻¹ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    let S := Iic (2 * a)
    let w₁ := A.P S (P v)
    let w₂ := A.P Sᶜ (P v)
    have hS : MeasurableSet S := measurableSet_Iic
    obtain ⟨h₁, h₁'⟩ := hpart v hS measurableSet_Icc
      (B := Icc l (2 * a)) (fun _ hz => ⟨hz.1.1, hz.2⟩)
    obtain ⟨h₂, h₂'⟩ := hpart v hS.compl measurableSet_Icc
      (B := Icc (2 * a) (4 * a)) (fun _ hz => ⟨le_of_lt (lt_of_not_ge hz.2), hz.1.2⟩)
    have hlo : l ∈ Icc (a/2) (2*a) := ⟨hk.2.1, hl.trans (by linarith only [ha])⟩
    have hmid : 2*a ∈ Icc (a/2) (2*a) := ⟨by linarith only [ha], le_rfl⟩
    have hmid₂ : 2*a ∈ Icc ((2*a)/2) (2*(2*a)) := ⟨by linarith only [ha], by linarith only [ha]⟩
    have hhi : 4*a ∈ Icc ((2*a)/2) (2*(2*a)) := ⟨by linarith only [ha], by linarith only []⟩
    have hia : (2*a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith only [ha])
    have hLower₂ : u < 2*a - (2*a)⁻¹ := by linarith only [hlu, hl, ha, hia]
    have hB₁ : ‖Q w₁‖ ≤ a⁻¹ * ‖w₁‖ := narrow_fixed_cut u hlu w₁ (by
      simpa only [Real.rpow_neg_one] using hna l hlo (2*a) hmid (hl.trans (by linarith only [ha])) w₁ h₁ h₁')
    have hB₂ : ‖Q w₂‖ ≤ (2*a)⁻¹ * ‖w₂‖ := narrow_fixed_cut u hLower₂ w₂ (by
      have h' := hnb (2*a) hmid₂ (4*a) hhi (by linarith only [ha]) w₂ h₂ h₂'
      simpa only [Real.rpow_neg_one] using h')
    change ‖Q (P v)‖ ≤ _
    rw [show P v = w₁ + w₂ from hsplit v, map_add]
    calc
      _ ≤ ‖Q w₁‖ + ‖Q w₂‖ := norm_add_le _ _
      _ ≤ a⁻¹ * ‖v‖ + a⁻¹ * ‖v‖ := add_le_add
        (hB₁.trans (mul_le_mul_of_nonneg_left (hcontract v hS) (inv_nonneg.mpr ha.le)))
        ((hB₂.trans (mul_le_mul_of_nonneg_left (hcontract v hS.compl) (by positivity))).trans
          (mul_le_mul_of_nonneg_right hia (norm_nonneg _)))
      _ = _ := by ring
  change ‖P * Q‖ ≤ _
  have hAdj : (Q * P).adjoint = P * Q := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, show P.adjoint = P from hP.isSelfAdjoint,
      show Q.adjoint = Q from narrow_cut_adjoint u]
  rw [← hAdj, ContinuousLinearMap.adjoint.norm_map]
  exact hQP

end QG.Scalar.Binding
