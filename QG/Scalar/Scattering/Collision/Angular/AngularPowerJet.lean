import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries

/-! Binomial product jets and their angular column and weighted entry bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private integrable_mulSum from QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries

/-- At level `n` this is the product jet of `n+1` angular kernels. -/
def angularPowerJet (J : ℕ → AngularKernel) : ℕ → ℕ → AngularKernel
  | 0, k => J k
  | n+1, k => ∑ l ∈ Finset.range (k+1), (k.choose l : ℂ) • angularMul (J l) (angularPowerJet J n (k-l))

@[simp] theorem angularPowerJet_zero_order (J : ℕ → AngularKernel) (n : ℕ) :
    angularPowerJet J n 0 = angularPower (J 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [angularPowerJet, angularPower, ih]

theorem measurable_angularPowerJet (J : ℕ → AngularKernel) (n k : ℕ)
    (hJ : ∀ l ≤ k, ∀ i j, Measurable (fun z : Angle × Angle => J l z.1 z.2 i j))
    (i j : Hel) : Measurable (fun z : Angle × Angle => angularPowerJet J n k z.1 z.2 i j) := by
  induction n generalizing k i j with
  | zero => exact hJ k le_rfl i j
  | succ n ih =>
    simp only [angularPowerJet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun l hl => measurable_const.mul ?_
    have hlk := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    exact measurable_angularMul (hJ l hlk)
      (fun a b => ih (k-l) (fun p hp => hJ p (hp.trans (Nat.sub_le _ _))) a b) i j

private structure AngularColumnControl (B : AngularKernel) (L : ℝ) : Prop where
  meas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j)
  entry : ∃ R : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ R
  col : ∀ u i j, (∫ v, ‖B v u i j‖ ∂phaseTwo) ≤ L
  weight : ∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖B v u i j‖ ≤ L

private theorem AngularColumnControl.ofEntry {B : AngularKernel} {R L : ℝ}
    (hB : AngularEntryControl B R L L) : AngularColumnControl B L :=
  ⟨hB.meas, ⟨R, hB.entry⟩, hB.col, hB.weight⟩

private theorem AngularColumnControl.mono {B : AngularKernel} {L M : ℝ}
    (hB : AngularColumnControl B L) (hLM : L ≤ M) : AngularColumnControl B M :=
  ⟨hB.meas, hB.entry, fun u i j => (hB.col u i j).trans hLM,
    fun v u i j => (hB.weight v u i j).trans hLM⟩

private theorem AngularColumnControl.zero : AngularColumnControl 0 0 := by
  refine ⟨fun _ _ => measurable_const, ⟨0, by simp⟩, ?_, ?_⟩ <;> simp

private theorem AngularColumnControl.add {B D : AngularKernel} {L M : ℝ}
    (hB : AngularColumnControl B L) (hD : AngularColumnControl D M) : AngularColumnControl (B+D) (L+M) := by
  obtain ⟨R, hR⟩ := hB.entry
  obtain ⟨S, hS⟩ := hD.entry
  have hm (i j : Hel) : Measurable (fun z : Angle × Angle => (B+D) z.1 z.2 i j) :=
    (hB.meas i j).add (hD.meas i j)
  have hs (v u : Angle) (i j : Hel) : ‖(B+D) v u i j‖ ≤ R+S :=
    (norm_add_le _ _).trans (add_le_add (hR v u i j) (hS v u i j))
  refine ⟨hm, ⟨R+S, hs⟩, ?_, ?_⟩
  · intro u i j
    have hBI := integrable_angularSlice_norm hB.meas hR (measurable_id.prodMk measurable_const) i j
      (f := fun v => (v,u))
    have hDI := integrable_angularSlice_norm hD.meas hS (measurable_id.prodMk measurable_const) i j
      (f := fun v => (v,u))
    have hSI := integrable_angularSlice_norm hm hs (measurable_id.prodMk measurable_const) i j
      (f := fun v => (v,u))
    refine (integral_mono hSI (hBI.add hDI) (fun v => norm_add_le _ _)).trans ?_
    change (∫ v, ‖B v u i j‖ + ‖D v u i j‖ ∂phaseTwo) ≤ L+M
    rw [integral_add hBI hDI]
    exact add_le_add (hB.col u i j) (hD.col u i j)
  · intro v u i j
    refine (mul_le_mul_of_nonneg_left (norm_add_le (B v u i j) (D v u i j))
      (angularWeight_bounds v u).1).trans ?_
    rw [mul_add]
    exact add_le_add (hB.weight v u i j) (hD.weight v u i j)

private theorem AngularColumnControl.smul {B : AngularKernel} {L : ℝ}
    (hB : AngularColumnControl B L) (z : ℂ) : AngularColumnControl (z • B) (‖z‖ * L) := by
  obtain ⟨R, hR⟩ := hB.entry
  refine ⟨fun i j => (measurable_const.mul (hB.meas i j)), ⟨‖z‖*R, ?_⟩, ?_, ?_⟩
  · intro v u i j
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hR v u i j) (norm_nonneg _)
  · intro u i j
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB.col u i j) (norm_nonneg _)
  · intro v u i j
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB.weight v u i j) (norm_nonneg _)

private theorem AngularColumnControl.sum {ι : Type*} (s : Finset ι) (F : ι → AngularKernel)
    (L : ι → ℝ) (hF : ∀ d ∈ s, AngularColumnControl (F d) (L d)) :
    AngularColumnControl (∑ d ∈ s, F d) (∑ d ∈ s, L d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using AngularColumnControl.zero
  | insert d s hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd]
    exact (hF d (Finset.mem_insert_self _ _)).add (ih fun l hl => hF l (Finset.mem_insert_of_mem hl))

private theorem AngularColumnControl.binomialSum {k : ℕ} {F : ℕ → AngularKernel} {L : ℝ}
    (hF : ∀ d ≤ k, AngularColumnControl (F d) L) :
    AngularColumnControl (∑ d ∈ Finset.range (k+1), (k.choose d : ℂ) • F d) ((2:ℝ)^k * L) := by
  have hs := AngularColumnControl.sum (Finset.range (k+1))
    (fun d => (k.choose d : ℂ) • F d) (fun d => ‖(k.choose d : ℂ)‖ * L)
    (fun d hd => (hF d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).smul _)
  simpa only [Complex.norm_natCast, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat] using hs

private theorem AngularColumnControl.mul {B D : AngularKernel} {R L M : ℝ}
    (hB : AngularEntryControl B R L L) (hD : AngularColumnControl D M) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    AngularColumnControl (angularMul B D) (36 * L * M) := by
  obtain ⟨S, hS⟩ := hD.entry
  refine ⟨measurable_angularMul hB.meas hD.meas, ⟨_, norm_angularMul_le hB.entry hS⟩, ?_, ?_⟩
  · intro u i j
    have h := angularMul_column_le hB.meas hD.meas hB.entry hS hB.col hD.col hL u i j
    exact h.trans (by nlinarith [mul_nonneg hL hM])
  · intro v u i j
    exact (angularMul_weighted_le hB.meas hD.meas hB.entry hS hB.row hD.col
      hB.weight hD.weight hL hM v u i j).trans_eq (by ring)

private theorem angularColumnControl_sub_mul {B D F G : AngularKernel}
    {RB RD RF RG : ℝ} (hb : ∀ v u i j, ‖B v u i j‖ ≤ RB) (hd : ∀ v u i j, ‖D v u i j‖ ≤ RD)
    (hf : ∀ v u i j, ‖F v u i j‖ ≤ RF) (hg : ∀ v u i j, ‖G v u i j‖ ≤ RG)
    (hB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hF : ∀ i j, Measurable (fun z : Angle × Angle => F z.1 z.2 i j))
    (hG : ∀ i j, Measurable (fun z : Angle × Angle => G z.1 z.2 i j)) :
    angularSub (angularMul B F) (angularMul D G) =
      angularMul (angularSub B D) G + angularMul B (angularSub F G) := by
  funext v u i j
  have ibf := integrable_mulSum hB hF hb hf v u i j
  have idg := integrable_mulSum hD hG hd hg v u i j
  have ibg := integrable_mulSum hB hG hb hg v u i j
  simp only [angularSub, angularMul, Pi.add_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    integral_sub ibf ibg, integral_sub ibg idg]
  ring

private theorem angularColumnControl_powerJet {J : ℕ → AngularKernel} {k : ℕ} {S : ℝ}
    (hS : 0 ≤ S) (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i) R S S) (n : ℕ) :
    ∀ i ≤ k, AngularColumnControl (angularPowerJet J n i) (S * (72 * (2:ℝ)^k * S)^n) := by
  let Q := 72 * (2:ℝ)^k * S
  induction n with
  | zero =>
    intro i hi
    obtain ⟨R, hR⟩ := hJ i hi
    simpa only [angularPowerJet, pow_zero, mul_one] using AngularColumnControl.ofEntry hR
  | succ n ih =>
    intro i hi
    have hM : 0 ≤ S * Q^n := by dsimp [Q]; positivity
    rw [angularPowerJet]
    refine (AngularColumnControl.binomialSum (L := 36*S*(S*Q^n)) fun l hl => ?_).mono ?_
    · obtain ⟨R, hR⟩ := hJ l (hl.trans hi)
      exact AngularColumnControl.mul hR (ih (i-l) ((Nat.sub_le _ _).trans hi)) hS hM
    · change (2:ℝ)^i * (36*S*(S*Q^n)) ≤ S*Q^(n+1)
      have hPow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
      calc
        _ ≤ (2:ℝ)^k * (36*S*(S*Q^n)) := mul_le_mul_of_nonneg_right hPow (by positivity)
        _ ≤ (2:ℝ)^k * (72*S*(S*Q^n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hS) hM) (by positivity)
        _ = _ := by rw [pow_succ]; dsimp [Q]; ring

private theorem angularSub_powerJet_succ (J K : ℕ → AngularKernel) (n i : ℕ) :
    angularSub (angularPowerJet J (n+1) i) (angularPowerJet K (n+1) i) =
      ∑ l ∈ Finset.range (i+1), (i.choose l : ℂ) • angularSub
        (angularMul (J l) (angularPowerJet J n (i-l)))
        (angularMul (K l) (angularPowerJet K n (i-l))) := by
  funext v u a b
  simp only [angularPowerJet, angularSub, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, mul_sub]

private theorem angularColumnControl_powerJet_sub {J K : ℕ → AngularKernel} {k : ℕ} {S D : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i) R S S)
    (hK : ∀ i ≤ k, ∃ R, AngularEntryControl (K i) R S S)
    (hSub : ∀ i ≤ k, ∃ R, AngularEntryControl (angularSub (J i) (K i)) R D D) (n : ℕ) :
    ∀ i ≤ k, AngularColumnControl (angularSub (angularPowerJet J n i) (angularPowerJet K n i))
      (D * (72 * (2:ℝ)^k * S)^n) := by
  let Q := 72 * (2:ℝ)^k * S
  induction n with
  | zero =>
    intro i hi
    obtain ⟨R, hR⟩ := hSub i hi
    simpa only [angularPowerJet, pow_zero, mul_one] using AngularColumnControl.ofEntry hR
  | succ n ih =>
    intro i hi
    rw [angularSub_powerJet_succ]
    refine (AngularColumnControl.binomialSum (L := 36*D*(S*Q^n) + 36*S*(D*Q^n)) fun l hl => ?_).mono ?_
    · have hlk := hl.trans hi
      have hik : i-l ≤ k := (Nat.sub_le _ _).trans hi
      obtain ⟨R, hB⟩ := hJ l hlk
      obtain ⟨T, hC⟩ := hK l hlk
      obtain ⟨U, hE⟩ := hSub l hlk
      have hP := angularColumnControl_powerJet hS hJ n (i-l) hik
      have hQ := angularColumnControl_powerJet hS hK n (i-l) hik
      obtain ⟨RP, hRP⟩ := hP.entry
      obtain ⟨RQ, hRQ⟩ := hQ.entry
      rw [angularColumnControl_sub_mul hB.entry hC.entry hRP hRQ hB.meas hC.meas hP.meas hQ.meas]
      exact (AngularColumnControl.mul hE hQ hD (by positivity)).add
        (AngularColumnControl.mul hB (ih _ hik) hS (by positivity))
    · change (2:ℝ)^i * (36*D*(S*Q^n) + 36*S*(D*Q^n)) ≤ D*Q^(n+1)
      have hPow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
      calc
        _ ≤ (2:ℝ)^k * (36*D*(S*Q^n) + 36*S*(D*Q^n)) := by
          apply mul_le_mul_of_nonneg_right hPow
          dsimp [Q]
          positivity
        _ = _ := by rw [pow_succ]; dsimp [Q]; ring

/-- Common column and angular weighted entry bounds through order `k`. -/
theorem angularPowerJet_control {J : ℕ → AngularKernel} {k : ℕ} {S : ℝ}
    (hS : 0 ≤ S) (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i) R S S) (n : ℕ) :
    (∀ u i j, (∫ v, ‖angularPowerJet J n k v u i j‖ ∂phaseTwo) ≤ S * (72 * (2:ℝ)^k * S)^n) ∧
    (∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖angularPowerJet J n k v u i j‖ ≤
      S * (72 * (2:ℝ)^k * S)^n) := by
  have h := angularColumnControl_powerJet hS hJ n k le_rfl
  exact ⟨h.col, h.weight⟩

/-- The same propagation uses the entrywise difference budget only once. -/
theorem angularPowerJet_sub_control {J K : ℕ → AngularKernel} {k : ℕ} {S D : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hJ : ∀ i ≤ k, ∃ R, AngularEntryControl (J i) R S S)
    (hK : ∀ i ≤ k, ∃ R, AngularEntryControl (K i) R S S)
    (hSub : ∀ i ≤ k, ∃ R, AngularEntryControl (angularSub (J i) (K i)) R D D) (n : ℕ) :
    let E := angularSub (angularPowerJet J n k) (angularPowerJet K n k)
    (∀ u i j, (∫ v, ‖E v u i j‖ ∂phaseTwo) ≤ D * (72 * (2:ℝ)^k * S)^n) ∧
    (∀ v u i j, (1 - ⟪v.val,u.val⟫_ℝ) * ‖E v u i j‖ ≤ D * (72 * (2:ℝ)^k * S)^n) := by
  have h := angularColumnControl_powerJet_sub hS hD hJ hK hSub n k le_rfl
  exact ⟨h.col, h.weight⟩

end QG.Scalar.Scattering
