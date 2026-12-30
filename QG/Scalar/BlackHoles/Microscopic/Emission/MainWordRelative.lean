import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordGaussian
import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh

/-! Uniform relative error for one clipped main-list word. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped BigOperators Classical Topology

namespace QG.Scalar.Microscopic.MainWordRelative

open MainMassReference MainWordTemperature MainWordGaussian
open private thermalParameter from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private shiftedExp_pos thermalParameter_ratio one_sub_thermalParameter_ratio
  main_index_pos spacing_pos binTransmission_mem from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- A common positive floor for a geometric vacuum factor and for an open line's parameter. -/
def binFloor (βlo βhi klo khi τ : ℝ) : ℝ :=
  min (denominatorFloor βlo klo) τ / Real.exp (khi * βhi)

private theorem binFloor_pos {βlo βhi klo khi τ : ℝ} (hβ : 0 < βlo) (hk : 0 < klo)
    (hτ : 0 < τ) : 0 < binFloor βlo βhi klo khi τ := by
  exact div_pos (lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hβ))) hτ)
    (Real.exp_pos _)

private theorem binFloor_le_one {βlo βhi klo khi τ : ℝ}
    (hβ : 0 < βlo) (hβ' : βlo ≤ βhi) (hk : 0 < klo) (hk' : klo ≤ khi) :
    binFloor βlo βhi klo khi τ ≤ 1 := by
  have he := Real.exp_le_exp.mpr (mul_le_mul hk' hβ' hβ.le (hk.le.trans hk'))
  unfold binFloor denominatorFloor
  exact (div_le_iff₀ (Real.exp_pos _)).mpr
    ((min_le_left _ _).trans (by linarith only [he]))

private theorem bin_floor_le {βlo βhi klo khi τ k T β : ℝ} (hβlo : 0 < βlo)
    (hklo : 0 < klo) (hβ : β ∈ Icc βlo βhi) (hk : k ∈ Icc klo khi)
    (hT : T ∈ Icc 0 1) {n : ℕ} (hn : n = 0 ∨ τ ≤ T)
    (hτ : 0 < τ) :
    binFloor βlo βhi klo khi τ ^ (n + 1) ≤
      geometricOccupationWeight (thermalParameter k T β) n := by
  let a := binFloor βlo βhi klo khi τ
  have hβ₀ := hβlo.trans_le hβ.1
  have hk₀ := hklo.trans_le hk.1
  have ha : 0 < a := binFloor_pos hβlo hklo hτ
  have hden := shiftedExp_pos hk₀ (sub_le_self _ hT.1) hβ₀
  have hden' : shiftedExp k (1 - T) β ≤ Real.exp (khi * βhi) := by
    have he := Real.exp_le_exp.mpr (mul_le_mul hk.2 hβ.2 hβ₀.le (hk₀.le.trans hk.2))
    unfold shiftedExp
    linarith only [he, hT.2]
  have hvac : a ≤ 1 - thermalParameter k T β := by
    rw [one_sub_thermalParameter_ratio hk₀ hT.1 hβ₀]
    unfold a binFloor
    apply div_le_div₀ (shiftedExp_pos hk₀ le_rfl hβ₀).le _ hden hden'
    have he := Real.exp_le_exp.mpr (mul_le_mul hk.1 hβ.1 hβlo.le hk₀.le)
    unfold shiftedExp
    exact (min_le_left _ _).trans (sub_le_sub_right he _)
  rw [geometricOccupationWeight, pow_succ']
  rcases hn with rfl | hτT
  · simpa only [pow_zero, mul_one] using hvac
  · have hpar : a ≤ thermalParameter k T β := by
      rw [thermalParameter_ratio hk₀ hT.1 hβ₀]
      exact div_le_div₀ hT.1
        ((min_le_right _ _).trans hτT) hden hden'
    exact mul_le_mul hvac (pow_le_pow_left₀ ha.le hpar _) (pow_nonneg ha.le _) (ha.le.trans hvac)

/-- The linear count of available bins at fixed spectral cutoffs. -/
def binCountCap (khi K : ℝ) : ℝ := K * (khi / (2 * Real.pi) + 1)

/-- The nominal word probability is bounded below by `exp (-B * length₂ s)`. -/
def floorExponent (βlo βhi klo khi K C τ : ℝ) : ℝ :=
  -(binCountCap khi K + C) * Real.log (binFloor βlo βhi klo khi τ)

private theorem floorExponent_nonneg {βlo βhi klo khi K C τ : ℝ} (hβ : 0 < βlo)
    (hβ' : βlo ≤ βhi) (hk : 0 < klo) (hk' : klo ≤ khi) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hτ : 0 < τ) : 0 ≤ floorExponent βlo βhi klo khi K C τ := by
  have hhi := hk.le.trans hk'
  have hbin : 0 ≤ binCountCap khi K := by unfold binCountCap; positivity
  unfold floorExponent
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (add_nonneg hbin hC))
    (Real.log_nonpos (binFloor_pos hβ hk hτ).le (binFloor_le_one hβ hβ' hk hk'))

/-- The nominal probability floor for the original clipped word. A bin with
zero occupation needs no lower transmission bound. -/
theorem mainLikelihood_floor (g : Gates F d) (hM : 0 < s.2.1) (hL : 1 ≤ length₂ s)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} (hα : part α (mainBins d))
    {βlo βhi klo khi K C τ : ℝ} (hβlo : 0 < βlo) (hklo : 0 < klo) (hτ : 0 < τ)
    (hβ : nominalTemperature d m ∈ Icc βlo βhi) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi)
    (hK : (d.list.card : ℝ) ≤ K) (hC : (wordCount d α : ℝ) ≤ C * length₂ s)
    (htrans : ∀ i ∈ mainBins d, α i = 0 ∨ τ ≤ binTransmission s F m i) :
    Real.exp (-(floorExponent βlo βhi klo khi K C τ * length₂ s)) ≤
      mainLikelihood g m α (nominalTemperature d m) := by
  let a := binFloor βlo βhi klo khi τ
  have ha : 0 < a := binFloor_pos hβlo hklo hτ
  have hband := (hlow.trans d.allowed.2.2.1.le).trans hhigh
  have ha₁ : a ≤ 1 := binFloor_le_one hβlo (hβ.1.trans hβ.2) hklo hband
  have hLp := zero_lt_one.trans_le hL
  have hcard := mainBins_card_le d hM hL hhigh hK
  have htotal : (((mainBins d).card + wordCount d α : ℕ) : ℝ) ≤
      (binCountCap khi K + C) * length₂ s := by
    rw [Nat.cast_add, add_mul, binCountCap]
    exact add_le_add hcard hC
  have hword := mainLikelihood_eq_product g hM hLp hm hα (hβlo.trans_le hβ.1)
  rw [hword]
  calc
    _ ≤ a ^ ((mainBins d).card + wordCount d α) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_left htotal (Real.log_nonpos ha.le ha₁)
      unfold floorExponent
      dsimp only [a] at h
      nlinarith only [h]
    _ = ∏ i ∈ mainBins d, a ^ (α i + 1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp only [wordCount, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, add_comm]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => pow_nonneg ha.le _)
      (fun i hi => bin_floor_le hβlo hklo hβ
        (let h := ((mem_mainBins_iff d hM hLp i).mp hi).2
         ⟨hlow.trans h.1, h.2.trans hhigh⟩)
        (binTransmission_mem g hM hLp hm hi) (htrans i hi) hτ)


open private floorBase floorBase_one_le from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh

private def traceSize (ρ δ J B : ℝ) : ℝ :=
  J * (Real.log 2 + Real.log (floorBase ρ δ)) + (B + 2)

private theorem traceSize_pos {ρ δ J B : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hJ : 0 ≤ J) (hB : 0 ≤ B) : 0 < traceSize ρ δ J B := by
  unfold traceSize
  have hlog : 0 ≤ Real.log 2 + Real.log (floorBase ρ δ) := add_nonneg
    (Real.log_nonneg (by norm_num)) (Real.log_nonneg (floorBase_one_le hρ hδ))
  linarith only [hB, mul_nonneg hJ hlog]

private theorem literal_trace_budget (g : Gates F d) {m : ℕ} {ρ δ J B : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hJ : 0 ≤ J) (hrate : ρ ≤ d.rate)
    (hN : ((g.slots.I m).card : ℝ) ≤ J * length₂ s)
    (hscale : traceSize ρ δ J B * length₂ s ≤ ρ * (IdleLaw.mass s m) ^ 2 / 20) :
    cavityTraceBudget g m ρ δ ≤ 4 * Real.exp (-((B + 2) * length₂ s)) := by
  let E := IdleLaw.mass s m
  let L := length₂ s
  let N := (g.slots.I m).card
  let b := floorBase ρ δ
  have hb : 1 ≤ b := floorBase_one_le hρ hδ
  have hb₀ := zero_lt_one.trans_le hb
  have hlogb := Real.log_nonneg hb
  have hlog2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hL : 0 ≤ L := sq_nonneg _
  have hz₁ := mul_nonneg (mul_nonneg hJ hL) hlogb
  have hz₂ := mul_nonneg (mul_nonneg hJ hL) hlog2
  have hmain : (B + 2) * L + (J * L * Real.log 2 + J * L * Real.log b) ≤ ρ * E ^ 2 / 20 := by
    rw [show (B + 2) * L + (J * L * Real.log 2 + J * L * Real.log b) =
      traceSize ρ δ J B * L by unfold traceSize b; ring]
    exact hscale
  have hcommon : ρ * E ^ 2 / 20 ≤ d.rate * E ^ 2 / 20 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrate (sq_nonneg _)) (by norm_num)
  have hwindow : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ Real.exp (-((B + 2) * L)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hmain.trans hcommon, hz₁, hz₂,
      mul_nonneg (hρ.le.trans hrate) (sq_nonneg E)]
  have hdebit : Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ N ≤
      Real.exp (-((B + 2) * L)) := by
    have he : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [he, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hmain.trans hcommon, hz₁, mul_le_mul_of_nonneg_right hN hlog2]
  have hfloor : Real.exp (-(d.rate - ρ / 10) * E ^ 2) * b ^ N ≤
      Real.exp (-((B + 2) * L)) := by
    rw [show b ^ N = Real.exp ((N : ℝ) * Real.log b) by
      rw [Real.exp_nat_mul, Real.exp_log hb₀], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hr : ρ / 20 ≤ d.rate - ρ / 10 := by linarith
    have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg E)
    nlinarith only [hmain, hh, hz₂, mul_le_mul_of_nonneg_right hN hlogb]
  change 2 * Real.exp (-(d.rate * E ^ 2 / 4)) +
    Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ N +
    Real.exp (-(d.rate - ρ / 10) * E ^ 2) * b ^ N ≤ _
  linarith only [hwindow, hdebit, hfloor]

private theorem traceLaw_main (g : Gates F d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hm : main d m) {ρ δ J B : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hJ : 0 ≤ J) (hrate : ρ ≤ d.rate)
    (hN : ((g.slots.I m).card : ℝ) ≤ J * length₂ s)
    (hscale : traceSize ρ δ J B * length₂ s ≤ ρ * (IdleLaw.mass s m) ^ 2 / 20)
    (hmin : ∀ i ∈ g.slots.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    traceLaw g m (4 * Real.exp (-((B + 2) * length₂ s))) := by
  have ht := stationaryCavity_traceLaw g (spacing_pos hM hL) (main_index_pos hM hm)
    (Or.inl hm) hρ hδ hmin
  unfold traceLaw at ht ⊢
  exact ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (literal_trace_budget g hρ hδ hJ hrate hN hscale) (by norm_num)))

/-- Native window radius per unit contact length. -/
def windowCoefficient (rateMax B : ℝ) : ℝ := Real.sqrt (4 * rateMax * (B + 2))

private theorem gaussian_tail_after_floor {L rate rateMax B q : ℝ}
    (hL : 1 ≤ L) (hrate : 0 < rate) (hrate' : rate ≤ rateMax) (hB : 0 ≤ B)
    (hq : Real.exp (-(B * L)) ≤ q) :
    (1 / q + 1) * (2 * Real.exp (-((windowCoefficient rateMax B * L) ^ 2 / (4 * rate)))) ≤
      4 * Real.exp (-2 * L) := by
  have hrateMax := hrate.trans_le hrate'
  have hL₀ := zero_le_one.trans hL
  have hB' : 0 ≤ B + 2 := by linarith only [hB]
  have hq₀ := (Real.exp_pos _).trans_le hq
  have hsquare : windowCoefficient rateMax B ^ 2 = 4 * rateMax * (B + 2) := by
    unfold windowCoefficient
    exact Real.sq_sqrt (by positivity)
  have hrad : (B + 2) * L ≤ (windowCoefficient rateMax B * L) ^ 2 / (4 * rate) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * rate)).mpr
    rw [mul_pow, hsquare]
    have h₁ := mul_le_mul_of_nonneg_right hrate' (show 0 ≤ 4 * (B + 2) * L by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : (2 : ℕ) ≠ 0))
      (show 0 ≤ 4 * rateMax * (B + 2) by positivity)
    linarith only [h₁, h₂]
  have hinv : 1 / q ≤ Real.exp (B * L) := by
    rw [← neg_neg (B * L), Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (by simpa only [neg_neg] using hq)
  have hs : 1 / q + 1 ≤ 2 * Real.exp (B * L) := by
    linarith only [hinv, Real.one_le_exp (mul_nonneg hB hL₀)]
  have ht := Real.exp_le_exp.mpr (neg_le_neg hrad)
  calc
    _ ≤ (2 * Real.exp (B * L)) * (2 * Real.exp (-((B + 2) * L))) := by
      apply mul_le_mul hs (mul_le_mul_of_nonneg_left ht (by norm_num))
      · positivity
      · positivity
    _ = _ := by
      rw [show (2 * Real.exp (B * L)) * (2 * Real.exp (-((B + 2) * L))) =
        4 * (Real.exp (B * L) * Real.exp (-((B + 2) * L))) by ring, ← Real.exp_add]
      congr 2
      ring

private theorem exponential_error_le {M : ℝ} (hM : 0 < M) (hlog : 1 ≤ Real.log M) :
    Real.exp (-2 * (Real.log M) ^ 2) ≤ ((Real.log M) ^ 2) ^ 2 / M ^ 2 := by
  let t := Real.log M
  have ht : 0 ≤ t := zero_le_one.trans hlog
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ hlog (by decide)
  have ht₄ : 1 ≤ (t ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ hlog)
  calc
    _ ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by linarith only [ht₂])
    _ = 1 / M ^ 2 := by
      rw [Real.exp_neg, show 2 * t = t + t by ring, Real.exp_add,
        show Real.exp t = M from Real.exp_log hM, pow_two, one_div]
    _ ≤ _ := div_le_div_of_nonneg_right ht₄ (sq_nonneg _)


private theorem central_error_le {L M rate rateMax w A H : ℝ}
    (hL : 1 ≤ L) (hM : 0 < M) (hscale : L ^ 2 ≤ M) (hr : 0 ≤ rate) (hr' : rate ≤ rateMax)
    (hw : 0 ≤ w) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    relativeQuadratic (A * L) (H * L) (w * L / M) * (2 * rate / M ^ 2) ≤
      (2 * rateMax * Real.exp (A * w) * (H + A ^ 2 / 2)) * (L ^ 2 / M ^ 2) := by
  have hL' := zero_le_one.trans hL
  have he : Real.exp (A * L * (w * L / M)) ≤ Real.exp (A * w) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hM).mpr
    have h := mul_le_mul_of_nonneg_left hscale (mul_nonneg hA hw)
    nlinarith only [h]
  have hcount : H * L + (A * L) ^ 2 / 2 ≤ (H + A ^ 2 / 2) * L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : (2 : ℕ) ≠ 0)) hH
    nlinarith only [h]
  have hrate : 2 * rate / M ^ 2 ≤ 2 * rateMax / M ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) (sq_nonneg _)
  unfold relativeQuadratic
  calc
    _ ≤ Real.exp (A * w) * ((H + A ^ 2 / 2) * L ^ 2) * (2 * rateMax / M ^ 2) := by
      have hinner := mul_le_mul he hcount (by positivity : 0 ≤ H * L + (A * L) ^ 2 / 2)
        (Real.exp_nonneg _)
      exact mul_le_mul hinner hrate (by positivity) (by positivity)
    _ = _ := by ring

private theorem trace_relative_price {B L : ℝ} :
    2 * (4 * Real.exp (-((B + 2) * L))) / Real.exp (-(B * L)) =
      8 * Real.exp (-2 * L) := by
  rw [show 2 * (4 * Real.exp (-((B + 2) * L))) / Real.exp (-(B * L)) =
    8 * (Real.exp (-((B + 2) * L)) / Real.exp (-(B * L))) by ring, ← Real.exp_sub]
  congr 2
  ring

/-- The constant in the order `(length₂ s)^2 / M^2` relative error bound. -/
def relativeConstant (βlo βhi klo khi K C τ rateMax : ℝ) : ℝ :=
  let J := binCountCap khi K
  let A := scoreCap βlo klo khi * (2 * J + C)
  let H := curvatureCap βlo klo khi * (2 * J + C)
  let w := windowCoefficient rateMax (floorExponent βlo βhi klo khi K C τ)
  2 * rateMax * Real.exp (A * w) * (H + A ^ 2 / 2) + 12

/-- Finite-scale one-contact estimate, with independent scale inequalities for the
Gaussian window and the literal trace comparison. -/
private theorem transition_relative_le (g : Gates F d) (hM : 0 < s.2.1) (hlog : 1 ≤ Real.log s.2.1)
    (hLscale : length₂ s ^ 2 ≤ s.2.1)
    {m : ℕ} (hm : main d m) {α : IdleLaw.Word} (hα : part α (mainBins d))
    {βlo βhi klo khi K C τ ρ rateMax δ : ℝ}
    (hβlo : 0 < βlo) (hklo : 0 < klo) (hτ : 0 < τ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hC₀ : 0 ≤ C) (hrate : ρ ≤ d.rate) (hrate' : d.rate ≤ rateMax)
    (hβ : nominalTemperature d m ∈ Icc βlo βhi) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi)
    (hK : (d.list.card : ℝ) ≤ K) (hC : (wordCount d α : ℝ) ≤ C * length₂ s)
    (htrans : ∀ i ∈ mainBins d, α i = 0 ∨ τ ≤ binTransmission s F m i)
    (hwindow : βlo ≤ nominalTemperature d m -
      windowCoefficient rateMax (floorExponent βlo βhi klo khi K C τ) * length₂ s / s.2.1)
    (htraceScale : traceSize ρ δ (binCountCap khi K) (floorExponent βlo βhi klo khi K C τ) *
      length₂ s ≤ ρ * (IdleLaw.mass s m) ^ 2 / 20)
    (hmin : ∀ i ∈ g.slots.I m, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2) :
    |transition g m α / mainLikelihood g m α (nominalTemperature d m) - 1| ≤
      relativeConstant βlo βhi klo khi K C τ rateMax * (length₂ s ^ 2 / s.2.1 ^ 2) := by
  let L := length₂ s
  let M := s.2.1
  let J := binCountCap khi K
  let B := floorExponent βlo βhi klo khi K C τ
  let w := windowCoefficient rateMax B
  let W := w * L
  let A := scoreCap βlo klo khi * (2 * J + C)
  let H := curvatureCap βlo klo khi * (2 * J + C)
  let q := mainLikelihood g m α (nominalTemperature d m)
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hL₀ := zero_le_one.trans hL
  have hK₀ := (Nat.cast_nonneg _).trans hK
  have hband := (hlow.trans d.allowed.2.2.1.le).trans hhigh
  have hhi := hklo.le.trans hband
  have hJ : 0 ≤ J := by unfold J binCountCap; positivity
  have hβband := hβ.1.trans hβ.2
  have hB : 0 ≤ B := floorExponent_nonneg hβlo hβband hklo hband hK₀ hC₀ hτ
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hW : 0 ≤ W := mul_nonneg hw hL₀
  have hA : 0 ≤ A := by
    have hD : 0 < denominatorFloor βlo klo := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hklo hβlo))
    unfold A scoreCap
    positivity
  have hH : 0 ≤ H := by
    have hD : 0 < denominatorFloor βlo klo := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hklo hβlo))
    unfold H curvatureCap
    positivity
  have hq : Real.exp (-(B * L)) ≤ q := mainLikelihood_floor g hM hL hm hα hβlo hklo hτ
    hβ hlow hhigh hK hC htrans
  have hg := gaussianWordMass_relative_le_of_cutoffs g hM hL hm hW hβlo hwindow hklo hlow
    hhigh hK hC ((Real.exp_pos _).trans_le hq)
  change |gaussianWordMass g m α / q - 1| ≤
    relativeQuadratic (scoreCap βlo klo khi * ((2 * J + C) * L))
      (curvatureCap βlo klo khi * ((2 * J + C) * L)) (W / M) * (2 * d.rate / M ^ 2) +
    (1 / q + 1) * (2 * Real.exp (-(W ^ 2 / (4 * d.rate)))) at hg
  rw [← mul_assoc (scoreCap βlo klo khi) (2 * J + C) L,
    ← mul_assoc (curvatureCap βlo klo khi) (2 * J + C) L] at hg
  have he := central_error_le hL hM hLscale (hρ.le.trans hrate) hrate' hw hA hH
  have ht := gaussian_tail_after_floor hL (hρ.trans_le hrate) hrate' hB hq
  have hg' := hg.trans (add_le_add he ht)
  have hn : ((g.slots.I m).card : ℝ) ≤ J * L := by
    rw [← mainBins_eq_allocated g.slots hM (zero_lt_one.trans_le hL) hm]
    exact mainBins_card_le d hM hL hhigh hK
  have htrace := traceLaw_main g hM (zero_lt_one.trans_le hL) hm hρ hδ hJ hrate hn htraceScale hmin
  have h := transition_relative_le_of_trace g (by positivity) htrace (Real.exp_pos _) hq hg'
  rw [trace_relative_price] at h
  have hexp : Real.exp (-2 * L) ≤ L ^ 2 / M ^ 2 := by
    exact exponential_error_le hM hlog
  unfold relativeConstant
  change _ ≤ (2 * rateMax * Real.exp (A * w) * (H + A ^ 2 / 2) + 12) * (L ^ 2 / M ^ 2)
  linarith only [h, hexp]


/-- On fixed compact main bands the exact transition-to-nominal word ratio has a
uniform quadratic contact-length error. The threshold precedes the mesh, the
barrier, the original gates, the incoming source, and the clipped word. -/
theorem transition_relative_uniform_largeMass
    (βlo βhi klo khi K C τ ρ rateMax x₀ : ℝ)
    (hβlo : 0 < βlo) (hβband : βlo ≤ βhi) (hklo : 0 < klo) (hkband : klo ≤ khi)
    (hK₀ : 0 ≤ K) (hC₀ : 0 ≤ C) (hτ : 0 < τ) (hρ : 0 < ρ) (hx : 0 < x₀) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rateMax → klo ≤ d.low → d.high ≤ khi →
      (d.list.card : ℝ) ≤ K → x₀ ≤ d.x₀ → ∀ {F : Barrier} (g : Gates F d)
      {m : ℕ}, main d m → nominalTemperature d m ∈ Icc (2 * βlo) βhi →
      ∀ {α : IdleLaw.Word}, part α (mainBins d) → (wordCount d α : ℝ) ≤ C * length₂ s →
      (∀ i ∈ mainBins d, α i = 0 ∨ τ ≤ binTransmission s F m i) →
        |transition g m α / mainLikelihood g m α (nominalTemperature d m) - 1| ≤
          relativeConstant βlo βhi klo khi K C τ rateMax * (length₂ s ^ 2 / s.2.1 ^ 2) := by
  let J := binCountCap khi K
  let B := floorExponent βlo βhi klo khi K C τ
  let w := windowCoefficient rateMax B
  let δ := min (x₀ * klo) (1 / 20)
  let k := ρ * x₀ ^ 2 / 20
  let D := max 1 (max (w / βlo) (traceSize ρ δ J B / k))
  have hδ : 0 < δ := lt_min (mul_pos hx hklo) (by norm_num)
  have hk : 0 < k := by unfold k; positivity
  have hhi := hklo.le.trans hkband
  have hJ : 0 ≤ J := by unfold J binCountCap; positivity
  have hB := floorExponent_nonneg hβlo hβband hklo hkband hK₀ hC₀ hτ
  have htraceSize := traceSize_pos hρ hδ hJ hB
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlim := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 4) D).and
    (eventually_ge_atTop (10 * Real.pi : ℝ))
  have hlarge := (Real.tendsto_log_atTop.eventually hlim).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hlarge
  refine ⟨M₀, fun {s} hMs d hrate hrate' hlow hhigh hK hx' {F} g {m} hm hβ {α} hα hC htrans => ?_⟩
  let M := s.2.1
  let L := length₂ s
  obtain ⟨⟨hsize, hlogπ⟩, hMone⟩ := hM₀ M hMs
  have hM := zero_lt_one.trans_le hMone
  have hlog : 1 ≤ Real.log M := by linarith only [hlogπ, hπ]
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hL₀ := zero_le_one.trans hL
  have hL₂ : L ≤ L ^ 2 := le_self_pow₀ hL (by decide)
  have hLπ : 10 * Real.pi ≤ L := hlogπ.trans (le_self_pow₀ hlog (by decide))
  have hsize' : D * L ^ 2 ≤ M := by
    change D ≤ Real.exp (Real.log M) / (Real.log M) ^ 4 at hsize
    rw [Real.exp_log hM, le_div_iff₀ (by positivity : 0 < (Real.log M) ^ 4)] at hsize
    change D * ((Real.log M) ^ 2) ^ 2 ≤ M
    rw [← pow_mul]
    exact hsize
  have hLscale : L ^ 2 ≤ M := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) _) (sq_nonneg L)).trans hsize'
  have hwidth : w * L / M ≤ βlo := by
    apply (div_le_iff₀ hM).mpr
    have hD : w / βlo ≤ D := (le_max_left _ (traceSize ρ δ J B / k)).trans (le_max_right 1 _)
    have h := (mul_le_mul_of_nonneg_right hD (sq_nonneg L)).trans hsize'
    have h' : w * L ^ 2 ≤ βlo * M := by
      rw [mul_comm βlo, ← div_le_iff₀ hβlo, mul_div_right_comm]
      exact h
    exact (mul_le_mul_of_nonneg_left hL₂ hw).trans h'
  have hwindow : βlo ≤ nominalTemperature d m - w * L / M := by linarith only [hwidth, hβ.1]
  have htraceScale : traceSize ρ δ J B * L ≤ ρ * (IdleLaw.mass s m) ^ 2 / 20 := by
    have hD : traceSize ρ δ J B / k ≤ D :=
      (le_max_right (w / βlo) _).trans (le_max_right 1 _)
    have h := (mul_le_mul_of_nonneg_right hD (sq_nonneg L)).trans hsize'
    have h' : traceSize ρ δ J B * L ^ 2 ≤ k * M := by
      rw [mul_comm k, ← div_le_iff₀ hk, mul_div_right_comm]
      exact h
    have hMx : x₀ * M ≤ IdleLaw.mass s m :=
      (mul_le_mul_of_nonneg_right hx' hM.le).trans hm.1
    have hM₂ := le_self_pow₀ hMone (by decide : (2 : ℕ) ≠ 0)
    calc
      _ ≤ traceSize ρ δ J B * L ^ 2 := mul_le_mul_of_nonneg_left hL₂ htraceSize.le
      _ ≤ k * M := h'
      _ ≤ k * M ^ 2 := mul_le_mul_of_nonneg_left hM₂ hk.le
      _ = ρ * (x₀ * M) ^ 2 / 20 := by unfold k; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMx _) hρ.le) (by norm_num)
  exact transition_relative_le g hM hlog hLscale hm hα hβlo hklo hτ hρ hδ hC₀ hrate hrate'
    ⟨by linarith only [hβ.1, hβlo], hβ.2⟩ hlow hhigh hK hC htrans hwindow htraceScale
    (stationaryList_scaledFrequency_ge g.slots hM hLπ hlow hx hx')

open QG.Scalar.Barriers

/-- A fixed barrier has a positive transmission floor on a fixed finite set
of modes and a compact positive physical argument interval. -/
theorem compact_transmission_floor (F : Barrier) (modes : Finset ModeIndex)
    {p q : ℝ} (hp : 0 < p) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i ∈ modes, ∀ z ∈ Icc p q, τ ≤ Γ F i.type i.degree z := by
  have hlocal (i : modes) : ∃ C : ℝ, ∀ z ∈ Icc p q, ‖F.A i.val.type i.val.degree z‖ ≤ C := by
    have hc := (F.smooth _ _ i.val.high 0).1.continuousOn
    exact isCompact_Icc.exists_bound_of_continuousOn (hc.mono fun _ hz => hp.trans_le hz.1)
  choose bound hbound using hlocal
  let U := 1 + ∑ i : modes, max (bound i) 0
  have hU : 0 < U := by
    unfold U
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset modes))
      (fun i _ => le_max_right (bound i) (0 : ℝ))
    linarith only [h]
  refine ⟨(U ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hU), ?_⟩
  intro i hi z hz
  let j : modes := ⟨i, hi⟩
  have hbound' : ‖F.A i.type i.degree z‖ ≤ U := (hbound j z hz).trans
    ((le_max_left _ _).trans ((Finset.single_le_sum
      (fun k _ => le_max_right (bound k) (0 : ℝ)) (Finset.mem_univ j)).trans (by unfold U; linarith)))
  have hA : 0 < ‖F.A i.type i.degree z‖ := norm_pos_iff.mpr (A_ne_zero F i.high (hp.trans_le hz.1))
  have hsq := pow_le_pow_left₀ hA.le hbound' 2
  unfold Γ
  rw [norm_inv, inv_pow]
  exact inv_anti₀ (sq_pos_of_pos hA) hsq

/-- The original main mesh supplies its own nominal compact band. On a fixed
finite family of modes of a fixed barrier, it also supplies the positive
transmission floor used in the uniform ratio. -/
theorem transition_relative_fixedModes_largeMass (F : Barrier) (modes : Finset ModeIndex)
    (klo khi K C ρ rateMax x₀ : ℝ)
    (hklo : 0 < klo) (hkband : klo ≤ khi) (hK₀ : 0 ≤ K) (hC₀ : 0 ≤ C)
    (hρ : 0 < ρ) (hrateBand : ρ ≤ rateMax) (hx : 0 < x₀) (hx' : x₀ ≤ 2) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rateMax → klo ≤ d.low → d.high ≤ khi →
      (d.list.card : ℝ) ≤ K → x₀ ≤ d.x₀ → d.list ⊆ modes → ∀ (g : Gates F d)
      {m : ℕ}, main d m → ∀ {α : IdleLaw.Word}, part α (mainBins d) →
      (wordCount d α : ℝ) ≤ C * length₂ s →
        |transition g m α / mainLikelihood g m α (nominalTemperature d m) - 1| ≤
          relativeConstant (ρ * x₀) (4 * rateMax) klo khi K C τ rateMax *
            (length₂ s ^ 2 / s.2.1 ^ 2) := by
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes (q := 2 * khi) (mul_pos hx hklo)
  have hβlo := mul_pos hρ hx
  have hβband : ρ * x₀ ≤ 4 * rateMax := by
    have h := mul_le_mul hrateBand hx' hx.le (hρ.le.trans hrateBand)
    linarith only [h, hρ.le.trans hrateBand]
  obtain ⟨M₀, hM₀⟩ := transition_relative_uniform_largeMass (ρ * x₀) (4 * rateMax)
    klo khi K C τ ρ rateMax x₀ hβlo hβband hklo hkband hK₀ hC₀ hτ hρ hx
  refine ⟨τ, hτ, max M₀ (Real.exp 1), fun {s} hMs d hrate hrate' hlow hhigh hK hxd hmodes g
    {m} hm {α} hα hC => ?_⟩
  let M := s.2.1
  let E := IdleLaw.mass s m
  have hMe := (le_max_right M₀ (Real.exp 1)).trans hMs
  have hM := (Real.exp_pos _).trans_le hMe
  have hlog : 1 ≤ Real.log M := by
    have h := Real.log_le_log (Real.exp_pos 1) hMe
    simpa only [Real.log_exp] using h
  have hL : 0 < length₂ s := zero_lt_one.trans_le (one_le_pow₀ hlog)
  have hE : E / M ∈ Icc x₀ 2 := ⟨(le_div_iff₀ hM).mpr
    ((mul_le_mul_of_nonneg_right hxd hM.le).trans hm.1), (div_le_iff₀ hM).mpr hm.2⟩
  have hβ : nominalTemperature d m ∈ Icc (2 * (ρ * x₀)) (4 * rateMax) := by
    change 2 * (ρ * x₀) ≤ (2 * d.rate * E) / M ∧ (2 * d.rate * E) / M ≤ 4 * rateMax
    rw [mul_div_assoc]
    constructor
    · have h := mul_le_mul hrate hE.1 hx.le (hρ.le.trans hrate)
      linarith only [h]
    · have h := mul_le_mul hrate' hE.2 (hx.le.trans hE.1) (hρ.le.trans hrateBand)
      linarith only [h]
  refine hM₀ ((le_max_left _ _).trans hMs) d hrate hrate' hlow hhigh hK hxd g hm hβ hα hC ?_
  intro i hi
  obtain ⟨hiM, hiBands⟩ := (mem_mainBins_iff d hM hL i).mp hi
  have hki := hlow.trans hiBands.1
  have hki' := hiBands.2.trans hhigh
  have harg : E / M * scaledFrequency s i.2 ∈ Icc (x₀ * klo) (2 * khi) :=
    ⟨mul_le_mul hE.1 hki hklo.le (hx.le.trans hE.1),
      mul_le_mul hE.2 hki' (hklo.le.trans hki) (by norm_num)⟩
  have h := htrans i.1 (hmodes hiM) _ harg
  rw [show E / M * scaledFrequency s i.2 = E * IdleLaw.mass s i.2 by
    unfold scaledFrequency M; rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']] at h
  exact Or.inr h
end QG.Scalar.Microscopic.MainWordRelative
