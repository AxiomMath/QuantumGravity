import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalInverseTail
import QG.Scalar.Measurements.Survey.Apparatus.PilotCoefficientAnalysis
import QG.Scalar.Geometry.Flow.Duhamel

/-! Order-zero energy comparison on the installed paired grazing banks. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private momentum_amplitude from QG.Scalar.Geometry.Flow.LabelHessianEnergy
open private sq_integrable integral_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private def inverseSquareBall (r : ℝ) : Space3 → ℝ :=
  (ball (0 : Space3) r).indicator (fun k => (‖k‖⁻¹)^2)

def grazingInverseSquareMass : ℝ := ∫ k, inverseSquareBall 1 k

private theorem inverseSquareBall_nonneg (r : ℝ) (k : Space3) : 0 ≤ inverseSquareBall r k :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) k

private theorem grazingInverseSquareMass_nonneg : 0 ≤ grazingInverseSquareMass :=
  integral_nonneg (inverseSquareBall_nonneg 1)

private theorem inverseSquareBall_integrable (r : ℝ) : Integrable (inverseSquareBall r) := by
  unfold inverseSquareBall
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_
    (.of_forall fun k => ?_) (by fun_prop)
  · rw [finrank_euclideanSpace_fin]; decide
  · rw [finrank_euclideanSpace_fin]; norm_num
  · rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, inv_pow,
      Real.rpow_neg (norm_nonneg k), Real.rpow_two]

private theorem inverseSquareBall_scale {r : ℝ} (hr : 0 < r) :
    (∫ k, inverseSquareBall r k) = r * grazingInverseSquareMass := by
  have he (k : Space3) :
      inverseSquareBall r k = (r⁻¹)^2 * inverseSquareBall 1 (r⁻¹ • k) := by
    have hnorm : ‖r⁻¹ • k‖ = r⁻¹ * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hh : r⁻¹ * ‖k‖ < 1 ↔ ‖k‖ < r := by
      rw [inv_mul_eq_div, div_lt_iff₀ hr, one_mul]
    unfold inverseSquareBall
    simp only [indicator, mem_ball_zero_iff, hnorm, hh]
    by_cases hk : ‖k‖ < r
    · simp only [hk, ↓reduceIte, mul_inv_rev, inv_inv]
      field_simp
    · simp [hk]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _
    (hR := inv_nonneg.mpr hr.le), finrank_euclideanSpace_fin, smul_eq_mul]
  simp only [inv_pow, inv_inv]
  dsimp only [grazingInverseSquareMass]
  field_simp

private theorem inverseWeight_norm_sq (f : Amp) (k : Space3) (i : Component) :
    ‖weightedAmp f (fun k => ‖k‖⁻¹) k i‖ ^ 2 = (‖k‖⁻¹)^2 * ‖f k i‖ ^ 2 := by
  simp only [weightedAmp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg k)), mul_pow]

/-- Full inverse frequency on physical three-dimensional Lebesgue measure.
The squared low-frequency price is linear in the ball radius. -/
theorem grazingFullInverse_split {f : Amp} (hf : Amplitude f) {r A : ℝ} (hr : 0 < r)
    (low : ∀ k, ‖k‖ < r → ∀ i, ‖f k i‖ ≤ A) :
    Amplitude (weightedAmp f (fun k => ‖k‖⁻¹)) ∧
    normAmp (weightedAmp f (fun k => ‖k‖⁻¹)) ^ 2 ≤
      (r⁻¹)^2 * normAmp f ^ 2 +
        ((Fintype.card Component : ℝ) * grazingInverseSquareMass) * r * A ^ 2 := by
  let g := weightedAmp f (fun k => ‖k‖⁻¹)
  let mass : ℝ := Fintype.card Component
  let b := inverseSquareBall r
  have hb := inverseSquareBall_integrable r
  have major (i : Component) (k : Space3) :
      ‖g k i‖ ^ 2 ≤ (r⁻¹)^2 * ‖f k i‖ ^ 2 + A ^ 2 * b k := by
    rw [inverseWeight_norm_sq]
    by_cases hk : ‖k‖ < r
    · simp only [b, inverseSquareBall, indicator_of_mem (mem_ball_zero_iff.mpr hk)]
      rw [mul_comm (A ^ 2)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (low k hk i) 2)
        (sq_nonneg _)).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    · simp only [b, inverseSquareBall, indicator_of_notMem
        (fun hmem => hk (mem_ball_zero_iff.mp hmem)), mul_zero, add_zero]
      have hi := (inv_le_inv₀ (hr.trans_le (le_of_not_gt hk)) hr).2 (le_of_not_gt hk)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg k)) hi 2) (sq_nonneg _)
  have hg : Amplitude g := by
    refine ⟨fun i => ?_, hf.2.mono fun k hk => screen_smul ((‖k‖⁻¹ : ℝ) : ℂ) hk⟩
    have hw : Measurable (fun k : Space3 => ((‖k‖⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_norm.inv)
    have hm : AEStronglyMeasurable (fun k => g k i) volume :=
      hw.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    exact (((memLp_two_iff_integrable_sq_norm (hf.1 i).aestronglyMeasurable).mp (hf.1 i)
      ).const_mul ((r⁻¹)^2) |>.add (hb.const_mul (A^2))).mono'
        (hm.norm.pow 2) (.of_forall fun k => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact major i k)
  refine ⟨hg, ?_⟩
  have hPoint (k : Space3) : ScalarModel.sq g k ≤
      (r⁻¹)^2 * ScalarModel.sq f k + (mass * A ^ 2) * b k := by
    calc
      _ ≤ ∑ i : Component, ((r⁻¹)^2 * ‖f k i‖ ^ 2 + A ^ 2 * b k) :=
        Finset.sum_le_sum fun i _ => major i k
      _ = _ := by simp [ScalarModel.sq, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, mass, mul_assoc]
  have hbase := (sq_integrable hf).const_mul ((r⁻¹)^2)
  have hlow := hb.const_mul (mass * A ^ 2)
  have h := integral_mono (sq_integrable hg) (hbase.add hlow) hPoint
  simp only [Pi.add_apply] at h
  rw [integral_add hbase hlow, integral_const_mul, integral_const_mul,
    integral_sq hf, integral_sq hg, inverseSquareBall_scale hr] at h
  exact h.trans_eq (by ring)

variable {c : Constants} {x : Realized c} {w : Field x}

/-- The same low pointwise input used for the installed modulated bank
also bounds the full inverse frequency, with the exact unweighted Gram law. -/
theorem grazingFullInverse_of_lowPointwise (E : BumpFrame w) {L K ρ D : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hρ : 0 < ρ)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (low : ∀ a k, ‖k‖ < ρ * K → ∀ i,
      (K * Real.sqrt K) * ‖grazingTensorFourier E a k i‖ ≤ D * grazingSlotNorm a)
    (a : Fin E.n → ℝ) :
    let g := weightedAmp (grazingTensorFourier E a) (fun k => ‖k‖⁻¹)
    Amplitude g ∧ K * normAmp g ≤
      Real.sqrt ((ρ⁻¹)^2 + ((Fintype.card Component : ℝ) * grazingInverseSquareMass) * ρ * D ^ 2) *
        grazingSlotNorm a := by
  let f := grazingTensorFourier E a
  let g := weightedAmp f (fun k => ‖k‖⁻¹)
  let V := grazingSlotNorm a
  let U := (Fintype.card Component : ℝ) * grazingInverseSquareMass
  let A := D * V / (K * Real.sqrt K)
  have hKS : 0 < K * Real.sqrt K := mul_pos hK (Real.sqrt_pos.mpr hK)
  have hNorm : normAmp f = V := grazingTensorFourier_norm E hL hK axes a
  have hU : 0 ≤ U := mul_nonneg (by positivity) grazingInverseSquareMass_nonneg
  have hf : Amplitude f := momentum_amplitude (grazingTensorSlice E a)
  obtain ⟨hg, hb⟩ := grazingFullInverse_split hf (mul_pos hρ hK) (fun k hk i =>
    (le_div_iff₀ hKS).2 (by simpa only [mul_comm (K * Real.sqrt K)] using low a k hk i))
  refine ⟨hg, ?_⟩
  change K * normAmp g ≤ Real.sqrt ((ρ⁻¹)^2 + U * ρ * D ^ 2) * V
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ (ρ⁻¹)^2 + U * ρ * D ^ 2 by positivity)]
  rw [hNorm] at hb
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg K)).trans_eq
  change K ^ 2 * (((ρ * K)⁻¹)^2 * V ^ 2 + U * (ρ * K) * A ^ 2) = _
  dsimp only [A]
  rw [div_pow, mul_pow K (Real.sqrt K), Real.sq_sqrt hK.le]
  field_simp
  rfl


open private weightedAmpLinear grazingSynthesisLabel grazingSynthesis_amplitude grazingSynthesis_energy
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_complex_smul normAmp_add_bound normAmp_nonnegative
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private toAmp_pair_swap_weight from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

def dualSynthesis (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) : Amp :=
  PilotSettings.synthesis (toAmp c ∘ E.q K) (toAmp c ∘ E.p K) v

private theorem dualSynthesis_eq (E : BumpFrame w) (K : ℝ) (v : Fin E.n → Bool → ℝ) :
    dualSynthesis E K v = toAmp c (PilotSettings.synthesis (E.q K) (E.p K) v) := by
  let M := (weightedAmpLinear (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹)).restrictScalars ℝ
  change _ = M (∑ j, _)
  dsimp only [dualSynthesis, PilotSettings.synthesis, Function.comp_def]
  rw [map_sum]
  simp only [map_add, map_smul]
  rfl

private theorem dualSynthesis_fourier (E : BumpFrame w) {K : ℝ} (hK : 0 < K)
    (v : Fin E.n → Bool → ℝ) :
    let f := grazingTensorFourier E (fun j => v j false)
    let g := grazingTensorFourier E (fun j => v j true)
    dualSynthesis E K v =ᵐ[volume]
      fieldScale c.hbar • ((((Real.sqrt K)⁻¹ : ℝ) : ℂ) • f +
        (Complex.I * (Real.sqrt K : ℂ)) • weightedAmp g (fun k => ‖k‖⁻¹)) := by
  dsimp only
  rw [dualSynthesis_eq, grazingSynthesis_fourier]
  have hae : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hae] with k hk
  funext a
  have hk' := norm_pos_iff.mpr hk
  have hq : Real.sqrt (c.hbar / K) * (Real.sqrt (c.hbar * ‖k‖))⁻¹ * Real.sqrt ‖k‖ =
      (Real.sqrt K)⁻¹ := by
    rw [Real.sqrt_div c.quantum.le, Real.sqrt_mul c.quantum.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr c.quantum)]
  have hp : Real.sqrt (c.hbar * K) * (Real.sqrt (c.hbar * ‖k‖))⁻¹ * (Real.sqrt ‖k‖)⁻¹ =
      Real.sqrt K * ‖k‖⁻¹ := by
    rw [Real.sqrt_mul c.quantum.le, Real.sqrt_mul c.quantum.le]
    conv_rhs => rw [← Real.sq_sqrt hk'.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr c.quantum)]
  have hqC := congrArg (fun s : ℝ => (s : ℂ)) hq
  have hpC := congrArg (fun s : ℝ => (s : ℂ)) hp
  push_cast at hqC hpC
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, Pi.add_apply, smul_eq_mul,
    positionWeight, momentumWeight, mul_add, Complex.ofReal_inv]
  linear_combination
    (fieldScale c.hbar * grazingTensorFourier E (fun j => v j false) k a) * hqC +
    (fieldScale c.hbar * Complex.I * grazingTensorFourier E (fun j => v j true) k a) * hpC

private theorem single_synthesis {ι : Type} [Fintype ι] [DecidableEq ι] (q p : ι → Amp) (j : ι)
    (side : Bool) :
    PilotSettings.synthesis q p (fun l s => if l = j ∧ s = side then 1 else 0) =
      if side then p j else q j := by
  cases side <;> simp [PilotSettings.synthesis, ite_smul, Finset.sum_ite_eq']

/-- Dual synthesis on the physical energy space. The full inverse price
of the momentum row and the exact Gram of the position row cancel the
carrier dependence of the subsequent energy synthesis. -/
theorem grazingDualSynthesis_of_fullInverse (E : BumpFrame w) {L K R : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hR : 0 ≤ R)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (inverse : ∀ a, let g := weightedAmp (grazingTensorFourier E a) (fun k => ‖k‖⁻¹)
      Amplitude g ∧ K * normAmp g ≤ R * grazingSlotNorm a)
    (v : Fin E.n → Bool → ℝ) :
    Amplitude (dualSynthesis E K v) ∧
      normAmp (dualSynthesis E K v) ≤
        (2 * ‖fieldScale c.hbar‖ * (1 + R) / Real.sqrt K) * ‖grazingQuadratureVector v‖ := by
  let q := fun j => v j false
  let p := fun j => v j true
  let s := Real.sqrt K
  let f := grazingTensorFourier E q
  let g := weightedAmp (grazingTensorFourier E p) (fun k => ‖k‖⁻¹)
  let α : ℂ := ↑(s⁻¹)
  let β : ℂ := Complex.I * ↑s
  let d := fieldScale c.hbar
  have hf : Amplitude f := momentum_amplitude (grazingTensorSlice E q)
  obtain ⟨hg, him⟩ := inverse p
  have he := dualSynthesis_fourier E hK v
  change dualSynthesis E K v =ᵐ[volume] d • (α • f + β • g) at he
  have hs : 0 < s := Real.sqrt_pos.mpr hK
  have hα : ‖α‖ = s⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hβ : ‖β‖ = s := by simp [β, Real.norm_of_nonneg hs.le]
  have hsK : s * s = K := by rw [← pow_two, Real.sq_sqrt hK.le]
  have hP : s * normAmp g ≤ s⁻¹ * (R * grazingSlotNorm p) := by
    rw [mul_comm s⁻¹, ← div_eq_mul_inv, le_div_iff₀ hs]
    rw [show s * normAmp g * s = K * normAmp g by rw [← hsK]; ring]
    exact him
  refine ⟨amplitude_congr he.symm (amplitude_smul _ (amplitude_add
    (amplitude_smul _ hf) (amplitude_smul _ hg))), ?_⟩
  rw [normAmp_congr he, normAmp_complex_smul (amplitude_add (amplitude_smul α hf)
    (amplitude_smul β hg)) d]
  apply (mul_le_mul_of_nonneg_left (normAmp_add_bound (amplitude_smul α hf)
    (amplitude_smul β hg)) (norm_nonneg d)).trans
  rw [normAmp_complex_smul hf α, normAmp_complex_smul hg β, hα, hβ,
    grazingTensorFourier_norm E hL hK axes q]
  calc
    _ ≤ ‖d‖ * (s⁻¹ * (2 * ‖grazingQuadratureVector v‖) +
        s⁻¹ * (R * (2 * ‖grazingQuadratureVector v‖))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg d)
      · exact mul_le_mul_of_nonneg_left (grazingSlotNorm_le_quadrature v false) (inv_nonneg.mpr hs.le)
      · exact hP.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (grazingSlotNorm_le_quadrature v true) hR) (inv_nonneg.mpr hs.le))
    _ = _ := by dsimp only [s, d]; rw [div_eq_mul_inv]; ring

private theorem dualAxes_valid (E : BumpFrame w) (K : ℝ)
    (hS : ∀ u, Amplitude (dualSynthesis E K u)) :
    (∀ j, Amplitude (toAmp c (E.q K j))) ∧ (∀ j, Amplitude (toAmp c (E.p K j))) := by
  let q := toAmp c ∘ E.q K
  let p := toAmp c ∘ E.p K
  have hq (j : Fin E.n) : Amplitude (q j) := by
    have h := hS (fun l s => if l = j ∧ s = false then 1 else 0)
    change Amplitude (PilotSettings.synthesis q p _) at h
    exact Eq.mp (congrArg Amplitude (single_synthesis q p j false)) h
  have hp (j : Fin E.n) : Amplitude (p j) := by
    have h := hS (fun l s => if l = j ∧ s = true then 1 else 0)
    change Amplitude (PilotSettings.synthesis q p _) at h
    exact Eq.mp (congrArg Amplitude (single_synthesis q p j true)) h
  exact ⟨hq, hp⟩

/-- Physical symplectic analysis, evaluated on ordinary data represented
in the order-zero energy norm. -/
theorem grazingEnergyCoordinates_bound (E : BumpFrame w) {L K R : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hR : 0 ≤ R)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (inverse : ∀ a, let g := weightedAmp (grazingTensorFourier E a) (fun k => ‖k‖⁻¹)
      Amplitude g ∧ K * normAmp g ≤ R * grazingSlotNorm a)
    {v : Amp} (hv : Amplitude v) :
    ‖grazingQuadratureVector (PilotSettings.coordinates (E.q K) (E.p K) (toAmp c v))‖ ≤
      (2 * ‖fieldScale c.hbar‖ * (1 + R) / Real.sqrt K) * normAmp v := by
  let q := toAmp c ∘ E.q K
  let p := toAmp c ∘ E.p K
  have hS := grazingDualSynthesis_of_fullInverse E hL hK hR axes inverse
  obtain ⟨hq, hp⟩ := dualAxes_valid E K (fun u => (hS u).1)
  have hEq : PilotSettings.coordinates (E.q K) (E.p K) (toAmp c v) =
      PilotSettings.coordinates q p v := by
    funext j s
    cases s <;> simp only [PilotSettings.coordinates, ↓reduceIte, Bool.false_eq_true, q, p,
      Function.comp_apply, toAmp_pair_swap_weight]
  rw [hEq]
  exact pilotCoordinates_norm_le_of_synthesis q p hq hp (by positivity)
    (fun v => (hS v).2) hv


private theorem coordinates_synthesis_of_shift {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (v : ι → Bool → ℝ) :
    PilotSettings.coordinates q p (PilotSettings.synthesis q p v) = v := by
  have pairing (f : Amp) (hf : Amplitude f) :
      (pairAmp f (PilotSettings.synthesis q p v)).im =
        ∑ j, (v j false * (pairAmp f (q j)).im + v j true * (pairAmp f (p j)).im) := by
    unfold PilotSettings.synthesis
    rw [pair_finset_sum _ _ hf (fun j _ => amplitude_add
      (by simpa only [Complex.coe_smul] using amplitude_smul (v j false : ℂ) (h.1 j).1)
      (by simpa only [Complex.coe_smul] using amplitude_smul (v j true : ℂ) (h.1 j).2)),
      ← Complex.imCLM_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Complex.coe_smul, Complex.imCLM_apply]
    rw [pair_add_right (amplitude_smul _ (h.1 j).1) (amplitude_smul _ (h.1 j).2) hf,
      pair_smul_right, pair_smul_right]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  funext i side
  cases side
  · simp only [PilotSettings.coordinates, Bool.false_eq_true, ↓reduceIte, pairing _ (h.1 i).2,
      fun j => (h.2 i j).2.1, mul_zero, add_zero, Finset.mul_sum]
    have hcross (j : ι) : -2 * (pairAmp (p i) (q j)).im = if j = i then 1 else 0 := by
      rw [← pair_conj, Complex.conj_im, show (-2 : ℝ) * -(pairAmp (q j) (p i)).im =
        2 * (pairAmp (q j) (p i)).im by ring, (h.2 j i).2.2]
    simp_rw [mul_left_comm (-2 : ℝ), hcross, mul_ite, mul_one, mul_zero]
    simp
  · simp only [PilotSettings.coordinates, ↓reduceIte, pairing _ (h.1 i).1,
      fun j => (h.2 i j).1, mul_zero, zero_add, Finset.mul_sum]
    simp_rw [mul_left_comm (2 : ℝ), fun j => (h.2 i j).2.2, mul_ite, mul_one, mul_zero]
    simp

private theorem coordinates_congr_ordinary {ι : Type} [Fintype ι] (q p : ι → Amp)
    {f g : Amp} (h : f =ᵐ[volume] g) :
    PilotSettings.coordinates q p f = PilotSettings.coordinates q p g := by
  funext j s
  simp only [PilotSettings.coordinates, realFrame_pair_congr EventuallyEq.rfl h]

private theorem grazingFrame_shift (E : BumpFrame w) {L K : ℝ} (hL : 0 < L)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) :
    Shift (E.q K) (E.p K) := by
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · unfold BumpFrame.q
    simpa only [Complex.coe_smul] using
      amplitude_smul (Real.sqrt (c.hbar / K) : ℂ) (amplitude_valid c.quantum ((E.tensor j, 0), 0))
  · unfold BumpFrame.p
    simpa only [Complex.coe_smul] using
      amplitude_smul (Real.sqrt (c.hbar * K) : ℂ) (amplitude_valid c.quantum (0, E.tensor j, 0))
  · intro i j
    have h := E.frame.skew.2 i j
    rwa [(axes i).1, (axes i).2, (axes j).1, (axes j).2, dilate_pair hL,
      dilate_pair hL, dilate_pair hL] at h

/-- Analysis fixes the original coefficients on synthesis, including the
original placement normalization by dilation. -/
theorem grazingEnergyCoordinates_synthesis (E : BumpFrame w) {L K : ℝ}
    (hL : 0 < L)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (v : Fin E.n → Bool → ℝ) :
    PilotSettings.coordinates (E.q K) (E.p K) (toAmp c (grazingEnergySynthesis E K v)) = v := by
  rw [grazingSynthesis_energy]
  have h := coordinates_congr_ordinary (E.q K) (E.p K)
    (QG.Scalar.Fields.energy_toAmp_ae c (grazingSynthesisLabel E K v))
  rw [← grazingSynthesis_amplitude, coordinates_synthesis_of_shift (grazingFrame_shift E hL axes)] at h
  exact h

open private x_zero_iff from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointVelocitySynthesis

private theorem grazingEnergyCoordinates_sub (E : BumpFrame w) {K : ℝ}
    (hq : ∀ j, Amplitude (toAmp c (E.q K j))) (hp : ∀ j, Amplitude (toAmp c (E.p K j)))
    {v w₁ : Amp} (hv : Amplitude v) (hw : Amplitude w₁) :
    PilotSettings.coordinates (E.q K) (E.p K) (toAmp c (v - w₁)) =
      PilotSettings.coordinates (E.q K) (E.p K) (toAmp c v) -
        PilotSettings.coordinates (E.q K) (E.p K) (toAmp c w₁) := by
  funext j s
  have hpair (u : Amp) (hu : Amplitude u) : pairAmp u (v - w₁) = pairAmp u v - pairAmp u w₁ := by
    rw [sub_eq_add_neg, pair_add_right hv (amplitude_neg hw) hu, ← neg_one_smul ℂ w₁,
      pair_smul_right, neg_one_mul, ← sub_eq_add_neg]
  cases s <;> simp only [PilotSettings.coordinates, Pi.sub_apply, Bool.false_eq_true, ↓reduceIte,
    toAmp_pair_swap_weight, hpair _ (hq j), hpair _ (hp j), Complex.sub_im] <;> ring

private theorem grazingEnergySynthesis_sub (E : BumpFrame w) (K : ℝ) (a b : Fin E.n → Bool → ℝ) :
    grazingEnergySynthesis E K (a - b) =
      grazingEnergySynthesis E K a - grazingEnergySynthesis E K b := by
  simp only [grazingEnergySynthesis, PilotSettings.synthesis, Pi.sub_apply, sub_smul,
    sub_add_sub_comm, Finset.sum_sub_distrib]

/-- Uniform residual of the actual energy-space projection from an
approximant in the same frame. Both constants are independent of its size
and carrier once the stated tensor bounds hold. -/
theorem grazingEnergyProjection_error (E : BumpFrame w) {L K M R H : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hM : 0 ≤ M) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (axes : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (high : GrazingTensorHigh E K M) (infrared : GrazingTensorInfrared E K H)
    (inverse : ∀ a, let g := weightedAmp (grazingTensorFourier E a) (fun k => ‖k‖⁻¹)
      Amplitude g ∧ K * normAmp g ≤ R * grazingSlotNorm a)
    {v : Amp} (hv : Amplitude v) (a : Fin E.n → Bool → ℝ) :
    let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar * (M + 1)
    let B := 2 * ‖fieldScale c.hbar‖ * (1 + R)
    let C := PilotSettings.coordinates (E.q K) (E.p K)
    let e := grazingEnergySynthesis E K (C (toAmp c v))
    normAmp e ≤ (J * B) * normAmp v ∧
      normAmp (e - v) ≤ (1 + J * B) * normAmp (v - grazingEnergySynthesis E K a) := by
  intro J B C e
  let S := grazingEnergySynthesis E K
  let s := Real.sqrt K
  have hs : 0 < s := Real.sqrt_pos.mpr hK
  have hS (u : Fin E.n → Bool → ℝ) : normAmp (S u) ≤ J * s * ‖grazingQuadratureVector u‖ :=
    (grazingSynthesis_of_tensorBounds E hL hK hM hH axes high infrared u).2.1
  have hP {g : Amp} (hg : Amplitude g) : normAmp (S (C (toAmp c g))) ≤ (J * B) * normAmp g := by
    calc
      _ ≤ J * s * ‖grazingQuadratureVector (C (toAmp c g))‖ := hS _
      _ ≤ J * s * (B / s * normAmp g) := mul_le_mul_of_nonneg_left
        (grazingEnergyCoordinates_bound E hL hK hR axes inverse hg)
        (mul_nonneg (by dsimp [J]; positivity) hs.le)
      _ = _ := by field_simp
  have ha : Amplitude (S a) := (x_zero_iff _).1 (grazingEnergySynthesis_smooth E K a 0)
  have he : Amplitude e := (x_zero_iff _).1 (grazingEnergySynthesis_smooth E K _ 0)
  have hfix : C (toAmp c (S a)) = a := grazingEnergyCoordinates_synthesis E hL axes a
  obtain ⟨hq, hp⟩ := dualAxes_valid E K (fun u =>
    (grazingDualSynthesis_of_fullInverse E hL hK hR axes inverse u).1)
  have hsub : S (C (toAmp c (v - S a))) = e - S a := by
    change S (PilotSettings.coordinates (E.q K) (E.p K) (toAmp c (v - S a))) = _
    rw [grazingEnergyCoordinates_sub E hq hp hv ha]
    change S (C (toAmp c v) - C (toAmp c (S a))) = _
    rw [hfix]
    exact grazingEnergySynthesis_sub E K _ _
  refine ⟨hP hv, ?_⟩
  have hdiff := hP (amplitude_sub hv ha)
  rw [hsub] at hdiff
  calc
    _ = normAmp ((e - S a) - (v - S a)) := by rw [sub_sub_sub_cancel_right]
    _ ≤ normAmp (e - S a) + normAmp (v - S a) :=
      normAmp_sub_le_add (amplitude_sub he ha) (amplitude_sub hv ha)
    _ ≤ _ := by linarith


open Canonical.BH.RegularFlow PilotGrazingFlightInsertions

private theorem grazingEnergyFlight_zero (F : EinsteinFlow c) {d A δ D t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    {z f : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ)
    (ht : |t| ≤ D) (hf : SmoothEnergy f) :
    F.tangent z f t =ᵐ[volume] energyFlight F z 0 t f := by
  have hbase := W.interval hδ hz hb
  have h₀ : |(0:ℝ)| ≤ D := abs_zero.le.trans ((abs_nonneg t).trans ht)
  have htime : |t| ≤ F.time / δ := by linarith [abs_nonneg t]
  have hW := W.at_date hδ hz hb hD hg h₀
  have h := hbase.compose hW (a := 0) (b := t)
    (by simpa only [abs_zero, zero_add] using htime) htime
    EventuallyEq.rfl hf (hbase.initial _ hf) hf
  simpa only [energyFlight, zero_add, sub_zero] using h

/-- Signed variation of constants at physical energy order zero. The
factor on the forcing comes only from the finite physical component
product norm used in the Duhamel formula. -/
theorem grazingEnergyFlight_forced_error (F : EinsteinFlow c) {d A δ D t I R : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    {z f : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ)
    (ht : |t| < D) (hf : SmoothEnergy f)
    {v b : ℝ → Amp}
    (hv : ∀ s, |s| < D → SmoothEnergy (v s)) (hB : ∀ s, |s| < D → SmoothEnergy (b s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-D) D))
    (hd : ∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s)
    (initial : normAmp (v 0 - f) ≤ I) (forcing : ∀ s ∈ uIcc 0 t, normAmp (b s) ≤ R) :
    normAmp (v t - energyFlight F z 0 t f) ≤
      A * I + Real.sqrt (Fintype.card Component) * (A * R * |t|) := by
  have hA := zero_le_one.trans W.bound
  have h₀ : |(0:ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg t).trans_lt ht)
  have hseg : uIcc 0 t ⊆ Ioo (-D) D :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp h₀) (abs_lt.mp ht)
  have htime : |t| < F.time / δ := by linarith [abs_nonneg t]
  have hbase := W.interval hδ hz hb
  let g := F.tangent z (v 0) t
  let a := F.tangent z f t
  have hgt := (hbase.equation _ (hv 0 h₀) _ htime.le).1
  have hat := (hbase.equation _ hf _ htime.le).1
  have h0 : SmoothEnergy (v 0 - f) := fun m => x_sub (hv 0 h₀ m) (hf m)
  have hlin : F.tangent z (v 0 - f) t =ᵐ[volume] g - a := by
    simpa only [g, a, neg_smul, one_smul, neg_add_eq_sub] using
      hbase.linear htime hf (hv 0 h₀) (-1)
  have hinit : normAmp (g - a) ≤ A * I := by
    rw [← normAmp_congr hlin]
    exact (hbase.bound _ h0 _ htime.le).trans (mul_le_mul_of_nonneg_left initial hA)
  have hX := x_sub (hv t ht 0) (hgt 0)
  have hDuhamel := W.duhamel hδ hz hb hD hg ht hv hB hc hd 0
  have herror : normAmp (v t - g) ≤ Real.sqrt (Fintype.card Component) * (A * R * |t|) := by
    rw [← xNorm_zero_eq_normAmp]
    refine (xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [coordinates_sub (hv t ht 0) (hgt 0), hDuhamel, add_sub_cancel_left]
    rw [show |t| = |t - 0| by rw [sub_zero]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' := abs_lt.mpr (hseg (uIoc_subset_uIcc hs))
    have hrestart := W.at_date hδ hz hb hD hg hs'.le
    have hst : |t - s| ≤ F.time / δ := by linarith [abs_sub t s]
    have hbs := hB s hs'
    refine (coordinates_norm_le_xNorm ((hrestart.equation _ hbs _ hst).1 0)).trans ?_
    rw [xNorm_zero_eq_normAmp]
    exact (hrestart.bound _ hbs _ hst).trans (mul_le_mul_of_nonneg_left
      (forcing s (uIoc_subset_uIcc hs)) hA)
  have heq := grazingEnergyFlight_zero F W hδ hD hz hb hg ht.le hf
  rw [← normAmp_congr (EventuallyEq.rfl.sub heq)]
  calc
    _ = normAmp ((v t - g) + (g - a)) := by rw [sub_add_sub_cancel]
    _ ≤ normAmp (v t - g) + normAmp (g - a) :=
      normAmp_add_bound ((x_zero_iff _).1 hX) ((x_zero_iff _).1 (x_sub (hgt 0) (hat 0)))
    _ ≤ _ := (add_le_add herror hinit).trans_eq (add_comm _ _)


open ScalarModel.Null Canonical.Stations PilotGrazingAmbient
open ScalarModel.Stations (Record)
open private grazingWindow_data grazingEndpoint_laws from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

variable {L : ℝ} {e : Canonical.Background x} {H : Harmonics} {b₀ : ℝ} {χ : Test}
  {P : Prior e χ b₀ H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- One common smooth input and one signed approximate orbit supply both
literal powered-bank errors if the orbit has an actual velocity defect
bound and lies near each installed reciprocal span at its powered dates. -/
theorem grazingPairedPoweredBanks_of_forced_packet (F : EinsteinFlow c) (S : History → Tangent)
    {d A δ D M H₀ ρ B₀ I R Q U : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hL : 0 < L) (hM : 0 ≤ M) (hH₀ : 0 ≤ H₀) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side t, t ∈ bumpDates u (date side) → |t| < D)
    (high : ∀ side, GrazingTensorHigh (E side) (T.K i) M)
    (infrared : ∀ side, GrazingTensorInfrared (E side) (T.K i) H₀)
    (low : ∀ side a k, ‖k‖ < ρ * T.K i → ∀ j,
      (T.K i * Real.sqrt (T.K i)) * ‖grazingTensorFourier (E side) a k j‖ ≤
        B₀ * grazingSlotNorm a)
    (orbit : let z := energyData c (seedLabel c χ (T.predict i r).val)
      SmoothEnergy z ∧ xNorm 6 z ≤ δ ∧ ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ)
    {f : Amp} (hf : AmpCore c f) (hU : normAmp f ≤ U) (cap : normAmp (toAmp c f) ≤ C)
    (coeff : ∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = PilotSettings.coordinates ((E side).q (T.K i))
        ((E side).p (T.K i)) ((S [(P.z (T.predict i r).val, t)]).direct (toAmp c f)))
    (matched : ∀ side t, t ∈ bumpDates u (date side) →
      let z := energyData c (seedLabel c χ (T.predict i r).val)
      (S [(P.z (T.predict i r).val, t)]).direct (toAmp c f) =ᵐ[volume] toAmp c (F.tangent z f t))
    {v force : ℝ → Amp} (hv : ∀ s, |s| < D → SmoothEnergy (v s))
    (hB : ∀ s, |s| < D → SmoothEnergy (force s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ force) (Ioo (-D) D))
    (hd : let z := energyData c (seedLabel c χ (T.predict i r).val)
      ∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
          coordinates m (force s)) s)
    (initial : normAmp (v 0 - f) ≤ I)
    (forcing : ∀ s, |s| < D → normAmp (force s) ≤ R)
    (approx : ∀ side t, t ∈ bumpDates u (date side) →
      ∃ a : Fin (E side).n → Bool → ℝ,
        normAmp (v t - grazingEnergySynthesis (E side) (T.K i) a) ≤ Q) :
    let z := energyData c (seedLabel c χ (T.predict i r).val)
    let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar * (M + 1)
    let D₀ := Real.sqrt ((ρ⁻¹)^2 + ((Fintype.card Component : ℝ) * grazingInverseSquareMass) * ρ * B₀ ^ 2)
    let B := 2 * ‖fieldScale c.hbar‖ * (1 + D₀)
    let η := A * I + Real.sqrt (Fintype.card Component) * (A * R * D)
    pairedFlight S T i r ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      let label := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
      normAmp (energyData c label) ≤ J * B * (A * U) ∧
      normAmp (energyData c label - energyFlight F z 0 t f) ≤ (1 + J * B) * (Q + η)) ∧
    (∀ side t, t ∈ bumpDates u (date side) →
      (T.arms i r).cut t = (E side).cut ∧
      PilotSettings.linearCut (E side).frame ((E side).coefficients t) (C * (T.arms i r).P)
        (E side).cut ((E side).cut * (T.arms i r).generator t * (E side).cut) ∧
      ∀ n a, (E side).cut ((E side).frame.V n a) =
        if (∑ j, (n j : ℝ)) ≤ C * (T.arms i r).P then (E side).frame.V n a else 0) := by
  intro z J D₀ B η
  obtain ⟨hz, hb, hg⟩ := orbit
  have hA := zero_le_one.trans W.bound
  have hK := grazingCarrier_positive site
  have hWindow := (grazingWindow_data T i r site).1
  refine ⟨?_, ?_, ?_⟩
  · unfold pairedFlight
    rw [site]
    exact ⟨toAmp c f, hf.2, cap, coeff⟩
  · intro side t ht label
    let q := energyFlight F z 0 t f
    have htD := dates side t ht
    have h0 : |(0:ℝ)| ≤ D := abs_zero.le.trans ((abs_nonneg t).trans htD.le)
    have hq := W.kernel_smooth hδ hz hb hD hg h0 htD.le hf.1
    change SmoothEnergy q at hq
    have htime : |t - 0| ≤ F.time / δ := by rw [sub_zero]; linarith [abs_nonneg t]
    have hBound : normAmp q ≤ A * U :=
      ((W.at_date hδ hz hb hD hg h0).bound _ hf.1 _ htime).trans
        (mul_le_mul_of_nonneg_left hU hA)
    have hAxes := (hWindow side).2.2.2.2.1
    have inverse := grazingFullInverse_of_lowPointwise (E side) hL hK hρ hAxes (low side)
    obtain ⟨a, ha⟩ := approx side t ht
    have hm' : (S [(P.z (T.predict i r).val, t)]).direct (toAmp c f) =ᵐ[volume] toAmp c q := by
      refine (matched side t ht).trans ?_
      filter_upwards [grazingEnergyFlight_zero F W hδ hD hz hb hg htD.le hf.1] with k hk
      simp only [toAmp, weightedAmp, q, z, hk]
    have hc' := (coeff side t ht).trans
      (coordinates_congr_ordinary ((E side).q (T.K i)) ((E side).p (T.K i)) hm')
    have hp := grazingEnergyProjection_error (E side) hL hK hM (Real.sqrt_nonneg _)
      hH₀ hAxes (high side) (infrared side) inverse (v := q) ((x_zero_iff _).1 (hq 0)) a
    have hEq : grazingEnergySynthesis (E side) (T.K i)
        (PilotSettings.coordinates ((E side).q (T.K i)) ((E side).p (T.K i)) (toAmp c q)) =
        energyData c label := by
      rw [← hc', grazingSynthesis_energy]
    have hseg : uIcc 0 t ⊆ Ioo (-D) D := ordConnected_Ioo.uIcc_subset
      (abs_lt.mp (abs_zero.le.trans_lt ((abs_nonneg t).trans_lt htD))) (abs_lt.mp htD)
    have hForce := grazingEnergyFlight_forced_error F W hδ hD hz hb hg htD hf.1 hv hB hc hd initial
      (fun s hs => forcing s (abs_lt.mpr (hseg hs)))
    have hF : normAmp (v t - q) ≤ η := hForce.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htD.le (mul_nonneg hA hR))
        (Real.sqrt_nonneg _)) _)
    have hApprox : normAmp (q - grazingEnergySynthesis (E side) (T.K i) a) ≤ Q + η := by
      let va := grazingEnergySynthesis (E side) (T.K i) a
      have hq₀ := (x_zero_iff _).1 (hq 0)
      have hv₀ := (x_zero_iff _).1 (hv t htD 0)
      have ha₀ := (x_zero_iff _).1 (grazingEnergySynthesis_smooth (E side) (T.K i) a 0)
      calc
        _ = normAmp ((v t - va) - (v t - q)) := by rw [sub_sub_sub_cancel_left]
        _ ≤ normAmp (v t - va) + normAmp (v t - q) :=
          normAmp_sub_le_add (amplitude_sub hv₀ ha₀) (amplitude_sub hv₀ hq₀)
        _ ≤ _ := add_le_add ha hF
    dsimp only at hp
    change normAmp _ ≤ J * B * normAmp q ∧ normAmp (_ - q) ≤
      (1 + J * B) * normAmp (q - grazingEnergySynthesis (E side) (T.K i) a) at hp
    rw [hEq] at hp
    have hJB : 0 ≤ J * B := by dsimp only [J, B]; positivity
    exact ⟨hp.1.trans (mul_le_mul_of_nonneg_left hBound hJB),
      hp.2.trans (mul_le_mul_of_nonneg_left hApprox (by linarith))⟩
  · intro side t ht
    obtain ⟨hcap, hcut⟩ := grazingEndpoint_laws T i r site side
    exact ⟨(hcut t ht).1, (hcut t ht).2, hcap⟩

end QG.Scalar.Laboratory.NativePilotAdmission
