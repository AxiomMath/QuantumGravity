import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerOpticalJets
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Volterra

/-! The left-normalized WKB transport coefficients of the original
scalar potential on the physical partner crossing window. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Microscopic

open private exteriorWeight exteriorWeight_nonneg exteriorWeight_le_one
  from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerPotentialJets
open private exteriorWeight_tendsto_atBot exteriorWeight_tendsto_atTop
  from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerOpticalJets
open private integrable_exteriorFactor from QG.Scalar.BlackHoles.Barriers.RadialWaves.Potential

private def transportWeight (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else exteriorWeight x

private theorem transportWeight_nonneg (n : ℕ) (x : ℝ) : 0 ≤ transportWeight n x := by
  unfold transportWeight
  split
  · exact zero_le_one
  · exact exteriorWeight_nonneg x

private theorem transportWeight_le_one (n : ℕ) (x : ℝ) : transportWeight n x ≤ 1 := by
  unfold transportWeight
  split
  · exact le_rfl
  · exact exteriorWeight_le_one x

private theorem transportWeight_mul_le (i j : ℕ) (x : ℝ) :
    transportWeight i x * transportWeight j x ≤ transportWeight (i + j) x := by
  cases i <;> cases j <;> simp [transportWeight]
  exact mul_le_of_le_one_right (exteriorWeight_nonneg x) (exteriorWeight_le_one x)

private structure TransportControl {ι : Type*} (s : ℕ) (f : ι → ℝ → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  weighted : ∀ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ i x,
    ‖iteratedDeriv n (f i) x‖ ≤ K * transportWeight (n + s) x

private theorem TransportControl.mul {ι : Type*} {f g : ι → ℝ → ℂ} {s t : ℕ}
    (hf : TransportControl s f) (hg : TransportControl t g) :
    TransportControl (s + t) (fun i x => f i x * g i x) := by
  refine ⟨fun i => (hf.smooth i).mul (hg.smooth i), fun n => ?_⟩
  choose A hA ha using hf.weighted
  choose B hB hb using hg.weighted
  let K := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k * B (n - k)
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k)) (hB (n - k))
  refine ⟨K, hK, fun i x => ?_⟩
  have hfn : ContDiffAt ℝ n (f i) x := (hf.smooth i).contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)
  have hgn : ContDiffAt ℝ n (g i) x := (hg.smooth i).contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)
  rw [iteratedDeriv_fun_mul hfn hgn]
  calc
    ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * iteratedDeriv k (f i) x *
        iteratedDeriv (n - k) (g i) x‖
        ≤ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * A k * B (n - k)) * transportWeight (n + (s + t)) x := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hidx : (k + s) + (n - k + t) = n + (s + t) := by omega
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        (n.choose k : ℝ) * ‖iteratedDeriv k (f i) x‖ * ‖iteratedDeriv (n - k) (g i) x‖
            ≤ (n.choose k : ℝ) * (A k * transportWeight (k + s) x) *
              (B (n - k) * transportWeight (n - k + t) x) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (ha k i x) (Nat.cast_nonneg _))
            (hb (n - k) i x) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA k) (transportWeight_nonneg _ _)))
        _ = ((n.choose k : ℝ) * A k * B (n - k)) *
              (transportWeight (k + s) x * transportWeight (n - k + t) x) := by ring
        _ ≤ ((n.choose k : ℝ) * A k * B (n - k)) * transportWeight (n + (s + t)) x := by
          have hw := transportWeight_mul_le (k + s) (n - k + t) x
          rw [hidx] at hw
          exact mul_le_mul_of_nonneg_left hw
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k)) (hB (n - k)))
    _ = K * transportWeight (n + (s + t)) x := (Finset.sum_mul ..).symm

private theorem TransportControl.const_mul {ι : Type*} {f : ι → ℝ → ℂ} {s : ℕ}
    (hf : TransportControl s f) (c : ℂ) :
    TransportControl s (fun i x => c * f i x) := by
  refine ⟨fun i => contDiff_const.mul (hf.smooth i), fun n => ?_⟩
  obtain ⟨A, hA, ha⟩ := hf.weighted n
  refine ⟨‖c‖ * A, mul_nonneg (norm_nonneg _) hA, fun i x => ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha i x) (norm_nonneg _)

private theorem TransportControl.shift {ι : Type*} {f : ι → ℝ → ℂ} {s : ℕ}
    (hf : TransportControl s f) (m : ℕ) :
    TransportControl (m + s) (fun i => iteratedDeriv m (f i)) := by
  refine ⟨fun i => ?_, fun n => ?_⟩
  · simpa only [iteratedDeriv_eq_iterate] using ContDiff.iterate_deriv m (hf.smooth i)
  · obtain ⟨K, hK, hk⟩ := hf.weighted (n + m)
    refine ⟨K, hK, fun i x => ?_⟩
    simpa only [iteratedDeriv_eq_iterate, Function.iterate_add_apply, Nat.add_assoc]
      using hk i x

private theorem TransportControl.integrable {ι : Type*} {f : ι → ℝ → ℂ} {s n : ℕ}
    (hf : TransportControl s f) (hn : 0 < n + s) (i : ι) :
    Integrable (iteratedDeriv n (f i)) := by
  obtain ⟨K, _, hk⟩ := hf.weighted n
  have hc := (hf.smooth i).continuous_iteratedDeriv n (by simp)
  refine (integrable_exteriorFactor.const_mul K).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
  change ‖iteratedDeriv n (f i) x‖ ≤ K * exteriorWeight x
  simpa only [transportWeight, ite_eq_right (Nat.ne_of_gt hn)] using hk i x

private def leftPrimitive (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in Iic x, f t

private theorem TransportControl.primitive {ι : Type*} {f : ι → ℝ → ℂ} {s : ℕ}
    (hf : TransportControl s f) (hs : 0 < s) :
    TransportControl 0 (fun i => leftPrimitive (f i)) := by
  have hi (i : ι) : Integrable (f i) := by
    simpa only [iteratedDeriv_zero] using hf.integrable (n := 0) (by omega) i
  have hd (i : ι) (x : ℝ) : HasDerivAt (leftPrimitive (f i)) (f i x) x :=
    primitive_deriv (hi i) (hf.smooth i).continuous x
  have he (i : ι) : deriv (leftPrimitive (f i)) = f i := funext fun x => (hd i x).deriv
  have hderiv (i : ι) : ContDiff ℝ ∞ (deriv (leftPrimitive (f i))) := by
    rw [he]
    exact hf.smooth i
  refine ⟨fun i => contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd i x).differentiableAt, hderiv i⟩, fun n => ?_⟩
  cases n with
  | zero =>
    obtain ⟨K, hK, hk⟩ := hf.weighted 0
    have hw : 0 ≤ ∫ x : ℝ, exteriorWeight x := integral_nonneg exteriorWeight_nonneg
    refine ⟨K * (∫ x : ℝ, exteriorWeight x), mul_nonneg hK hw, fun i x => ?_⟩
    simp only [iteratedDeriv_zero, transportWeight, Nat.zero_add, ↓reduceIte, mul_one, leftPrimitive]
    have hbound (y : ℝ) : ‖f i y‖ ≤ K * exteriorWeight y := by
      simpa only [iteratedDeriv_zero, Nat.zero_add, transportWeight, ite_eq_right (Nat.ne_of_gt hs)]
        using hk i y
    calc
      ‖∫ y in Iic x, f i y‖ ≤ ∫ y in Iic x, ‖f i y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, ‖f i y‖ := setIntegral_le_integral (hi i).norm (.of_forall fun y => norm_nonneg _)
      _ ≤ ∫ y : ℝ, K * exteriorWeight y :=
        integral_mono (hi i).norm (integrable_exteriorFactor.const_mul K) hbound
      _ = K * ∫ y : ℝ, exteriorWeight y := integral_const_mul K _
  | succ n =>
    obtain ⟨K, hK, hk⟩ := hf.weighted n
    refine ⟨K, hK, fun i x => ?_⟩
    rw [iteratedDeriv_succ', he]
    simpa only [transportWeight, Nat.add_zero, ite_eq_right (Nat.succ_ne_zero _),
      ite_eq_right (show n + s ≠ 0 by omega)] using hk i x

private def transportMultiplier : ℂ := -1 / (2 * Complex.I)

private def transportCoefficients (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => q
  | n + 1 => fun x => transportMultiplier *
    (q x * leftPrimitive (fun t => q t * iteratedDeriv 2 (transportCoefficients q n) t) x)

private theorem transport_control {ι : Type*} (q : ι → ℝ → ℂ)
    (hq : TransportControl 0 q) (k : ℕ) :
    TransportControl 0 (fun i => transportCoefficients (q i) k) := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    have hprod := hq.mul (ih.shift 2)
    have hprim := hprod.primitive (by decide : 0 < 0 + (2 + 0))
    exact (hq.mul hprim).const_mul transportMultiplier

private def transportRight (q : ℝ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => transportMultiplier * ∫ t, q t * iteratedDeriv 2 (transportCoefficients q n) t

/-- The original left-normalized complex WKB transport coefficient. -/
def physicalPartnerTransport (l : ℕ) (z : ℝ) (k : ℕ) : ℝ → ℂ :=
  transportCoefficients (fun x => (physicalPartnerOpticalInverseRoot l z x : ℂ)) k

/-- The right-end constant of the original transport coefficient. -/
def physicalPartnerTransportRight (l : ℕ) (z : ℝ) (k : ℕ) : ℂ :=
  transportRight (fun x => (physicalPartnerOpticalInverseRoot l z x : ℂ)) k

@[simp] theorem physicalPartnerTransport_zero (l : ℕ) (z x : ℝ) :
    physicalPartnerTransport l z 0 x = (physicalPartnerOpticalInverseRoot l z x : ℂ) := rfl

theorem physicalPartnerTransport_succ (l : ℕ) (z : ℝ) (k : ℕ) (x : ℝ) :
    physicalPartnerTransport l z (k + 1) x =
      -(physicalPartnerOpticalInverseRoot l z x : ℂ) / (2 * Complex.I) *
        ∫ t in Iic x, (physicalPartnerOpticalInverseRoot l z t : ℂ) *
          iteratedDeriv 2 (physicalPartnerTransport l z k) t := by
  let q := (physicalPartnerOpticalInverseRoot l z x : ℂ)
  let P := ∫ t in Iic x, (physicalPartnerOpticalInverseRoot l z t : ℂ) *
    iteratedDeriv 2 (physicalPartnerTransport l z k) t
  change transportMultiplier * (q * P) = -q / (2 * Complex.I) * P
  unfold transportMultiplier
  ring

@[simp] theorem physicalPartnerTransportRight_zero (l : ℕ) (z : ℝ) :
    physicalPartnerTransportRight l z 0 = 1 := rfl

theorem physicalPartnerTransportRight_succ (l : ℕ) (z : ℝ) (k : ℕ) :
    physicalPartnerTransportRight l z (k + 1) =
      (-1 / (2 * Complex.I)) * ∫ t, (physicalPartnerOpticalInverseRoot l z t : ℂ) *
        iteratedDeriv 2 (physicalPartnerTransport l z k) t := rfl

private theorem transport_integrand {ι : Type*} (q : ι → ℝ → ℂ)
    (hq : TransportControl 0 q) (k : ℕ) (i : ι) :
    Integrable (fun t => q i t * iteratedDeriv 2 (transportCoefficients (q i) k) t) := by
  simpa only [iteratedDeriv_zero] using
    (hq.mul ((transport_control q hq k).shift 2)).integrable (n := 0) (by decide) i

private theorem transport_ends {ι : Type*} (q : ι → ℝ → ℂ)
    (hq : TransportControl 0 q) (i : ι) (k : ℕ)
    (hl : Tendsto (q i) atBot (𝓝 1)) (hr : Tendsto (q i) atTop (𝓝 1)) :
    Tendsto (transportCoefficients (q i) k) atBot (𝓝 (if k = 0 then 1 else 0)) ∧
      Tendsto (transportCoefficients (q i) k) atTop (𝓝 (transportRight (q i) k)) := by
  cases k with
  | zero => exact ⟨hl, hr⟩
  | succ k =>
    have hi := transport_integrand q hq k i
    have hb : Tendsto (leftPrimitive (fun t => q i t *
        iteratedDeriv 2 (transportCoefficients (q i) k) t)) atBot (𝓝 0) :=
      tendsto_integral_Iic_zero tendsto_id
    have ht : Tendsto (leftPrimitive (fun t => q i t *
        iteratedDeriv 2 (transportCoefficients (q i) k) t)) atTop
        (𝓝 (∫ t, q i t * iteratedDeriv 2 (transportCoefficients (q i) k) t)) :=
      primitive_limit hi
    constructor
    · simpa only [transportCoefficients, Nat.succ_ne_zero, ite_false, mul_zero] using
        (tendsto_const_nhds (x := transportMultiplier)).mul (hl.mul hb)
    · simpa only [transportCoefficients, transportRight, one_mul] using
        (tendsto_const_nhds (x := transportMultiplier)).mul (hr.mul ht)

private theorem iteratedDeriv_ofReal_transport {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  have hfx : ContDiffAt ℝ n f x := hf.contDiffAt.of_le (by simp)
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left hfx le_rfl
  exact congrArg (fun m : ℝ [×n]→L[ℝ] ℂ => m (fun _ => 1)) h

/-- Uniform sup bounds, Lebesgue L¹ bounds for the positive derivatives,
and the two end limits of a transport coefficient. -/
structure PhysicalPartnerTransportBounds (K : ℕ → ℝ) (f : ℝ → ℂ)
    (left right : ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  sup_norm : ∀ n x, ‖iteratedDeriv n f x‖ ≤ K n
  integrable : ∀ n > 0, Integrable (iteratedDeriv n f)
  integral_norm : ∀ n > 0, (∫ x : ℝ, ‖iteratedDeriv n f x‖) ≤ K n
  atBot_limit : Tendsto f atBot (𝓝 left)
  atTop_limit : Tendsto f atTop (𝓝 right)
  atBot_deriv_zero : ∀ n > 0, Tendsto (iteratedDeriv n f) atBot (𝓝 0)
  atTop_deriv_zero : ∀ n > 0, Tendsto (iteratedDeriv n f) atTop (𝓝 0)
  right_norm : ‖right‖ ≤ K 0

private theorem transport_weighted_limit (F : Filter ℝ) {f : ℝ → ℂ} {K : ℝ}
    (hw : Tendsto exteriorWeight F (𝓝 0))
    (hf : ∀ x, ‖f x‖ ≤ K * exteriorWeight x) : Tendsto f F (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun x => norm_nonneg _) hf
  simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hw

private theorem transport_bounds {ι : Type*} (q : ι → ℝ → ℂ) (hq : TransportControl 0 q)
    (hl : ∀ i, Tendsto (q i) atBot (𝓝 1)) (hr : ∀ i, Tendsto (q i) atTop (𝓝 1)) :
    ∃ K : ℕ → ℕ → ℝ, (∀ k n, 0 < K k n) ∧ ∀ k i,
      PhysicalPartnerTransportBounds (K k) (transportCoefficients (q i) k)
        (if k = 0 then 1 else 0) (transportRight (q i) k) := by
  choose A hA hA' using fun k n => (transport_control q hq k).weighted n
  let M : ℝ := max 1 (∫ x : ℝ, exteriorWeight x)
  let K : ℕ → ℕ → ℝ := fun k n => (A k n + 1) * M
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : (∫ x : ℝ, exteriorWeight x) ≤ M := le_max_right _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hpos (k n : ℕ) : 0 < A k n + 1 := add_pos_of_nonneg_of_pos (hA k n) zero_lt_one
  have hsup (k : ℕ) (i : ι) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv n (transportCoefficients (q i) k) x‖ ≤ K k n := by
    calc
      _ ≤ A k n * transportWeight (n + 0) x := hA' k n i x
      _ ≤ A k n := mul_le_of_le_one_right (hA k n) (transportWeight_le_one _ _)
      _ ≤ (A k n + 1) * M :=
        (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (hpos k n).le hM)
  refine ⟨K, fun k n => mul_pos (hpos k n) (zero_lt_one.trans_le hM), fun k i => ?_⟩
  have hjet (n : ℕ) (hn : 0 < n) (x : ℝ) :
      ‖iteratedDeriv n (transportCoefficients (q i) k) x‖ ≤ A k n * exteriorWeight x := by
    simpa only [Nat.add_zero, transportWeight, ite_eq_right (Nat.ne_of_gt hn)] using hA' k n i x
  have hi (n : ℕ) (hn : 0 < n) : Integrable (iteratedDeriv n (transportCoefficients (q i) k)) :=
    (transport_control q hq k).integrable (by simpa only [Nat.add_zero] using hn) i
  obtain ⟨hbot, htop⟩ := transport_ends q hq i k (hl i) (hr i)
  refine ⟨(transport_control q hq k).smooth i, hsup k i, hi, fun n hn => ?_, hbot, htop,
    fun n hn => transport_weighted_limit _ exteriorWeight_tendsto_atBot (hjet n hn),
    fun n hn => transport_weighted_limit _ exteriorWeight_tendsto_atTop (hjet n hn), ?_⟩
  · calc
      ∫ x : ℝ, ‖iteratedDeriv n (transportCoefficients (q i) k) x‖
          ≤ ∫ x : ℝ, A k n * exteriorWeight x :=
        integral_mono (hi n hn).norm (integrable_exteriorFactor.const_mul _) (hjet n hn)
      _ = A k n * ∫ x : ℝ, exteriorWeight x := integral_const_mul _ _
      _ ≤ (A k n + 1) * M :=
        (mul_le_mul_of_nonneg_left hM' (hA k n)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM₀)
  · exact le_of_tendsto htop.norm (.of_forall fun x => by
      simpa only [iteratedDeriv_zero] using hsup k i 0 x)

private theorem opticalSpeed_mul_q_sq (l : ℕ) {z x : ℝ}
    (ha : 0 < physicalPartnerOpticalSpeed l z x) :
    physicalPartnerOpticalSpeed l z x * physicalPartnerOpticalInverseRoot l z x *
      physicalPartnerOpticalInverseRoot l z x = 1 := by
  rw [physicalPartnerOpticalInverseRoot, mul_assoc, ← Real.rpow_add ha,
    show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
    Real.rpow_neg ha.le, Real.rpow_one, mul_inv_cancel₀ ha.ne']

private theorem transportMultiplier_identity : Complex.I * transportMultiplier * 2 = -1 := by
  unfold transportMultiplier
  field_simp [Complex.I_ne_zero]

/-- The initial coefficient solves the homogeneous transport equation. -/
theorem physicalPartnerTransport_zero_identity (l : ℕ) (z : ℝ)
    (hapos : ∀ x, 0 < physicalPartnerOpticalSpeed l z x)
    (ha : ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z))
    (hq : ContDiff ℝ ∞ (physicalPartnerOpticalInverseRoot l z)) (x : ℝ) :
    2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z 0) x +
      ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z 0 x = 0 := by
  let a := physicalPartnerOpticalSpeed l z
  let A (y : ℝ) : ℂ := a y
  let q (y : ℝ) : ℂ := physicalPartnerOpticalInverseRoot l z y
  have hA : HasDerivAt A ((deriv a x : ℝ) : ℂ) x :=
    (ha.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hqC : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hq
  have hqD : HasDerivAt q (deriv q x) x :=
    (hqC.differentiable (by simp) x).hasDerivAt
  have hunit (y : ℝ) : A y * q y * q y = 1 := by
    dsimp only [A, a, q]
    exact_mod_cast opticalSpeed_mul_q_sq l (hapos y)
  have hqne : q x ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (hapos x) _).ne'
  have hprod := ((hA.mul hqD).mul hqD).deriv
  have hconst : deriv (fun y => A y * q y * q y) x = 0 := by rw [funext hunit]; simp
  change 2 * A x * deriv q x + ((deriv a x : ℝ) : ℂ) * q x = 0
  apply (mul_eq_zero.mp ?_).resolve_right hqne
  calc
    (2 * A x * deriv q x + ((deriv a x : ℝ) : ℂ) * q x) * q x =
        (((deriv a x : ℝ) : ℂ) * q x + A x * deriv q x) * q x +
          A x * q x * deriv q x := by ring
    _ = 0 := hprod.symm.trans hconst

/-- The exact first-order transport equation on the whole tortoise line. -/
theorem physicalPartnerTransport_identity (l : ℕ) (z : ℝ) (k : ℕ)
    (hapos : ∀ x, 0 < physicalPartnerOpticalSpeed l z x)
    (ha : ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z))
    (hq : ContDiff ℝ ∞ (physicalPartnerOpticalInverseRoot l z))
    (hv : ContDiff ℝ ∞ (physicalPartnerTransport l z k))
    (hi : Integrable (fun t => (physicalPartnerOpticalInverseRoot l z t : ℂ) *
      iteratedDeriv 2 (physicalPartnerTransport l z k) t)) (x : ℝ) :
    Complex.I *
      (2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z (k + 1)) x +
       ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z (k + 1) x) =
      -iteratedDeriv 2 (physicalPartnerTransport l z k) x := by
  let a := physicalPartnerOpticalSpeed l z
  let A (y : ℝ) : ℂ := a y
  let q (y : ℝ) : ℂ := physicalPartnerOpticalInverseRoot l z y
  let v := physicalPartnerTransport l z k
  let P := leftPrimitive (fun t => q t * iteratedDeriv 2 v t)
  have hqC : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hq
  have hqD : HasDerivAt q (deriv q x) x :=
    (hqC.differentiable (by simp) x).hasDerivAt
  have hunit : A x * q x * q x = 1 := by
    dsimp only [A, a, q]
    exact_mod_cast opticalSpeed_mul_q_sq l (hapos x)
  have hrel : 2 * A x * deriv q x + ((deriv a x : ℝ) : ℂ) * q x = 0 :=
    physicalPartnerTransport_zero_identity l z hapos ha hq x
  have hP : HasDerivAt P (q x * iteratedDeriv 2 v x) x :=
    primitive_deriv hi (hqC.continuous.mul (hv.continuous_iteratedDeriv 2 (by simp))) x
  have hstep : physicalPartnerTransport l z (k + 1) = fun y =>
      transportMultiplier * (q y * P y) := rfl
  have hVD : deriv (fun y => transportMultiplier * (q y * P y)) x =
      transportMultiplier * (deriv q x * P x + q x * (q x * iteratedDeriv 2 v x)) :=
    ((hqD.mul hP).const_mul transportMultiplier).deriv
  change Complex.I * (2 * A x * deriv (physicalPartnerTransport l z (k + 1)) x +
    ((deriv a x : ℝ) : ℂ) * physicalPartnerTransport l z (k + 1) x) = -iteratedDeriv 2 v x
  rw [hstep, hVD]
  calc
    _ = Complex.I * transportMultiplier *
        ((2 * A x * deriv q x + ((deriv a x : ℝ) : ℂ) * q x) * P x +
          2 * (A x * q x * q x) * iteratedDeriv 2 v x) := by ring
    _ = (Complex.I * transportMultiplier * 2) * iteratedDeriv 2 v x := by
      rw [hrel, hunit]
      ring
    _ = -iteratedDeriv 2 v x := by rw [transportMultiplier_identity, neg_one_mul]

/-- The exact transport coefficients on the original physical scalar
window satisfy the transport equation and the stated bounds at all orders.
The order-dependent constants are uniform in degree, frequency, and dyad. -/
theorem physicalPartnerTransport_spec :
    ∃ K : ℕ → ℕ → ℝ, (∀ k n, 0 < K k n) ∧ ∀ C > (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊,
        ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
          (∀ k : ℕ, PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
            (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k)) ∧
          (∀ x, 2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z 0) x +
            ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z 0 x = 0) ∧
          ∀ (k : ℕ) (x : ℝ), Complex.I *
            (2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z (k + 1)) x +
             ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z (k + 1) x) =
            -iteratedDeriv 2 (physicalPartnerTransport l z k) x := by
  obtain ⟨B, hB, hopt⟩ := physicalPartnerOpticalJets
  let J := {p : ℕ × ℝ // ContDiff ℝ ∞ (physicalPartnerOpticalInverseRoot p.1 p.2) ∧
    ∀ n, PhysicalPartnerOpticalJetBounds (B n)
      (physicalPartnerOpticalJet n (physicalPartnerOpticalInverseRoot p.1 p.2))}
  let q (i : J) (x : ℝ) : ℂ := physicalPartnerOpticalInverseRoot i.val.1 i.val.2 x
  have hq : TransportControl 0 q := by
    refine ⟨fun i => Complex.ofRealCLM.contDiff.comp i.property.1, fun n => ?_⟩
    refine ⟨B n + 1, add_nonneg (hB n).le zero_le_one, fun i x => ?_⟩
    let Q := physicalPartnerOpticalInverseRoot i.val.1 i.val.2
    change ‖iteratedDeriv n (fun t => (Q t : ℂ)) x‖ ≤ (B n + 1) * transportWeight (n + 0) x
    rw [iteratedDeriv_ofReal_transport i.property.1, Complex.norm_real]
    have hj := (i.property.2 n).weighted x
    cases n with
    | zero =>
      have hv : ‖Q x - 1‖ ≤ B 0 := (hj.trans
        (mul_le_of_le_one_right (hB 0).le (exteriorWeight_le_one x)))
      simp only [transportWeight, Nat.zero_add, ↓reduceIte, mul_one, iteratedDeriv_zero]
      calc
        ‖Q x‖ = ‖(Q x - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖Q x - 1‖ + 1 := by simpa only [norm_one] using norm_add_le (Q x - 1) 1
        _ ≤ B 0 + 1 := add_le_add_left hv 1
    | succ n =>
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [physicalPartnerOpticalJet, hn, ite_false, sub_zero] at hj
      simp only [transportWeight, Nat.add_zero, hn, ite_false]
      exact hj.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (exteriorWeight_nonneg x))
  have hlim (i : J) :
      Tendsto (q i) atBot (𝓝 1) ∧ Tendsto (q i) atTop (𝓝 1) := by
    obtain ⟨hl, hr⟩ := (i.property.2 0).limits
    have hc := Complex.continuous_ofReal.tendsto (1 : ℝ)
    simp only [iteratedDeriv_zero, ↓reduceIte] at hl hr
    exact ⟨by simpa only [q, Function.comp_def, Complex.ofReal_one] using hc.comp hl,
      by simpa only [q, Function.comp_def, Complex.ofReal_one] using hc.comp hr⟩
  obtain ⟨K, hK, hkb⟩ := transport_bounds q hq (fun i => (hlim i).1) (fun i => (hlim i).2)
  refine ⟨K, hK, fun C hC => ?_⟩
  filter_upwards [hopt C hC] with j hj l hl z hz
  obtain ⟨hapos, ha, hqr, hjets⟩ := hj l hl z hz
  let i : J := ⟨(l, z), hqr, fun n => (hjets n).2⟩
  have hb (k : ℕ) : PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
      (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k) := hkb k i
  have hpos (y : ℝ) : 0 < physicalPartnerOpticalSpeed l z y :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hapos y)
  refine ⟨hb, physicalPartnerTransport_zero_identity l z hpos ha hqr, fun k x => ?_⟩
  exact physicalPartnerTransport_identity l z k hpos ha hqr (hb k).smooth
    (transport_integrand q hq k i) x

end QG.Scalar.Microscopic
