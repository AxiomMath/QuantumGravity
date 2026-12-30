import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransport
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! The left-normalized finite WKB trial wave for the original scalar
barrier. Its residual retains the last transport derivative exactly. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Microscopic

/-- The optical phase with zero left offset on the tortoise line. -/
def physicalPartnerOpticalPhase (l : ℕ) (z x : ℝ) : ℝ :=
  x + ∫ t in Iic x, physicalPartnerOpticalSpeed l z t - 1

/-- The right-end offset of the optical phase relative to the tortoise coordinate. -/
def physicalPartnerOpticalPhaseShift (l : ℕ) (z : ℝ) : ℝ :=
  ∫ t : ℝ, physicalPartnerOpticalSpeed l z t - 1

theorem physicalPartnerOpticalPhase_hasDerivAt (l : ℕ) (z : ℝ)
    (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1)) (x : ℝ) :
    HasDerivAt (physicalPartnerOpticalPhase l z) (physicalPartnerOpticalSpeed l z x) x := by
  unfold physicalPartnerOpticalPhase
  refine ((hasDerivAt_id x).add (primitive_deriv hi (ha.sub continuous_const) x)).congr_deriv ?_
  simp

theorem physicalPartnerOpticalPhase_limits (l : ℕ) (z : ℝ)
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1)) :
    Tendsto (fun x => physicalPartnerOpticalPhase l z x - x) atBot (𝓝 0) ∧
    Tendsto (fun x => physicalPartnerOpticalPhase l z x - x) atTop
      (𝓝 (physicalPartnerOpticalPhaseShift l z)) := by
  have he : (fun x => physicalPartnerOpticalPhase l z x - x) =
      fun x => ∫ t in Iic x, physicalPartnerOpticalSpeed l z t - 1 := by
    funext x
    simp [physicalPartnerOpticalPhase]
  rw [he]
  exact ⟨tendsto_integral_Iic_zero tendsto_id, primitive_limit hi⟩

private def trialProfile (l : ℕ) (z : ℝ) (N n : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ range (N + 1), (z : ℂ)⁻¹ ^ k * iteratedDeriv n (physicalPartnerTransport l z k) x

private def trialProfileRight (l : ℕ) (z : ℝ) (N : ℕ) : ℂ :=
  ∑ k ∈ range (N + 1), (z : ℂ)⁻¹ ^ k * physicalPartnerTransportRight l z k

private def trialCarrier (l : ℕ) (z x : ℝ) : ℂ :=
  cis (z * physicalPartnerOpticalPhase l z x)

/-- The finite left-normalized WKB trial wave. -/
def physicalPartnerTrialWave (l : ℕ) (z : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  trialProfile l z N 0 x * trialCarrier l z x

/-- The coefficient of the forward plane wave at the right end. -/
def physicalPartnerTrialAmplitude (l : ℕ) (z : ℝ) (N : ℕ) : ℂ :=
  trialProfileRight l z N * cis (z * physicalPartnerOpticalPhaseShift l z)

/-- The exact oscillator residual of the finite trial wave. -/
def physicalPartnerTrialResidual (l : ℕ) (z : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  (z : ℂ)⁻¹ ^ N * iteratedDeriv 2 (physicalPartnerTransport l z N) x * trialCarrier l z x

private theorem trialProfile_hasDerivAt (l : ℕ) (z : ℝ) (N n : ℕ)
    (hs : ∀ k, ContDiff ℝ ∞ (physicalPartnerTransport l z k)) (x : ℝ) :
    HasDerivAt (trialProfile l z N n) (trialProfile l z N (n + 1) x) x := by
  unfold trialProfile
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hd := (hs k).differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top n)
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt.const_mul _

private theorem trialCarrier_hasDerivAt (l : ℕ) (z : ℝ)
    (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1)) (x : ℝ) :
    HasDerivAt (trialCarrier l z)
      (Complex.I * (z : ℂ) * (physicalPartnerOpticalSpeed l z x : ℂ) * trialCarrier l z x) x := by
  have hd := (hasDerivAt_cis z (physicalPartnerOpticalPhase l z x)).scomp x
    (physicalPartnerOpticalPhase_hasDerivAt l z ha hi x)
  change HasDerivAt ((fun y => cis (z * y)) ∘ physicalPartnerOpticalPhase l z) _ x
  refine hd.congr_deriv ?_
  rw [Complex.real_smul]
  unfold trialCarrier
  ring

theorem physicalPartnerTrialWave_hasDerivAt (l : ℕ) (z : ℝ) (N : ℕ)
    (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1))
    (hs : ∀ k, ContDiff ℝ ∞ (physicalPartnerTransport l z k)) (x : ℝ) :
    HasDerivAt (physicalPartnerTrialWave l z N)
      ((trialProfile l z N 1 x + Complex.I * (z : ℂ) *
        (physicalPartnerOpticalSpeed l z x : ℂ) * trialProfile l z N 0 x) * trialCarrier l z x) x := by
  have hd := (trialProfile_hasDerivAt l z N 0 hs x).mul (trialCarrier_hasDerivAt l z ha hi x)
  exact hd.congr_deriv (by ring)

private theorem trialProfile_residual (l : ℕ) {z : ℝ} (hz : z ≠ 0)
    (N : ℕ) (x : ℝ)
    (hbase : 2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z 0) x +
      ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z 0 x = 0)
    (hstep : ∀ k : ℕ, Complex.I *
      (2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z (k + 1)) x +
       ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z (k + 1) x) =
      -iteratedDeriv 2 (physicalPartnerTransport l z k) x) :
    trialProfile l z N 2 x + (z : ℂ) * (Complex.I *
      (2 * (physicalPartnerOpticalSpeed l z x : ℂ) * trialProfile l z N 1 x +
       ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * trialProfile l z N 0 x)) =
      (z : ℂ)⁻¹ ^ N * iteratedDeriv 2 (physicalPartnerTransport l z N) x := by
  let a := (physicalPartnerOpticalSpeed l z x : ℂ)
  let a' := ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ)
  let v := physicalPartnerTransport l z
  let P (k n : ℕ) := trialProfile l z k n x
  change P N 2 + (z : ℂ) * (Complex.I * (2 * a * P N 1 + a' * P N 0)) =
    (z : ℂ)⁻¹ ^ N * iteratedDeriv 2 (v N) x
  induction N with
  | zero =>
    simp only [P, trialProfile, Nat.zero_add, sum_range_one, pow_zero, one_mul,
      iteratedDeriv_one, iteratedDeriv_zero]
    change iteratedDeriv 2 (v 0) x + (z : ℂ) *
      (Complex.I * (2 * a * deriv (v 0) x + a' * v 0 x)) = iteratedDeriv 2 (v 0) x
    rw [hbase, mul_zero, mul_zero, add_zero]
  | succ N ih =>
    have hsum (n : ℕ) : P (N + 1) n =
        P N n + (z : ℂ)⁻¹ ^ (N + 1) * iteratedDeriv n (v (N + 1)) x := by
      simp only [P, trialProfile, sum_range_succ, v]
    have hscale : (z : ℂ) * (z : ℂ)⁻¹ ^ (N + 1) = (z : ℂ)⁻¹ ^ N := by
      rw [pow_succ, mul_comm ((z : ℂ)⁻¹ ^ N), ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz), one_mul]
    rw [hsum 2, hsum 1, hsum 0, iteratedDeriv_one, iteratedDeriv_zero]
    calc
      _ = (P N 2 + (z : ℂ) * (Complex.I * (2 * a * P N 1 + a' * P N 0))) +
          (z : ℂ)⁻¹ ^ (N + 1) * iteratedDeriv 2 (v (N + 1)) x +
          ((z : ℂ) * (z : ℂ)⁻¹ ^ (N + 1)) *
            (Complex.I * (2 * a * deriv (v (N + 1)) x + a' * v (N + 1) x)) := by ring
      _ = _ := by rw [ih, hscale, hstep]; ring

private theorem optical_eikonal (l : ℕ) {z : ℝ} (hz : z ≠ 0) (x : ℝ)
    (hpos : 0 < physicalPartnerOpticalSpeed l z x) :
    (physicalPartnerOpticalSpeed l z x : ℂ) ^ 2 * (z : ℂ) ^ 2 =
      (z : ℂ) ^ 2 - (radialPotential (centrifugal l) 2 x : ℂ) := by
  have hr : 0 < 1 - radialPotential (centrifugal l) 2 x / z ^ 2 := Real.sqrt_pos.mp hpos
  have he : physicalPartnerOpticalSpeed l z x ^ 2 * z ^ 2 =
      z ^ 2 - radialPotential (centrifugal l) 2 x := by
    rw [physicalPartnerOpticalSpeed, Real.sq_sqrt hr.le]
    field_simp [hz]
  exact_mod_cast he

/-- The residual in the second-order oscillator form, with the original
untapered potential and the last coefficient derivative. -/
theorem physicalPartnerTrialWave_residual (l : ℕ) {z : ℝ} (hz : z ≠ 0) (N : ℕ)
    (ha : ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z))
    (hapos : ∀ x, 0 < physicalPartnerOpticalSpeed l z x)
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1))
    (hs : ∀ k, ContDiff ℝ ∞ (physicalPartnerTransport l z k))
    (hbase : ∀ x, 2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z 0) x +
      ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z 0 x = 0)
    (hstep : ∀ (k : ℕ) (x : ℝ), Complex.I *
      (2 * (physicalPartnerOpticalSpeed l z x : ℂ) * deriv (physicalPartnerTransport l z (k + 1)) x +
       ((deriv (physicalPartnerOpticalSpeed l z) x : ℝ) : ℂ) * physicalPartnerTransport l z (k + 1) x) =
      -iteratedDeriv 2 (physicalPartnerTransport l z k) x) (x : ℝ) :
    HasDerivAt (deriv (physicalPartnerTrialWave l z N))
      (((radialPotential (centrifugal l) 2 x : ℂ) - (z : ℂ)^2) * physicalPartnerTrialWave l z N x +
        physicalPartnerTrialResidual l z N x) x := by
  let a := physicalPartnerOpticalSpeed l z
  let P (n : ℕ) := trialProfile l z N n
  let W := trialCarrier l z
  let I := Complex.I
  have hp (n : ℕ) : HasDerivAt (P n) (P (n + 1) x) x :=
    trialProfile_hasDerivAt l z N n hs x
  have hw : HasDerivAt W (I * (z : ℂ) * (a x : ℂ) * W x) x :=
    trialCarrier_hasDerivAt l z ha.continuous hi x
  have hd := ((ha.differentiable (by simp) x).hasDerivAt.ofReal_comp).const_mul (I * (z : ℂ))
  rw [show deriv (physicalPartnerTrialWave l z N) = (fun y =>
    (P 1 y + I * (z : ℂ) * (a y : ℂ) * P 0 y) * W y) from
      funext fun y => (physicalPartnerTrialWave_hasDerivAt l z N ha.continuous hi hs y).deriv]
  refine (((hp 1).add (hd.mul (hp 0))).mul hw).congr_deriv ?_
  have hP := trialProfile_residual l hz N x (hbase x) (fun k => hstep k x)
  have he := optical_eikonal l hz x (hapos x)
  change (P 2 x + ((I * (z : ℂ) * ((deriv a x : ℝ) : ℂ)) * P 0 x +
      (I * (z : ℂ) * (a x : ℂ)) * P 1 x)) * W x +
      (P 1 x + I * (z : ℂ) * (a x : ℂ) * P 0 x) *
        (I * (z : ℂ) * (a x : ℂ) * W x) =
      (((radialPotential (centrifugal l) 2 x : ℂ) - (z : ℂ)^2) * (P 0 x * W x)) +
        (z : ℂ)⁻¹ ^ N * iteratedDeriv 2 (physicalPartnerTransport l z N) x * W x
  calc
    _ = (P 2 x + (z : ℂ) * (I * (2 * (a x : ℂ) * P 1 x +
          ((deriv a x : ℝ) : ℂ) * P 0 x))) * W x +
        I ^ 2 * ((a x : ℂ) ^ 2 * (z : ℂ) ^ 2) * (P 0 x * W x) := by ring
    _ = _ := by
      change trialProfile l z N 2 x + _ = _ at hP
      change (a x : ℂ)^2 * (z : ℂ)^2 = _ at he
      rw [show I ^ 2 = -1 from Complex.I_sq, he]
      change (trialProfile l z N 2 x + _) * _ + _ = _
      rw [hP]
      ring

private theorem cis_smooth_trial : ContDiff ℝ ∞ cis :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem trialCarrier_split (l : ℕ) (z x : ℝ) :
    trialCarrier l z x =
      cis (z * (physicalPartnerOpticalPhase l z x - x)) * cis (z * x) := by
  rw [trialCarrier, show z * physicalPartnerOpticalPhase l z x =
      z * (physicalPartnerOpticalPhase l z x - x) + z * x by ring]
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem trialWave_asymptote_of_limits (l : ℕ) (z : ℝ) (N : ℕ) (F : Filter ℝ)
    (a : ℝ) (b : ℂ)
    (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1))
    (hs : ∀ k, ContDiff ℝ ∞ (physicalPartnerTransport l z k))
    (hA : Tendsto (physicalPartnerOpticalSpeed l z) F (𝓝 1))
    (hφ : Tendsto (fun x => physicalPartnerOpticalPhase l z x - x) F (𝓝 a))
    (hP : Tendsto (trialProfile l z N 0) F (𝓝 b))
    (hP' : Tendsto (trialProfile l z N 1) F (𝓝 0)) :
    asymptote (physicalPartnerTrialWave l z N) z F (b * cis (z * a)) 0 := by
  let P (n : ℕ) := trialProfile l z N n
  let g (x : ℝ) := cis (z * (physicalPartnerOpticalPhase l z x - x))
  let A := b * cis (z * a)
  have hg : Tendsto g F (𝓝 (cis (z * a))) :=
    (cis_smooth_trial.continuous.tendsto _).comp (hφ.const_mul z)
  have hzero : Tendsto (fun x => P 0 x * g x - A) F (𝓝 0) := by
    simpa only [A, sub_self] using (hP.mul hg).sub_const A
  have hA' : Tendsto (fun x => (physicalPartnerOpticalSpeed l z x : ℂ)) F (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hA
  let J : ℂ := Complex.I * (z : ℂ)
  have hvel : Tendsto (fun x => P 1 x + J * (physicalPartnerOpticalSpeed l z x : ℂ) * P 0 x)
      F (𝓝 (J * b)) := by
    simpa only [mul_one, zero_add] using hP'.add ((hA'.const_mul J).mul hP)
  have hvel_zero : Tendsto (fun x =>
      (P 1 x + J * (physicalPartnerOpticalSpeed l z x : ℂ) * P 0 x) * g x - A * J) F (𝓝 0) := by
    have hlim : J * b * cis (z * a) - A * J = 0 := by dsimp only [A]; ring
    simpa only [hlim] using (hvel.mul hg).sub_const (A * J)
  have bounded : IsBoundedUnder (· ≤ ·) F (norm ∘ fun x => cis (z * x)) :=
    isBoundedUnder_of ⟨1, fun x => (norm_cis (z * x)).le⟩
  refine ⟨(hzero.zero_mul_isBoundedUnder_le bounded).congr' (.of_forall fun x => ?_),
    (hvel_zero.zero_mul_isBoundedUnder_le bounded).congr' (.of_forall fun x => ?_)⟩
  · change (P 0 x * g x - A) * cis (z * x) =
      physicalPartnerTrialWave l z N x - A * cis (z * x) - 0 * cis (-z * x)
    rw [physicalPartnerTrialWave, trialCarrier_split]
    dsimp only [P, g]
    ring
  · have hd := (((physicalPartnerTrialWave_hasDerivAt l z N ha hi hs x).sub
      ((hasDerivAt_cis z x).const_mul A)).sub ((hasDerivAt_cis (-z) x).const_mul 0)).deriv
    change _ = deriv ((physicalPartnerTrialWave l z N - fun y => A * cis (z * y)) -
      fun y => 0 * cis (-z * y)) x
    rw [hd, trialCarrier_split]
    dsimp only [g, P, J]
    ring

private theorem trialProfile_left (l : ℕ) (z : ℝ) (N : ℕ) {K : ℕ → ℕ → ℝ}
    (h : ∀ k, PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
      (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k)) :
    Tendsto (trialProfile l z N 0) atBot (𝓝 1) := by
  have hl := tendsto_finsetSum (range (N + 1)) fun k _ =>
    ((h k).atBot_limit.const_mul ((z : ℂ)⁻¹ ^ k))
  unfold trialProfile
  simpa [iteratedDeriv_zero, sum_range_succ'] using hl

private theorem trialProfile_right (l : ℕ) (z : ℝ) (N : ℕ) {K : ℕ → ℕ → ℝ}
    (h : ∀ k, PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
      (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k)) :
    Tendsto (trialProfile l z N 0) atTop (𝓝 (trialProfileRight l z N)) := by
  unfold trialProfile trialProfileRight
  simpa only [iteratedDeriv_zero] using
    tendsto_finsetSum (range (N + 1)) fun k _ =>
      ((h k).atTop_limit.const_mul ((z : ℂ)⁻¹ ^ k))

private theorem trialProfile_deriv_zero (l : ℕ) (z : ℝ) (N : ℕ) (F : Filter ℝ)
    (h : ∀ k : ℕ, Tendsto (iteratedDeriv 1 (physicalPartnerTransport l z k)) F (𝓝 0)) :
    Tendsto (trialProfile l z N 1) F (𝓝 0) := by
  unfold trialProfile
  simpa only [mul_zero, sum_const_zero] using
    tendsto_finsetSum (range (N + 1)) fun k _ => (h k).const_mul ((z : ℂ)⁻¹ ^ k)

/-- The trial wave has unit left incident amplitude and just one
forward component at the right end in the BH asymptote convention. -/
theorem physicalPartnerTrialWave_asymptotes (l : ℕ) (z : ℝ) (N : ℕ)
    {K : ℕ → ℕ → ℝ} {B : ℝ} (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hA : PhysicalPartnerOpticalJetBounds B
      (physicalPartnerOpticalJet 0 (physicalPartnerOpticalSpeed l z)))
    (h : ∀ k, PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
      (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k)) :
    asymptote (physicalPartnerTrialWave l z N) z atBot 1 0 ∧
      asymptote (physicalPartnerTrialWave l z N) z atTop (physicalPartnerTrialAmplitude l z N) 0 := by
  have hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1) := hA.integrable
  obtain ⟨hφl, hφr⟩ := physicalPartnerOpticalPhase_limits l z hi
  obtain ⟨hal, har⟩ := hA.limits
  simp only [iteratedDeriv_zero, ↓reduceIte] at hal har
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero, cis, Complex.ofReal_zero, Complex.exp_zero, mul_one] using
      trialWave_asymptote_of_limits l z N atBot 0 1 ha hi (fun k => (h k).smooth) hal hφl
        (trialProfile_left l z N h)
        (trialProfile_deriv_zero l z N atBot fun k => (h k).atBot_deriv_zero 1 Nat.one_pos)
  · exact trialWave_asymptote_of_limits l z N atTop (physicalPartnerOpticalPhaseShift l z)
      (trialProfileRight l z N) ha hi (fun k => (h k).smooth) har hφr
      (trialProfile_right l z N h)
      (trialProfile_deriv_zero l z N atTop fun k => (h k).atTop_deriv_zero 1 Nat.one_pos)

private theorem trialWave_smooth (l : ℕ) (z : ℝ) (N : ℕ)
    (ha : ContDiff ℝ ∞ (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1))
    (hs : ∀ k, ContDiff ℝ ∞ (physicalPartnerTransport l z k)) :
    ContDiff ℝ ∞ (physicalPartnerTrialWave l z N) := by
  have hd (x : ℝ) := physicalPartnerOpticalPhase_hasDerivAt l z ha.continuous hi x
  have hp : ContDiff ℝ ∞ (physicalPartnerOpticalPhase l z) := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [show deriv (physicalPartnerOpticalPhase l z) = physicalPartnerOpticalSpeed l z from
      funext fun x => (hd x).deriv]
    exact ha
  have hW : ContDiff ℝ ∞ (trialCarrier l z) :=
    cis_smooth_trial.comp (contDiff_const.mul hp)
  have hP : ContDiff ℝ ∞ (trialProfile l z N 0) := by
    unfold trialProfile
    simp only [iteratedDeriv_zero]
    exact ContDiff.sum fun k _ => contDiff_const.mul (hs k)
  exact hP.mul hW

private theorem trialResidual_L1 (l : ℕ) {z : ℝ} (hz : 0 < z) (N : ℕ)
    {K : ℕ → ℝ}
    (h : PhysicalPartnerTransportBounds K (physicalPartnerTransport l z N)
      (if N = 0 then 1 else 0) (physicalPartnerTransportRight l z N))
    (ha : Continuous (physicalPartnerOpticalSpeed l z))
    (hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1)) :
    Integrable (physicalPartnerTrialResidual l z N) ∧
      (∫ x : ℝ, ‖physicalPartnerTrialResidual l z N x‖) ≤ K 2 / z ^ N := by
  have hc : Continuous (trialCarrier l z) :=
    continuous_iff_continuousAt.mpr fun x => (trialCarrier_hasDerivAt l z ha hi x).continuousAt
  have hp := h.smooth.continuous_iteratedDeriv 2 (by simp)
  have he (x : ℝ) : ‖physicalPartnerTrialResidual l z N x‖ =
      (z ^ N)⁻¹ * ‖iteratedDeriv 2 (physicalPartnerTransport l z N) x‖ := by
    simp [physicalPartnerTrialResidual, trialCarrier, norm_pow, norm_cis,
      Complex.norm_real, Real.norm_of_nonneg hz.le, inv_pow]
  have hf := (h.integrable 2 (by decide)).norm.const_mul ((z ^ N)⁻¹)
  refine ⟨hf.mono' ((continuous_const.mul hp).mul hc).aestronglyMeasurable
    (.of_forall fun x => (he x).le), ?_⟩
  simp_rw [he, integral_const_mul]
  rw [div_eq_mul_inv, mul_comm (K 2)]
  exact mul_le_mul_of_nonneg_left (h.integral_norm 2 (by decide)) (by positivity)

private theorem trialAmplitude_lower (l : ℕ) {z : ℝ} (hz : 1 ≤ z) (N : ℕ)
    {K : ℕ → ℕ → ℝ}
    (h : ∀ k, PhysicalPartnerTransportBounds (K k) (physicalPartnerTransport l z k)
      (if k = 0 then 1 else 0) (physicalPartnerTransportRight l z k))
    (hsize : 2 * (∑ k ∈ range N, K (k + 1) 0) ≤ z) :
    1 / 2 ≤ ‖physicalPartnerTrialAmplitude l z N‖ := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hnorm : ‖(z : ℂ)⁻¹‖ = z⁻¹ := by simp [Complex.norm_real, Real.norm_of_nonneg hz₀.le]
  have hnorm' : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  have he : trialProfileRight l z N - 1 =
      ∑ k ∈ range N, (z : ℂ)⁻¹ ^ (k + 1) * physicalPartnerTransportRight l z (k + 1) := by
    simp [trialProfileRight, sum_range_succ']
  have hclose : ‖trialProfileRight l z N - 1‖ ≤ 1 / 2 := by
    rw [he]
    calc
      _ ≤ ∑ k ∈ range N, z⁻¹ * K (k + 1) 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have hk0 := (norm_nonneg _).trans (h (k + 1)).right_norm
        have hp : (z⁻¹) ^ (k + 1) ≤ z⁻¹ := by
          rw [pow_succ]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hz₀.le)
            (pow_le_one₀ (inv_nonneg.mpr hz₀.le) hnorm')
        rw [norm_mul, norm_pow, hnorm]
        exact mul_le_mul hp (h (k + 1)).right_norm (norm_nonneg _) (inv_nonneg.mpr hz₀.le)
      _ = z⁻¹ * (∑ k ∈ range N, K (k + 1) 0) := (Finset.mul_sum ..).symm
      _ ≤ 1 / 2 := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_iff₀ hz₀).2 (by linarith)
  have htriangle := norm_sub_le (trialProfileRight l z N) (trialProfileRight l z N - 1)
  rw [sub_sub_cancel, norm_one] at htriangle
  rw [physicalPartnerTrialAmplitude, norm_mul, norm_cis, mul_one]
  linarith

/-- The trial-wave data on the original physical high-frequency window. -/
structure PhysicalPartnerTrialWaveData (l : ℕ) (z : ℝ) (N : ℕ) (R : ℝ) : Prop where
  frequency_pos : 0 < z
  speed_lower : ∀ x, 1 / 2 ≤ physicalPartnerOpticalSpeed l z x
  phase_deriv : ∀ x, HasDerivAt (physicalPartnerOpticalPhase l z) (physicalPartnerOpticalSpeed l z x) x
  phase_left : Tendsto (fun x => physicalPartnerOpticalPhase l z x - x) atBot (𝓝 0)
  phase_right : Tendsto (fun x => physicalPartnerOpticalPhase l z x - x) atTop
    (𝓝 (physicalPartnerOpticalPhaseShift l z))
  wave_smooth : ContDiff ℝ ∞ (physicalPartnerTrialWave l z N)
  residual_equation : ∀ x, HasDerivAt (deriv (physicalPartnerTrialWave l z N))
    (((radialPotential (centrifugal l) 2 x : ℂ) - (z : ℂ)^2) * physicalPartnerTrialWave l z N x +
      physicalPartnerTrialResidual l z N x) x
  residual_integrable : Integrable (physicalPartnerTrialResidual l z N)
  residual_norm : (∫ x : ℝ, ‖physicalPartnerTrialResidual l z N x‖) ≤ R / z ^ N
  inWave : asymptote (physicalPartnerTrialWave l z N) z atBot 1 0
  outWave : asymptote (physicalPartnerTrialWave l z N) z atTop (physicalPartnerTrialAmplitude l z N) 0
  amplitude_lower : 1 / 2 ≤ ‖physicalPartnerTrialAmplitude l z N‖

/-- At sufficiently large dyads the original physical window is above
the frequency floor for this trial order. The residual L¹ bound and
invertible outgoing amplitude are uniform there. -/
theorem physicalPartnerTrialWave_spec (N : ℕ) :
    ∃ Z ≥ (1 : ℝ), ∃ R > (0 : ℝ), ∀ C > (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊,
        ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
          Z ≤ z ∧ PhysicalPartnerTrialWaveData l z N R := by
  obtain ⟨B, _, hopt⟩ := physicalPartnerOpticalJets
  obtain ⟨K, hK, htransport⟩ := physicalPartnerTransport_spec
  let S := ∑ k ∈ range N, K (k + 1) 0
  let Z : ℝ := max 1 (2 * S)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hZs : 2 * S ≤ Z := le_max_right _ _
  refine ⟨Z, hZ, K N 2, hK N 2, fun C hC => ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrpow : Tendsto (fun j => r j ^ (13/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13/10)).comp hr
  filter_upwards [hopt C hC, htransport C hC, hrpow.eventually_ge_atTop (Z * C)]
    with j hopt' htr hfloor l hl z hz
  obtain ⟨haspeed, ha, _, hoptjets⟩ := hopt' l hl z hz
  obtain ⟨ht, hbase, hstep⟩ := htr l hl z hz
  have hZz : Z ≤ z := ((le_div_iff₀ (zero_lt_one.trans hC)).2 hfloor).trans hz.1.le
  have hz₀ : 0 < z := zero_lt_one.trans_le (hZ.trans hZz)
  have ha₀ (y : ℝ) : 0 < physicalPartnerOpticalSpeed l z y :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (haspeed y)
  have hA := (hoptjets 0).1
  have hi : Integrable (fun y => physicalPartnerOpticalSpeed l z y - 1) := hA.integrable
  have hs (k : ℕ) := (ht k).smooth
  obtain ⟨hφl, hφr⟩ := physicalPartnerOpticalPhase_limits l z hi
  obtain ⟨hin, hout⟩ := physicalPartnerTrialWave_asymptotes l z N ha.continuous hA ht
  obtain ⟨hRi, hRn⟩ := trialResidual_L1 l hz₀ N (ht N) ha.continuous hi
  exact ⟨hZz, hz₀, haspeed, physicalPartnerOpticalPhase_hasDerivAt l z ha.continuous hi,
    hφl, hφr, trialWave_smooth l z N ha hi hs,
    physicalPartnerTrialWave_residual l hz₀.ne' N ha ha₀ hi hs hbase hstep,
    hRi, hRn, hin, hout, trialAmplitude_lower l (hZ.trans hZz) N ht (hZs.trans hZz)⟩

end QG.Scalar.Microscopic
