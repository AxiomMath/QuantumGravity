import QG.Scalar.Laboratory.Newton.Flow.NewtonRemainderNeighbourhood
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
import QG.Scalar.Fields.Newton.Angular.NewtonDensityLimit

/-! Small density on the literal Taylor cutoff at a bounded dilated input. -/

noncomputable section

open Filter
open scoped ENNReal NNReal Topology
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Scattering QG.Scalar.Laboratory

namespace QG.Scalar.Dynamics.Einstein

open private inverseShear inverseShear_hasFDerivAt strongFree
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private abbrev E := ↥freeSpace

private theorem opening_remainder_control (c : Constants) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
      (∀ x : E, ‖x‖ ≤ r → |trialEinsteinPhysicalRemainder c x| ≤ B*‖x‖^3) ∧
      (∀ η > (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : E, ‖x‖ ≤ r →
        |remainderCut c N x-trialEinsteinPhysicalRemainder c x| ≤ η) := by
  let F := trialEinsteinPhysicalRemainder c
  obtain ⟨p, R, hSeries⟩ := trialEinsteinPhysicalRemainder_analytic c
  obtain ⟨s, hs₀, hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hSeries.r_pos
  have hs : 0 < (s:ℝ) := by exact_mod_cast hs₀
  let D := Metric.ball (0:E) (s:ℝ)
  have hUniform : TendstoUniformlyOn (fun n z => p.partialSum n z) F atTop D := by
    simpa only [zero_add,F,D] using hSeries.tendstoUniformlyOn hsR
  have hIndex : Tendsto (fun n : ℕ => n+2+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 2)
  have hPartial : TendstoUniformlyOn (fun n z => p.partialSum (n+2+1) z) F atTop D :=
    fun U hU => hIndex.eventually (hUniform U hU)
  have hCut : TendstoUniformlyOn (fun n z => remainderCut c n z) F atTop D := by
    simpa only [remainderCut,trialTaylorCutoff,trialTaylorCoeff_eq hSeries,
      FormalMultilinearSeries.partialSum] using hPartial
  obtain ⟨r₀,B,hr₀,hB,hBounds⟩ := remainder_bounds c
  let r := min r₀ (s/2)
  have hBall (x : E) (hx : ‖x‖ ≤ r) : x ∈ D := by
    change dist x 0 < s
    rw [dist_zero_right]
    exact (hx.trans (min_le_right _ _)).trans_lt (half_lt_self hs)
  refine ⟨r,B,lt_min hr₀ (half_pos hs),hB,?_,?_⟩
  · intro x hx
    exact le_of_tendsto (hCut.tendsto_at (hBall x hx)).abs
      (Eventually.of_forall fun N => (hBounds N x (hx.trans (min_le_left _ _))).1)
  · intro η hη
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hCut η hη)
    refine ⟨N₀,fun N hN x hx => ?_⟩
    have h := hN₀ N hN x (hBall x hx)
    rw [dist_comm,Real.dist_eq] at h
    exact h.le

/-- A fixed strong neighbourhood and a sufficiently compressed trial input
make its density small, uniformly at every later cutoff and small bias. -/
theorem opening_density_small (c : Constants) :
    ∃ r > (0:ℝ), ∀ {M ε:ℝ}, 0 < M → 0 < ε →
      ∃ (t:ℝ) (ht:1 ≤ t) (N₀:ℕ) (δ:ℝ), 0 < δ ∧
      ∀ {N:ℕ} {β:ℝ} {x:↥freeSpace}, N₀ ≤ N → 0 ≤ β → β ≤ δ → ‖x‖ ≤ r →
        ‖newtonPhaseDilation (inv_pos.mpr (zero_lt_one.trans_le ht)) x‖ ≤ M / Real.sqrt t →
        |trialEinsteinDensity c N β x| ≤ ε := by
  obtain ⟨r₀,B,hr₀,hB,hR,hCut⟩ := opening_remainder_control c
  let R := (einsteinStationary c).radius
  have hR₀ : 0 < R := (einsteinStationary c).positive
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let a := (R/6)^2/c.mass
  have ha : 0 < a := by dsimp only [a]; positivity
  have hRoot : Real.sqrt (c.mass*a) = R/6 := by
    rw [show c.mass*a = (R/6)^2 by dsimp only [a]; field_simp, Real.sqrt_sq (by positivity)]
  have hCal : 3*Real.sqrt (c.mass*a) < (einsteinStationary c).radius := by
    rw [hRoot]
    change 3*(R/6) < R
    linarith only [hR₀]
  have hZero : inverseShear c (0:E) = 0 := by simp [inverseShear]
  have hInv := (inverseShear_hasFDerivAt c (0:E)).continuousAt
  have hStrongAt : ContinuousAt
      (fun y : E => Real.sqrt (Fintype.card Component)*‖inverseShear c y‖) 0 :=
    continuousAt_const.mul hInv.norm
  have hStrong : ∀ᶠ y : E in 𝓝 0,
      Real.sqrt (Fintype.card Component)*‖inverseShear c y‖ < Real.sqrt (c.mass*a)/4 :=
    hStrongAt.eventually_lt continuousAt_const (by
      simp only [hZero,norm_zero,mul_zero]
      positivity)
  have hWeakAt : ContinuousAt (fun y : E => weakNorm (inverseShear c y)) 0 :=
    (weakHilbert.continuous.continuousAt.comp hInv).norm
  have hWeak : ∀ᶠ y : E in 𝓝 0, weakNorm (inverseShear c y)^2 < 2*(c.mass*a) :=
    (hWeakAt.pow 2).eventually_lt continuousAt_const (by
      change weakNorm (inverseShear c (0:E))^2 < 2*(c.mass*a)
      rw [hZero,show weakNorm (0:E) = 0 by simp [weakNorm],zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity)
  obtain ⟨s,hs,hNear⟩ := Metric.eventually_nhds_iff.mp (hStrong.and hWeak)
  let r := min 1 (min r₀ (s/2))
  have hr : 0 < r := lt_min zero_lt_one (lt_min hr₀ (half_pos hs))
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrR : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : r < s := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs)
  have hLocal (x : E) (hx : ‖x‖ ≤ r) :
      Real.sqrt (Fintype.card Component)*‖inverseShear c x‖ < Real.sqrt (c.mass*a)/4 ∧
        weakNorm (inverseShear c x)^2 < 2*(c.mass*a) :=
    hNear (by simpa only [dist_zero_right] using hx.trans_lt hrs)
  refine ⟨r,hr,?_⟩
  intro M ε hM hε
  let G := (1+‖weakHilbert‖)^2
  have hG : 0 < G := by dsimp only [G]; positivity
  let η := ε/(3*G)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨N₀,hN₀⟩ := hCut η hη
  let u := max 1 (max (M/r) (B*M^3/η))
  have hu₁ : 1 ≤ u := le_max_left _ _
  have hu := zero_lt_one.trans_le hu₁
  let t := u^2
  have ht : 1 ≤ t := one_le_pow₀ hu₁
  have ht₀ := zero_lt_one.trans_le ht
  have hSqrt : Real.sqrt t = u := Real.sqrt_sq hu.le
  have hShrink : M/u ≤ r := by
    have h := (div_le_iff₀ hr).mp ((le_max_left (M/r) (B*M^3/η)).trans (le_max_right 1 _))
    exact (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using h)
  have hDecay : B*M^3/u ≤ η := by
    have h := (div_le_iff₀ hη).mp ((le_max_right (M/r) (B*M^3/η)).trans (le_max_right 1 _))
    exact (div_le_iff₀ hu).mpr (by simpa only [mul_comm] using h)
  refine ⟨t,ht,N₀,η/G,div_pos hη hG,?_⟩
  intro N β x hN hβ hβG hx hDil
  let y := newtonPhaseDilation (inv_pos.mpr ht₀) x
  have hy : ‖y‖ ≤ M/u := by simpa only [y,hSqrt] using hDil
  have hyr := hy.trans hShrink
  have hWeakY : t*weakNorm (inverseShear c y)^2 < 2*(c.mass*a) := by
    dsimp only [y]
    rw [newton_inverse_shear_dilation,newtonPhaseDilation_weakNorm,mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr ht₀.le),← mul_assoc,mul_inv_cancel₀ ht₀.ne',one_mul]
    exact (hLocal x hx).2
  have hReScale := (newton_remainder_neighbourhood ha ht hCal (hLocal y hyr).1 hWeakY).self_of_nhds
  have hInvD : newtonPhaseDilation ht₀ y = x := by
    have h := DFunLike.congr_fun (newtonPhaseDilation_inverse (inv_pos.mpr ht₀)) x
    simpa only [y,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,inv_inv] using h
  change trialEinsteinPhysicalRemainder c (newtonPhaseDilation ht₀ y) =
    t*trialEinsteinPhysicalRemainder c y at hReScale
  rw [hInvD] at hReScale
  have hExact : |trialEinsteinPhysicalRemainder c x| ≤ η := calc
    _ = t*|trialEinsteinPhysicalRemainder c y| := by rw [hReScale,abs_mul,abs_of_pos ht₀]
    _ ≤ t*(B*‖y‖^3) := mul_le_mul_of_nonneg_left (hR y (hyr.trans hrR)) ht₀.le
    _ ≤ t*(B*(M/u)^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 3) hB.le) ht₀.le
    _ = B*M^3/u := by dsimp only [t]; field_simp
    _ ≤ _ := hDecay
  have hApprox : |remainderCut c N x| ≤ 2*η := calc
    _ = |(remainderCut c N x-trialEinsteinPhysicalRemainder c x)+
      trialEinsteinPhysicalRemainder c x| := by rw [sub_add_cancel]
    _ ≤ |remainderCut c N x-trialEinsteinPhysicalRemainder c x|+
      |trialEinsteinPhysicalRemainder c x| := abs_add_le _ _
    _ ≤ 2*η := by linarith only [hN₀ N hN x (hx.trans hrR),hExact]
  have hEnergy₀ : 0 ≤ strongFree x := by rw [strongFree_weakNorm]; positivity
  have hEnergy : strongFree x ≤ G := by
    rw [strongFree_weakNorm]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖weakHilbert x‖ ≤ 1+‖weakHilbert‖
    calc
      _ ≤ ‖weakHilbert‖*‖x‖ := weakHilbert.le_opNorm x
      _ ≤ ‖weakHilbert‖*1 := mul_le_mul_of_nonneg_left (hx.trans hr₁) (ContinuousLinearMap.opNorm_nonneg weakHilbert)
      _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_left zero_le_one
  have hBias : β*strongFree x ≤ η := calc
    _ ≤ (η/G)*G := mul_le_mul hβG hEnergy hEnergy₀ (div_nonneg hη.le hG.le)
    _ = _ := div_mul_cancel₀ _ hG.ne'
  have hSum : |remainderCut c N x+β*strongFree x| ≤ 3*η := calc
    _ ≤ |remainderCut c N x|+|β*strongFree x| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (mul_nonneg hβ hEnergy₀)]; linarith only [hApprox,hBias]
  rw [trialEinsteinDensity,abs_mul,abs_of_nonneg hEnergy₀]
  calc
    _ ≤ G*(3*η) := mul_le_mul hEnergy hSum (abs_nonneg _) hG.le
    _ = ε := by dsimp only [η]; field_simp

end QG.Scalar.Dynamics.Einstein
