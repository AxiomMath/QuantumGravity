import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickBound
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles

/-! The normalized profiles of a fixed stage have a common Wick
operator ceiling before choosing its saturation polynomial. -/

noncomputable section
open Filter MeasureTheory Set Metric QG.Recognition
open scoped Topology Polynomial ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialTheta_continuous trialTheta_range trialLength_pos
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialRealTaylorWickSum_spec from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

variable {c : Constants} (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
variable {a : ℝ} (ha : 0 < a)

local notation "V₀" => trialPhysicalAnnulus c j 1
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "G[" L "]" => fun z : Space3 => trialPositionBump (L⁻¹ • z)

private theorem trialStageRadius_nonneg : 0 ≤ R :=
  div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Real.exp_pos _).le _)) (trialLength_pos (c := c)).le

private theorem trialStageOmega_norm_le {k : Space3} (hk : k ∈ V₀) : ‖k‖ ≤ R := by
  apply (le_div_iff₀ (trialLength_pos (c := c))).mpr
  change omega c 1 k ∈ Icc _ _ at hk
  simpa only [omega, one_mul, mul_comm ‖k‖] using hk.2

private theorem trialStageTheta_prime_support {θ' : ℝ → ℝ}
    (hsθ' : tsupport θ' ⊆ Ioo (Real.exp (-(j : ℝ)^4)/2) (2*bandScale j^16)) :
    Function.support (fun k : Space3 => θ' (omega c 1 k)) ⊆ closedBall 0 R := by
  intro k hk
  rw [mem_closedBall_zero_iff]
  apply trialStageOmega_norm_le (c := c) j
  exact Ioo_subset_Icc_self (hsθ' (subset_closure hk))

private theorem trialStageTheta_support_annulus {θ : ℝ → ℝ}
    (hθ : tsupport θ ⊆ Icc (Real.exp (-(j : ℝ)^4)) (bandScale j ^ 16))
    {k : Space3} (hk : θ (omega c 1 k) ≠ 0) : k ∈ V₀ := by
  have ht := hθ (subset_closure hk)
  have hlo : Real.exp (-(j : ℝ)^4) / 2 ≤ Real.exp (-(j : ℝ)^4) := by linarith [Real.exp_pos (-(j : ℝ)^4)]
  have hhi : bandScale j ^ 16 ≤ 2 * bandScale j ^ 16 := by
    have h : 0 ≤ bandScale j ^ 16 := pow_nonneg (Real.exp_pos _).le _
    linarith
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

/-- The annular and localization data are held fixed at one stage.
Only the divided ladders and the scaled occupation window vary with `r`. -/
private def trialStageTaylorWickWithTaper (θ : ℝ → ℝ) (hc₀ : Continuous θ)
    (hθ : ∀ w, θ w ∈ Icc (0 : ℝ) 1)
    (hsθ : tsupport θ ⊆ Icc (Real.exp (-(j : ℝ)^4)) (bandScale j^16))
    (θ' : ℝ → ℝ) (hc₀' : Continuous θ') (hθ' : ∀ w, θ' w ∈ Icc (0 : ℝ) 1)
    (hsθ' : tsupport θ' ⊆ Ioo (Real.exp (-(j : ℝ)^4)/2) (2*bandScale j^16))
    {r : ℝ} (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)
    (β : ℝ) (ps : List TrialRealTaylorTerm) : Op x.H :=
  let hω : Continuous (omega c 1) := by unfold omega; fun_prop
  let hc := hc₀.comp hω
  let hcp := hc₀'.comp hω
  let hg := trialPositionBump_scaled_integrable L hL
  let hgm : Measurable (G[L]) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul L⁻¹)).measurable
  let hD := isCompact_closedBall (0 : Space3) R
  let hSp := trialStageTheta_prime_support (c := c) j hsθ'
  trialRealTaylorWickSum x (trialPhysicalAnnulus_measurable c j 1) hgm hc.measurable hcp.measurable
    (fun k => hθ (omega c 1 k))
    (fun k => hθ' (omega c 1 k))
    (HasCompactSupport.of_support_subset_isCompact hD hSp) hg hc hD hSp
    (trialStageRadius_nonneg (c := c) j)
    (fun _ hk => trialStageOmega_norm_le (c := c) j (trialStageTheta_support_annulus j hsθ hk))
    hr (show 0 ≤ trialAnnularEnergyBudget j a + 1 by
      exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity)) zero_le_one)
    (trialAnnularEnergyWindow j a) β ps


/-- The first copy uses the prescribed exterior taper. -/
def trialStageTaylorWick {r : ℝ} (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)
    (ps : List TrialRealTaylorTerm) : Op x.H :=
  trialStageTaylorWickWithTaper x j ha (theta F j) (trialTheta_continuous F hj)
    (trialTheta_range F j) (trialTheta_support F hj)
    (trialPrimeTheta j) (trialPrimeTheta_contDiff j 0).continuous
    (trialPrimeTheta_range j) (trialPrimeTheta_support j) hr L hL
    (Real.sqrt a * Real.exp (-(j : ℝ)/2)) ps

/-- The two copies use the same annular window and can differ in their
localized coefficient list and lower ramp. -/
def trialStageTaylorWickAtLowerEdge {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm) : Op x.H :=
  trialStageTaylorWickWithTaper x j ha (trialThetaAtLowerEdge F j q)
    (trialThetaAtLowerEdge_continuous F j q) (trialThetaAtLowerEdge_range F j q)
    (trialThetaAtLowerEdge_support F hj hq)
    (trialPrimeThetaAtLowerEdge j q) (trialPrimeThetaAtLowerEdge_continuous j q)
    (trialPrimeThetaAtLowerEdge_range j q) (trialPrimeThetaAtLowerEdge_support j hq)
    hr L hL β ps

theorem trialStageTaylorWickAtLowerEdge_one {r : ℝ} (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)
    (ps : List TrialRealTaylorTerm) :
    trialStageTaylorWickAtLowerEdge x F j hj ha (q := 1) le_rfl hr L hL (Real.sqrt a * Real.exp (-(j : ℝ)/2)) ps =
      trialStageTaylorWick x F j hj ha hr L hL ps := by
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWick
  have he : trialThetaAtLowerEdge F j 1 = theta F j := funext (trialThetaAtLowerEdge_one F hj)
  have he' : trialPrimeThetaAtLowerEdge j 1 = trialPrimeTheta j :=
    funext (trialPrimeThetaAtLowerEdge_one j)
  congr

/-- Both copies preserve the exact spatial charge and have the two
free-end limits on the full physical occupation sum. -/
theorem trialStageTaylorWickAtLowerEdge_spec {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm) (ϑ : Canonical.LogMass.Cutoff) :
    let T := trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps
    IsSelfAdjoint T ∧
      (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
      decaysOnFree x T := by
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
  exact trialRealTaylorWickSum_spec x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _ ϑ

theorem trialStageTaylorWickAtLowerEdge_transfer {q : ℝ} (hq : 1 ≤ q) {r : ℝ} (hr : 1 ≤ r)
    (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) :
    TrialTransferUp x.F.energy (trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps)
      (c.hbar * ((N+3 : ℕ) : ℝ) * R) := by
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
  exact trialRealTaylorWickSum_transfer x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _ N hN

/-- A fixed choice of the lower edge leaves the operator norm bound
uniform in the physical radius. -/
theorem exists_trialStageTaylorWickAtLowerEdge_uniform_bound {q : ℝ} (hq : 1 ≤ q)
    (L : ℝ) (hL : 0 < L) (β : ℝ) (ps : List TrialRealTaylorTerm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r,
      ‖trialStageTaylorWickAtLowerEdge x F j hj ha hq hr L hL β ps‖ ≤ C := by
  unfold trialStageTaylorWickAtLowerEdge trialStageTaylorWickWithTaper
  exact exists_trialRealTaylorWickSum_uniform_bound x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _

/-- The original dyadic operator is the normalized stage at its physical
radius, using the same Taylor coefficients and the same localization. -/
theorem trialNormalizedTaylorWick_eq_stage {M : UpperMesh} (d : Design c M) {m : ℕ}
    (A : Data x d.windows a m) (i : ℕ) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) :
    trialNormalizedTaylorWick x d A i L hL ps =
      trialStageTaylorWick x A.profiles (d.windows.stage (scale i))
        (A.stage_min (scale i) (by unfold scale; positivity)) A.a_pos
        (show 1 ≤ scale i from one_le_pow₀ (by norm_num)) L hL ps := by
  rfl

/-- The normalized Wick estimate fixes one ceiling for all dyads in the
stage, retaining the original unbounded inactive occupation. -/
theorem exists_trialStageTaylorWick_uniform_bound (L : ℝ) (hL : 0 < L)
    (ps : List TrialRealTaylorTerm) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r, ‖trialStageTaylorWick x F j hj ha hr L hL ps‖ ≤ C := by
  unfold trialStageTaylorWick trialStageTaylorWickWithTaper
  exact exists_trialRealTaylorWickSum_uniform_bound x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _

variable {r : ℝ} (hr : 0 < r)

local notation "Pₙ" => x.F.energy.P (Iic (c.mass * (4*a*r^2)))
local notation "Wₙ" => trialAnnularCountWindow x.F (trialPhysicalAnnulus_measurable c j 1)
  (trialAnnularEnergyWindow j a) r

include hr in
/-- The normalized count cutoff is identically one on the pullback of
the original physical energy cut. The input cap is `4 a r²` before dilation. -/
theorem trialStageAnnularEnergyWindow_energyCut : Wₙ * Pₙ = Pₙ := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hf := trialAnnularEnergyWindow_bound j a
  ext v : 1
  apply wave_extensionality x.F
  intro n
  let B : Set Four := Prod.fst ⁻¹' Iic (c.mass * (4*a*r^2))
  have he := x.F.particles B (measurable_fst measurableSet_Iic) n v
  have heq : Pₙ = x.F.charge.P B := x.F.totalEnergy _ measurableSet_Iic
  rw [← heq] at he
  filter_upwards [trialAnnularCountWindow_wave x.F (trialPhysicalAnnulus_measurable c j 1)
    (trialAnnularEnergyWindow j a) r hf n (Pₙ v), he] with z hw hz
  change x.F.wave n (Wₙ (Pₙ v)) z = x.F.wave n (Pₙ v) z
  rw [hw]
  by_cases h : (freeTotal c.hbar z).1 ≤ c.mass * (4*a*r^2)
  · have hE : energy c z ≤ 4*(a*r^2)*1 := (div_le_iff₀ hm).mpr (by
      convert h using 1
      ring)
    have hcount := trialPhysicalAnnulus_activeCount c j (a := a*r^2) (by norm_num : 0 < (1:ℝ)) z hE
    have hB : 4 * (a*r^2) / (Real.exp (-(j : ℝ)^4) / 2) * (1 : ℝ)^2 = trialAnnularEnergyBudget j a * r^2 := by
      unfold trialAnnularEnergyBudget
      ring
    rw [hB] at hcount
    have hy := (div_le_iff₀ (sq_pos_of_pos hr)).mpr hcount
    rw [trialAnnularEnergyWindow_one j hy, Complex.ofReal_one, one_smul]
  · have hz' : x.F.wave n (Pₙ v) z = 0 := by
      change x.F.wave n (Pₙ v) z = (if (freeTotal c.hbar z).1 ≤ c.mass * (4*a*r^2)
        then x.F.wave n v z else 0) at hz
      simpa only [ite_eq_right h] using hz
    rw [hz', smul_zero]

include hr in
theorem trialStageAnnularEnergyCut_energyWindow : Pₙ * Wₙ = Pₙ := by
  have hP : IsSelfAdjoint Pₙ := x.F.energy.symm _ measurableSet_Iic
  have hW := trialAnnularCountWindow_selfAdjoint x.F (trialPhysicalAnnulus_measurable c j 1)
    (trialAnnularEnergyWindow j a) r (trialAnnularEnergyWindow_bound j a)
  simpa only [star_mul, hP.star_eq, hW.star_eq] using
    congrArg star (trialStageAnnularEnergyWindow_energyCut x j (a := a) hr)

end QG.Scalar.Scattering
