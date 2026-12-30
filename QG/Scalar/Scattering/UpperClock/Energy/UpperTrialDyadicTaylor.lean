import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAssembly
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularEnergyWindow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFockDilation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickTransfer

/-! The dyadic Wick interaction with the physical localization profiles,
guard, and original annular and energy windows. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology Polynomial ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Recognition Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialSoft_active_sandwich from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
open private trialRealTaylorWickSum_spec from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

private theorem trialTheta_continuous (F : Profiles) {j : ℕ} (hj : 3 ≤ j) :
    Continuous (theta F j) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : 0 < w
  · let b := 8 * Real.log (bandScale j)
    have hs : Continuous (fun y : ℝ => F.step (y * Real.exp ((j : ℝ)^4))) :=
      (F.stepSmooth 0).continuous.comp (continuous_id.mul continuous_const)
    have ht : ContinuousAt (fun y : ℝ => F.turn ((Real.log y - b) / b)) w :=
      (F.turnSmooth 0).continuous.continuousAt.comp
        (((Real.continuousAt_log hw.ne').sub continuousAt_const).div_const b)
    exact (hs.continuousAt.mul (Real.continuous_cos.continuousAt.comp ht)).congr
      ((eventually_gt_nhds hw).mono fun y hy => by simp only [theta, ite_eq_right hy.not_ge, b, Pi.mul_apply, Function.comp_apply])
  · apply continuousAt_const.congr
    filter_upwards [eventually_lt_nhds ((le_of_not_gt hw).trans_lt (Real.exp_pos (-(j : ℝ)^4)))]
      with y hy
    by_contra h
    exact (not_le.mpr hy) (trialTheta_support F hj (subset_closure (Ne.symm h))).1

private theorem trialTheta_range (F : Profiles) (j : ℕ) (w : ℝ) : theta F j w ∈ Icc 0 1 := by
  by_cases hw : w ≤ 0
  · simp [theta, hw]
  rw [theta, ite_eq_right hw]
  dsimp only
  have hθ := F.stepRange (w * Real.exp ((j : ℝ)^4))
  have ht := F.turnRange ((Real.log w - 8 * Real.log (bandScale j)) / (8 * Real.log (bandScale j)))
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1) ht.2
  exact ⟨mul_nonneg hθ.1 hcos, (mul_le_mul hθ.2 (Real.cos_le_one _) hcos zero_le_one).trans_eq (one_mul _)⟩

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
variable {a : ℝ} {m : ℕ} (A : Data x d.windows a m)
variable (i : ℕ)

local notation "r" => scale i
local notation "j" => d.windows.stage (scale i)
local notation "V₀" => trialPhysicalAnnulus c j 1
local notation "θ₀" => fun k : Space3 => theta A.profiles j (omega c 1 k)
local notation "θ₁" => fun k : Space3 => trialPrimeTheta j (omega c 1 k)
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "G[" L "]" => fun z : Space3 => trialPositionBump (L⁻¹ • z)

private theorem trialScale_pos : 0 < scale i := by unfold scale; positivity
private theorem trialScale_one_le : 1 ≤ scale i := one_le_pow₀ (by norm_num)

private theorem trialOmega_continuous : Continuous (omega c 1) := by unfold omega; fun_prop

private theorem trialLength_pos : 0 < c.length := by
  exact Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

private theorem trialOmega_norm_le {k : Space3} (hk : k ∈ V₀) : ‖k‖ ≤ R := by
  have hd := trialLength_pos (c := c)
  apply (le_div_iff₀ hd).mpr
  change omega c 1 k ∈ Icc _ _ at hk
  simpa only [omega, one_mul, mul_comm ‖k‖] using hk.2

private theorem trialTheta_prime_support : Function.support θ₁ ⊆ closedBall 0 R := by
  intro k hk
  rw [mem_closedBall_zero_iff]
  apply trialOmega_norm_le (c := c) d i
  exact Ioo_subset_Icc_self (trialPrimeTheta_support j (subset_closure hk))

private theorem trialTheta_support_annulus {k : Space3} (hk : θ₀ k ≠ 0) : k ∈ V₀ := by
  have ht := trialTheta_support A.profiles (A.stage_min r (trialScale_pos i)) (subset_closure hk)
  have hlo : Real.exp (-(j : ℝ)^4) / 2 ≤ Real.exp (-(j : ℝ)^4) := by linarith [Real.exp_pos (-(j : ℝ)^4)]
  have hhi : bandScale j ^ 16 ≤ 2 * bandScale j ^ 16 := by
    have h : 0 ≤ bandScale j ^ 16 := pow_nonneg (Real.exp_pos _).le _
    linarith
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

/-- The normalized Wick operator uses unit-frequency profiles and
ladders divided by the physical dyadic radius. -/
def trialNormalizedTaylorWick (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) : Op x.H :=
  let hc : Continuous θ₀ := (trialTheta_continuous A.profiles (A.stage_min r (trialScale_pos i))).comp
    (trialOmega_continuous (c := c))
  let hcp : Continuous θ₁ := (trialPrimeTheta_contDiff j 0).continuous.comp
    (trialOmega_continuous (c := c))
  let hg := trialPositionBump_scaled_integrable L hL
  let hgm : Measurable (G[L]) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul L⁻¹)).measurable
  let hD := isCompact_closedBall (0 : Space3) R
  let hSp := trialTheta_prime_support (c := c) d i
  trialRealTaylorWickSum x (trialPhysicalAnnulus_measurable c j 1) hgm hc.measurable hcp.measurable
    (fun k => trialTheta_range A.profiles j (omega c 1 k))
    (fun k => trialPrimeTheta_range j (omega c 1 k))
    (HasCompactSupport.of_support_subset_isCompact hD hSp) hg hc hD hSp
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Real.exp_pos _).le _))
      (trialLength_pos (c := c)).le)
    (fun _ hk => trialOmega_norm_le (c := c) d i (trialTheta_support_annulus x d A i hk))
    (trialScale_one_le i) (show 0 ≤ trialAnnularEnergyBudget j a + 1 by
      exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) A.a_pos.le) (by positivity)) zero_le_one)
    (trialAnnularEnergyWindow j a) (Real.sqrt a * Real.exp (-(j : ℝ)/2)) ps

private theorem trialNormalizedTaylorWick_spec (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    (ϑ : Canonical.LogMass.Cutoff) :
    IsSelfAdjoint (trialNormalizedTaylorWick x d A i L hL ps) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (trialNormalizedTaylorWick x d A i L hL ps) (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x (trialNormalizedTaylorWick x d A i L hL ps) := by
  unfold trialNormalizedTaylorWick
  exact trialRealTaylorWickSum_spec x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _ ϑ

local notation "P₀" => x.F.energy.P (Iic (c.mass * (4*a*r)))

/-- The divided Wick operator is dilated on the full Fock space before
applying the two free-energy cuts in physical coordinates. -/
def trialDyadicTaylorWick (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) : Op x.H :=
  P₀ * carry (x.F.scaling r) (trialNormalizedTaylorWick x d A i L hL ps) * P₀

theorem trialDyadicTaylorWick_spec (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    (ϑ : Canonical.LogMass.Cutoff) :
    IsSelfAdjoint (trialDyadicTaylorWick x d A i L hL ps) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (trialDyadicTaylorWick x d A i L hL ps) (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x (trialDyadicTaylorWick x d A i L hL ps) := by
  let N := trialNormalizedTaylorWick x d A i L hL ps
  let M₀ := carry (x.F.scaling r) N
  obtain ⟨hs₀, hq₀, hd₀⟩ := trialNormalizedTaylorWick_spec x d A i L hL ps ϑ
  obtain ⟨hs, hq, hd⟩ := trialFockDilation_operator x (trialScale_pos i) hs₀ hq₀ hd₀
  change IsSelfAdjoint M₀ at hs
  have hp : IsSelfAdjoint P₀ := x.F.energy.symm (Iic (c.mass * (4*a*r))) measurableSet_Iic
  have hc (t : ℝ) : Commute P₀ (x.F.free t : Op x.H) :=
    QG.Scalar.Fields.bounded_commutes_of_events x.F.energy P₀
      (fun U hU => projectionsCommute x.F.energy measurableSet_Iic hU) (forwardBB c.hbar t)
  unfold trialDyadicTaylorWick
  refine ⟨?_, ?_, ?_⟩
  · show star (P₀ * M₀ * P₀) = P₀ * M₀ * P₀
    rw [star_mul, star_mul, hp.star_eq, hs.star_eq, ← mul_assoc]
  · intro B hB
    have hp' : Commute P₀ (x.F.charge.P (Prod.snd ⁻¹' B)) := by
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact projectionsCommute x.F.charge (measurable_fst measurableSet_Iic) (measurable_snd hB)
    exact (hp'.mul_left (hq B hB)).mul_left hp'
  · intro out v
    have h := (P₀).continuous.tendsto 0 |>.comp (hd out (P₀ v))
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    change P₀ (M₀ (x.F.free t (P₀ v))) = P₀ (M₀ (P₀ (x.F.free t v)))
    have he := DFunLike.congr_fun (hc t).eq v
    change P₀ (x.F.free t v) = x.F.free t (P₀ v) at he
    rw [he]

/-- Divided Wick transfer before dilation in the normalized coordinates. -/
theorem trialNormalizedTaylorWick_transfer (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) :
    TrialTransferUp x.F.energy (trialNormalizedTaylorWick x d A i L hL ps)
      (c.hbar * ((N+3 : ℕ) : ℝ) * R) := by
  unfold trialNormalizedTaylorWick
  exact trialRealTaylorWickSum_transfer x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (trialAnnularEnergyWindow_bound j a) _ _ N hN

/-- All internal energy cuts in the actual dyadic saturation word are
inactive on the lower column once its full degree fits in the margin. -/
theorem trialDyadicTaylorWick_saturation (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)
    (N : ℕ) (hN : ∀ p ∈ ps, p.degree ≤ N) (b : ℝ) (p : ℝ[X])
    (hb : b + (p.natDegree : ℝ) * (c.hbar * ((N+3 : ℕ) : ℝ) * R / r) ≤ c.mass * (4*a*r)) :
    Polynomial.aeval (trialDyadicTaylorWick x d A i L hL ps) p * x.F.energy.P (Iic b) =
      Polynomial.aeval (carry (x.F.scaling r) (trialNormalizedTaylorWick x d A i L hL ps)) p *
        x.F.energy.P (Iic b) := by
  unfold trialDyadicTaylorWick
  refine (trialFockDilation_transfer x (trialScale_pos i)
    (trialNormalizedTaylorWick_transfer x d A i L hL ps N hN)).compressed_aeval ?_ b _ p hb
  exact div_nonneg (mul_nonneg (mul_nonneg c.quantum.le (Nat.cast_nonneg _))
    (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Real.exp_pos _).le _))
      (trialLength_pos (c := c)).le)) (trialScale_pos i).le

/-- The exact compressed dyadic Taylor rows supply the rounded trial
spectrum and the four-particle decisions on the same realized carrier.
The input polynomial and the localization radius may vary by dyad. -/
theorem exists_dyadicTaylorTrialSpectrum
    (L : ℕ → ℝ) (hL : ∀ i, 0 < L i) (ps : ℕ → List TrialRealTaylorTerm)
    {ϑ : Canonical.LogMass.Cutoff} (V : Canonical.CellReserve.Data x M ϑ)
    (bnd : ℕ → ℝ) (hbnd : ∀ i, 16 ≤ bnd i)
    (hSep : ∀ i, 2 * bnd i ≤ bnd (i+1) / 2) (hLim : Tendsto bnd atTop atTop)
    {b : ℝ} (hb : 0 < b) (hζ : 48*b/c.mass ≤ 1/200) :
    ∃ p : ℕ → ℝ[X],
      (∀ i, (p i).eval 0 = 0) ∧
      (∀ i k, k ≤ d.windows.stage (scale i) → ∀ y ∈ Icc (-(b*a^3)) (b*a^3),
        |iteratedDeriv k (p i).eval y - iteratedDeriv k id y| ≤
          Real.exp (-8 * (d.windows.stage (scale i) : ℝ)^4) * b*a^3) ∧
      let T (i : ℕ) := if m ≤ i then trialSoftShell x d A i (p i)
        (trialDyadicTaylorWick x d A i (L i) (hL i) (ps i)) else 0
      TrialShellBounds x.F.energy T (c.mass*a) (48*b/c.mass) ∧
      (∀ i, decaysOnFree x (T i)) ∧
      ∃ J : Spectral x.H Four,
        (∀ B : Set Space3, MeasurableSet B → J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
        (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
        (∀ B, MeasurableSet B → J.P B * (1-A.active) = x.F.charge.P B * (1-A.active)) ∧
        (∀ i, Canonical.UpperClock.fittedCell J M i * x.F.number.P {(4 : ℝ)} =
          cellProjection x M i * x.F.number.P {(4 : ℝ)}) ∧
        (∀ i, Canonical.UpperClock.fittedCell J M i * V.R4 i = V.R4 i) := by
  let N (i : ℕ) := trialDyadicTaylorWick x d A i (L i) (hL i) (ps i)
  have hN (i : ℕ) := trialDyadicTaylorWick_spec x d A i (L i) (hL i) (ps i) ϑ
  obtain ⟨p, hp, hjets, hT, hDecay⟩ := exists_trialSoftShellBounds x d A hb N
    (fun i => (hN i).1) (fun i => (hN i).2.2)
  have hActive (i : ℕ) : Commute (if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0) A.active := by
    split_ifs with hi
    · let S := trialSoftMultiplier x d A.profiles a A.carrierStart i
      have hs : IsSelfAdjoint S := trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i
      have hLeft : A.active * S = S := trialSoftMultiplier_active_support x d A hi
      obtain ⟨ha, hb⟩ := trialSaturatedSoftShell_support (p i) (scale i)
        (Real.exp (-(d.windows.stage (scale i) : ℝ))) (N := N i) hLeft
        (trialSoft_active_sandwich A.projection.1 hs hLeft)
      exact hb.trans ha.symm
    · exact Commute.zero_left _
  have hCharge (i : ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0)
        (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    split_ifs
    · exact trialSoftShell_charge x d A i (p i) (hN i).1 (measurable_snd hB) ((hN i).2.1 B hB)
    · exact Commute.zero_left _
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hEdge (i : ℕ) : 0 < c.mass * M.edge i :=
    mul_pos hMass (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le i)))
  obtain ⟨_, _, _, J, _, _, _, _, _, _, _, hJ, hA, hO, _⟩ :=
    exists_shellRoundedTrialSpectrum_noPhysicalAtoms x A hT bnd (fun i => c.mass * M.edge i)
      hbnd hEdge hSep hLim hζ hActive hCharge
  exact ⟨p, hp, hjets, hT, hDecay, J, hJ, hA, hO,
    fittedCell_fourOccupation_of_outside (M := M) A J hO,
    fittedCell_fourReserve_of_outside A V J hO⟩

end QG.Scalar.Scattering
