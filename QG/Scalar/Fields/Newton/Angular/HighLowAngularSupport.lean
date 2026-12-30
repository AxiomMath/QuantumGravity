import QG.Scalar.Fields.Newton.Angular.HighLowTaper
import QG.Scalar.Fields.Newton.Angular.HighPhysicalRow

/-! No angular term or activation changes along a test lying below
the incoming ramps. This also treats a width whose lower edge is
much smaller than any power of the stage. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm weakNorm_nonneg weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private realMultiplier_physical realMultiplier_symmetric weighted_X
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private abbrev E := ↥freeSpace

private theorem low_reading_shift {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {v : Amp} (hv : X 2 v) (hZero : ∀ k, w (L⁻¹ • k) = 0 ∨ v k = 0)
    (p : E) (α : ℝ) :
    newtonStrongReading hL hr hκ hw hW (p + α • newtonPoint v) =
      newtonStrongReading hL hr hκ hw hW p := by
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  let V := weightAmp (newtonEnergyReadingSymbol c L r w) v
  have hMeas := newtonEnergyReadingSymbol_measurable (L := L) (r := r) c hw
  have hSymbol := newtonEnergyReadingSymbol_bound hL hr hκ hw hW
  have hV : X 2 V := weighted_X hMeas hSymbol hv
  have hV₀ : V = 0 := by
    funext k
    rcases hZero k with h | h <;> simp [V,weightAmp,newtonEnergyReadingSymbol,newtonPulledWeight,h]
  have hPoint : M (newtonPoint v) = newtonPoint V := by
    rw [newton_point_eq hv, newton_point_eq hV]
    exact realMultiplier_physical hMeas hSymbol hv
  have hMV : M (newtonPoint v) = 0 := by
    rw [hPoint, hV₀]
    simp only [newtonPoint, QG.Scalar.Geometry.coordinates_zero, map_zero]
  have hMove : trialWeakPhasePair (M p) (newtonPoint v) =
      trialWeakPhasePair (M (newtonPoint v)) p := realMultiplier_symmetric hMeas hSymbol _ _
  change (2:ℝ)⁻¹ * trialWeakPhasePair (M (p + α • newtonPoint v)) (p + α • newtonPoint v) =
    (2:ℝ)⁻¹ * trialWeakPhasePair (M p) p
  have hShift : M (p + α • newtonPoint v) = M p := by
    simp only [map_add, map_smul, hMV, smul_zero, add_zero]
  rw [hShift]
  simp only [map_add, map_smul, hMove, hMV, map_zero, zero_apply,
    smul_zero, add_zero]

private theorem low_activation_leg {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i))
    {L u : ℝ} (hL : 0 < L) (hS : 1 ≤ L / scale i)
    (hTiny : 2 * c.length * ((d.windows.stage (scale i) : ℝ) +
      Real.exp ((d.windows.stage (scale i):ℝ)^4)) * u < 1)
    (p : Fin 7) {k : Space3} (hk : ‖k‖ < u) :
    highExteriorReadLeg d F i p.succ (L⁻¹ • k) = 0 := by
  let j := d.windows.stage (scale i)
  let E₀ := Real.exp ((j:ℝ)^4)
  let w := omega c (scale i) (L⁻¹ • k)
  have hr : 0 < scale i := by unfold scale; positivity
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hw₀ : 0 ≤ w := by dsimp only [w,omega]; positivity
  have hw : w ≤ c.length * u := by
    dsimp only [w,omega]
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le]
    calc
      _ ≤ L * (c.length * (L⁻¹ * ‖k‖)) :=
        mul_le_mul_of_nonneg_right ((one_le_div hr).mp hS) (by positivity)
      _ = c.length * ‖k‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hk.le hc.le
  have hJ : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hE : 0 < E₀ := Real.exp_pos _
  have hAll : 2*((j:ℝ)+E₀)*w < 1 := calc
    _ ≤ 2*((j:ℝ)+E₀)*(c.length*u) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2*c.length*((j:ℝ)+E₀)*u := by ring
    _ < _ := hTiny
  have hLambda : F.lambda j w = 0 := by
    by_contra hn
    have h := (F.lambdaSupport j hj (subset_tsupport _ (Function.mem_support.mpr hn))).1
    have ht := (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 2*(j:ℝ))).mp h
    nlinarith only [ht,hAll,mul_nonneg hE.le hw₀]
  have hLower : w < Real.exp (-(j:ℝ)^4)/2 := by
    rw [Real.exp_neg,lt_div_iff₀ (by norm_num),← one_div,lt_div_iff₀ hE]
    nlinarith only [hAll,mul_nonneg hJ.le hw₀]
  have hθ : theta F j w = 0 := by
    by_contra hn
    exact hLower.not_ge ((half_le_self (Real.exp_pos _).le).trans
      (trialTheta_support F hj (subset_tsupport _ (Function.mem_support.mpr hn))).1)
  have hθ' : trialPrimeTheta j w = 0 := by
    by_contra hn
    exact hLower.not_ge ((trialPrimeTheta_support j
      (subset_tsupport _ (Function.mem_support.mpr hn))).1.le)
  change newtonActivationLeg c F j (scale i) (trialPrimeTheta j) p (L⁻¹ • k) = 0
  unfold newtonActivationLeg
  dsimp only
  rw [show omega c (scale i) (L⁻¹ • k) = w from rfl,hLambda,hθ,hθ']
  fin_cases p <;> simp

/-- Below the incoming ramp the complete angular term is constant
on the whole test line, before taking the first variation. -/
theorem high_low_angular_shift {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (a : ℝ) (i : ℕ) {L : ℝ} (hL : 0 < L)
    (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ} (hb : 0 < b)
    (hbj : b ≤ (d.windows.stage (scale i):ℝ)^18) (hℓ : 0 < ℓ) (p : ℝ[X])
    (hs : 1 ≤ L / scale i) (hsℓ : L / scale i ≤ ℓ)
    {u : ℝ} (hu : 0 < u) (hTiny : 2 * c.length * ((d.windows.stage (scale i) : ℝ) +
      Real.exp ((d.windows.stage (scale i):ℝ)^4)) * u < 1)
    {v : Amp} (hv : X 2 v) (hSupp : ∀ k, u ≤ ‖k‖ → v k = 0) (x : E) (α : ℝ) :
    highAngularRow d F a i hL hj hb hbj hℓ p (x + α • newtonPoint v) =
      highAngularRow d F a i hL hj hb hbj hℓ p x := by
  let j := d.windows.stage (scale i)
  let s := L / scale i
  have hRead (l : Fin 7) :
      highPhaseActivation d F i hL l (x + α • newtonPoint v) =
      highPhaseActivation d F i hL l x := by
    refine low_reading_shift _ _ _ _ _ hv (fun k => ?_) x α
    exact (le_or_gt u ‖k‖).elim (fun hk => .inr (hSupp k hk))
      (fun hk => .inl (low_activation_leg d F i hj hL hs hTiny l hk))
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hEdge : c.length*u*Real.exp ((j:ℝ)^4) < 1 := by
    change 2*c.length*((j:ℝ)+Real.exp ((j:ℝ)^4))*u < 1 at hTiny
    nlinarith only [hTiny,show 0 ≤ c.length*(j:ℝ)*u by positivity,
      show 0 ≤ c.length*u*Real.exp ((j:ℝ)^4) by positivity]
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let Z := highWindowOperators c trialProfiles j hj (q := 1) le_rfl ℓ hℓ hs₀
  have hMass (N : ℕ) (β : ℝ) :
      trialEinsteinCenterMass Z c N β (x + α • newtonPoint v) =
        trialEinsteinCenterMass Z c N β x := by
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    obtain ⟨hLocal,hWave⟩ := high_low_taper_zero c trialProfiles hj (q := 1)
      le_rfl hℓ hs hsℓ hEdge hv hSupp z
    change Z.localize z (newtonPoint v) = 0 at hLocal
    change Z.wave z (newtonPoint v) = 0 at hWave
    simp only [trialEinsteinCenterIntegrand,intensity,localDensity,map_add,map_smul,
      hWave,hLocal,smul_zero,add_zero]
  have hEq := high_window_center_mass_dilation c trialProfiles j hj (q := 1)
    le_rfl ℓ hℓ hs (j^4-2) (trialOrderedStageBeta a j)
  have hMassShift := (hEq (x + α • newtonPoint v)).trans
    ((congrArg (fun m : ℝ => s ^ 3 * m) (hMass (j ^ 4 - 2) (trialOrderedStageBeta a j))).trans
      (hEq x).symm)
  simp only [highAngularRow, hRead, newtonPhysicalEdge, dite_eq_left le_rfl]
  exact congrArg (fun m : ℝ => highAngularTerm a (F.epsilon j)
    (fun k => highPhaseActivation d F i hL k x) (p.eval m)) hMassShift

end QG.Scalar.Fields
