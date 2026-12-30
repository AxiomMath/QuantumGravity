import QG.Scalar.Fields.Newton.Angular.HighSharePull

/-! Choose the same physical pullback for the two gradient terms
and the scalar derivative along the shrinking family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- The fifth-order multiplier stays bounded after division by the
signed strength to the fifth power. -/
theorem high_share_pull_point (c : Constants) {q : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hsℓ : ∀ n, s n ≤ ℓ n) {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ β : ℕ → ℝ} (N : ℕ → ℕ)
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    (hβ : Tendsto (fun n => β n / ρ n) atTop (𝓝 0))
    (hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n) :
    let Z n := highWindowOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    let d n b := trialEinsteinDensity c (N n) (β n) ((Z n).localize b (ρ n • u n))
    ∃ (P : ∀ n, TrialEinsteinCenterPullback (Z n)) (C : ℝ),
    ∀ᶠ n in atTop,
      ((∃ B, trialEinsteinMultiplierBound (d n) B) ∧
        ∀ b, |((ρ n)^5)⁻¹ * d n b| ≤ C) ∧
      (AEStronglyMeasurable (fun b => (P n).localizeAdjoint b
        (trialEinsteinDensityGradient c (N n) (β n) ((Z n).localize b (ρ n • u n)))) volume ∧
        Integrable (localizeGradient (P n) c (N n) (β n) (ρ n • u n)) volume) ∧
      HasFDerivAt (trialEinsteinCenterMass (Z n) c (N n) (β n))
        (trialWeakPhasePair (trialEinsteinCenterGradient (P n) c (N n) (β n) (ρ n • u n)))
        (ρ n • u n) := by
  classical
  intro Z d
  obtain ⟨r,C,hr,hC,hPrice⟩ := high_share_pull_price c
  obtain ⟨r',hr',hInt⟩ := high_share_pull_integrable c
  let D := ‖x‖ + 1
  let t n := |ρ n| * D
  have hD : 0 < D := by unfold D; positivity
  have hSize : Tendsto t atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using ht.abs.mul_const D
  have hScale : ∀ᶠ n in atTop, β n ≤ t n ∧ ‖ρ n • u n‖ ≤ t n ∧ t n ≤ min r r' := by
    filter_upwards [hρ,hβ.abs.eventually_le_const (by simpa only [abs_zero] using hD : |(0:ℝ)| < D),
      hu.norm.eventually_le_const (lt_add_one _),hSize.eventually_le_const (lt_min hr hr')]
      with n hn hbn hun htn
    rw [abs_div] at hbn
    rw [norm_smul,Real.norm_eq_abs]
    exact ⟨(le_abs_self _).trans (((div_le_iff₀ (abs_pos.mpr hn)).mp hbn).trans_eq
      (mul_comm _ _)),mul_le_mul_of_nonneg_left hun (abs_nonneg _),htn⟩
  have hChoose (n : ℕ) : ∃ P : TrialEinsteinCenterPullback (Z n),
      (0 ≤ β n ∧ β n ≤ t n ∧ ‖ρ n • u n‖ ≤ t n ∧ t n ≤ min r r') →
      trialEinsteinMultiplierBound (d n) (C * t n ^ 5) ∧
      HasFDerivAt (trialEinsteinCenterMass (Z n) c (N n) (β n))
        (trialWeakPhasePair (trialEinsteinCenterGradient P c (N n) (β n) (ρ n • u n)))
        (ρ n • u n) := by
    have hℓ := zero_lt_one.trans_le ((hs n).trans (hsℓ n))
    have hs' := zero_lt_one.trans_le (hs n)
    by_cases h : 0 ≤ β n ∧ β n ≤ t n ∧ ‖ρ n • u n‖ ≤ t n ∧ t n ≤ min r r'
    · obtain ⟨hp,P,hDer⟩ := hPrice _ (hj n) hq hℓ hs' (hsℓ n) (N n)
        (ρ n • u n) h.1 h.2.1 (le_min_iff.mp h.2.2.2).1 h.2.2.1
      exact ⟨P,fun _ => ⟨hp,hDer⟩⟩
    obtain ⟨P⟩ := (high_share_pull_bounds.choose_spec.2 c _ (hj n) hq hℓ hs' (hsℓ n)).1
    exact ⟨P,fun e => (h e).elim⟩
  choose P hP using hChoose
  refine ⟨P,C*D^5,?_⟩
  filter_upwards [hρ,hβ₀,hScale] with n hn hβn h
  obtain ⟨hm,hDer⟩ := hP n ⟨hβn,h⟩
  have hrn := (le_min_iff.mp h.2.2).2
  refine ⟨⟨⟨_,hm⟩,?_⟩,hInt _ (hj n) hq
    (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    (hsℓ n) (P n) (N n) (β n) (ρ n • u n)
    hβn (h.1.trans hrn) (h.2.1.trans hrn),hDer⟩
  intro b
  rw [abs_mul,abs_inv,abs_pow]
  refine (mul_le_mul_of_nonneg_left (hm.2.2 b).1 (by positivity : 0 ≤ (|ρ n|^5)⁻¹)).trans_eq ?_
  rw [show t n = |ρ n| * D from rfl,mul_pow]
  field_simp [abs_ne_zero.mpr hn]

end QG.Scalar.Fields
