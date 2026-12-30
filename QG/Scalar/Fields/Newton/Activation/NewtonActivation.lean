import QG.Scalar.Fields.Newton.Activation.NewtonActivationWeight
import QG.Scalar.Fields.Transfers.MovingOrderedWaitSubtractedExterior
import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount

/-! The bounded activation and its substitution across the Taylor mass gate. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Recognition QG.Spectral QG.Scalar.Scattering
open Canonical.CellRegion Canonical.RadialDelay
open private trialSoftSymbol trialSoftSymbol_bound trialSoftSymbol_borel
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private movingOrderedWaitHardCapProfile_measurable movingOrderedWaitHardCapProfile_bounds
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

set_option autoImplicit false

variable {H : Hilbert} {c : Constants} {M : UpperMesh}

private def newtonActivationObservable (d : Design c M) (F : Profiles)
    (a : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) : ShellObservable ℝ :=
  ⟨fun _ => newtonActivationWeight d F a i zeta,
    newtonActivationWeight_measurable d F a i hzeta,
    fun _ => newtonActivationWeight_perm d F a i zeta⟩

/-- The bounded diagonal operator given by the four scalar activation factors. -/
def newtonActivation (S : Sectors H) (d : Design c M) (F : Profiles)
    (a : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) : Op H :=
  ((newtonActivationObservable d F a i zeta hzeta).spectral S).bounded (trialSoftSymbol 1)

theorem newtonActivation_wave (S : Sectors H) (d : Design c M) (F : Profiles)
    (a : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) (n : ℕ) (v : H.E) :
    S.wave n (newtonActivation S d F a i zeta hzeta v) =ᵐ[volume]
      fun k => (newtonActivationWeight d F a i zeta k : ℂ) • S.wave n v k := by
  filter_upwards [(newtonActivationObservable d F a i zeta hzeta).spectral_bounded S
    (trialSoftSymbol_borel zero_le_one) n v] with k hk
  rw [newtonActivation, hk]
  have h := abs_le.mp (abs_newtonActivationWeight_le d F a i zeta k)
  simp only [newtonActivationObservable, trialSoftSymbol, min_eq_left h.2, max_eq_right h.1]

theorem newtonActivation_norm (S : Sectors H) (d : Design c M) (F : Profiles)
    (a : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) :
    ‖newtonActivation S d F a i zeta hzeta‖ ≤ 1 :=
  boundedNorm _ (trialSoftSymbol_borel zero_le_one) zero_le_one (trialSoftSymbol_bound zero_le_one)

private theorem activationProjection_wave (x : Realized c) (a : ℝ) (i n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (trialSoftEnergyProjection x a i v) k =
      if (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i then x.F.wave n v k else 0 := by
  let B := trialShell (c.mass * a) i
  have hB : MeasurableSet B := measurableSet_Icc
  have h := x.F.particles (Prod.fst ⁻¹' B) (measurable_fst hB) n v
  rw [← x.F.totalEnergy B hB] at h
  exact h

private theorem activationEnergy_mem (a : ℝ) (i : ℕ) {n : ℕ} {k : Shell n}
    (h : (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i) :
    energy c k / scale i ∈ Icc (a / 2) (2 * a) := by
  have hr : 0 < scale i := by unfold scale; positivity
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  change c.mass * a * scale i / 2 ≤ (freeTotal c.hbar k).1 ∧
    (freeTotal c.hbar k).1 ≤ 2 * (c.mass * a) * scale i at h
  change a / 2 ≤ (freeTotal c.hbar k).1 / c.mass / scale i ∧
    (freeTotal c.hbar k).1 / c.mass / scale i ≤ 2 * a
  rw [le_div_iff₀ hr, le_div_iff₀ hm, div_le_iff₀ hr, div_le_iff₀ hm]
  constructor
  · convert h.1 using 1
    ring
  · convert h.2 using 1
    ring

/-- The Taylor mass gate permits the same activation substitution on either side
on columns that avoid both windows and have at least five legs. -/
theorem newtonActivation_massGate_eq (x : Realized c) (d : Design c M) (F : Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta)
    {σ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ c.mass * a / 16)
    {cut : Space3 → ℝ} (hcut : Measurable cut) (y : x.H.E)
    (hy : ∀ n, ∀ᵐ k ∂volume, x.F.wave n y k ≠ 0 →
      k ∉ windowSet c d.windows n ∧ ¬carrier c d.windows start k ∧ 5 ≤ n) :
    let S := QG.Scalar.Laboratory.faceFockSectors x.F
    let G := movingOrderedWait_strongGuard S d F a start i zeta hzeta
    let G' := newtonActivation S d F a i zeta hzeta
    let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile
    (D * G) y = (D * G') y ∧ (G * D) y = (G' * D) y := by
  intro S G G' D
  let P := trialSoftEnergyProjection x a i
  obtain ⟨_, _, hPD, hDP, _⟩ := movingOrderedWaitTaylorMassGate_spec x i ha hσ hστ hcut
  change P * D = D at hPD
  change D * P = D at hDP
  have hG (n : ℕ) (v : x.H.E) :
      ∀ᵐ k ∂volume, x.F.wave n (G v) k =
        (movingOrderedWait_strongWeight d F a start i zeta k : ℂ) • x.F.wave n v k :=
    movingOrderedWait_strongGuard_wave S d F a start i zeta hzeta n v
  have hG' (n : ℕ) (v : x.H.E) :
      ∀ᵐ k ∂volume, x.F.wave n (G' v) k =
        (newtonActivationWeight d F a i zeta k : ℂ) • x.F.wave n v k :=
    newtonActivation_wave S d F a i zeta hzeta n v
  have hAgree (n : ℕ) (k : Shell n) (hBand : (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i)
      (hSupport : k ∉ windowSet c d.windows n ∧ ¬carrier c d.windows start k ∧ 5 ≤ n) :
      movingOrderedWait_strongWeight d F a start i zeta k = newtonActivationWeight d F a i zeta k :=
    movingOrderedWait_strongWeight_eq_newtonActivationWeight d F ha start i zeta k
      hSupport.1 hSupport.2.1 hSupport.2.2 (activationEnergy_mem a i hBand)
  have hProjected : P (G y) = P (G' y) := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [activationProjection_wave x a i n (G y), activationProjection_wave x a i n (G' y),
      hG n y, hG' n y, hy n] with k hP₁ hP₂ h₁ h₂ hSupport
    rw [hP₁, hP₂]
    by_cases hBand : (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i
    · simp only [ite_eq_left hBand, h₁, h₂]
      by_cases hZero : x.F.wave n y k = 0
      · simp only [hZero, smul_zero]
      · rw [hAgree n k hBand (hSupport hZero)]
    · simp only [ite_eq_right hBand]
  change D (G y) = D (G' y) ∧ G (D y) = G' (D y)
  constructor
  · have hDproj (v : x.H.E) : D (P v) = D v := congrArg (fun A : Op x.H => A v) hDP
    rw [← hDproj (G y), ← hDproj (G' y), hProjected]
  · have hPfix : P (D y) = D y := congrArg (fun A : Op x.H => A y) hPD
    apply wave_extensionality x.F
    intro n
    have hD := movingMassGate_wave (fockCoordinates x.F) c.hbar (scale i) σ hcut
      (movingOrderedWaitTaylorMassProfile_measurable c a) movingOrderedWaitHardCapProfile_measurable
      (movingOrderedWaitTaylorMassProfile_bound c ha) movingOrderedWaitHardCapProfile_bounds n y
    filter_upwards [hG n (D y), hG' n (D y), activationProjection_wave x a i n (D y),
      hD, hy n] with k h₁ h₂ hProject hDy hSupport
    change x.F.wave n (P (D y)) k = _ at hProject
    change x.F.wave n (D y) k = (_ : ℂ) • x.F.wave n y k at hDy
    rw [h₁, h₂]
    by_cases hBand : (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i
    · by_cases hZero : x.F.wave n y k = 0
      · have hz : x.F.wave n (D y) k = 0 := by rw [hDy, hZero, smul_zero]
        simp only [hz, smul_zero]
      · rw [hAgree n k hBand (hSupport hZero)]
    · rw [hPfix, ite_eq_right hBand] at hProject
      simp only [hProject, smul_zero]

end QG.Scalar.Fields
