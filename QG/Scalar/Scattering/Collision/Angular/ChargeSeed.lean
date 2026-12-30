import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionLipschitz
import QG.Scalar.Scattering.Collision.Generators.Trials
import QG.Scalar.Scattering.Collision.Angular.AngularRepresentatives

/-! The canonical cutoff prescription with its solved unadjusted charge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- The scalar part of `DeflectionLaw` with its explicit unadjusted representative. -/
def OrderedChargeEquation (c : Constants) (A : CollisionData) : Prop :=
  ∀ z > (0 : ℝ),
    let f := fun t => deflection (orderedExponential c A t) t / (t + z / hStar)
    IntegrableOn f (Ioi 0) ∧
      (A.u z)⁻¹ = z⁻¹ + A.fixedPoint⁻¹ + A.strength * ∫ t in Ioi 0, f t

/-- A solved normalized charge for one fixed collision prescription and a
positive chosen strength. The resulting data are obtained by record update. -/
structure ChargeSeed (c : Constants) (A : CollisionData) {strength : ℝ}
    (hs : 0 < strength) where
  trial : ChargeTrial
  equation : OrderedChargeEquation c (withTrialCharge (withSpectralStrength A hs) trial)
  unique : ∀ r : ChargeTrial,
    OrderedChargeEquation c (withTrialCharge (withSpectralStrength A hs) r) → r = trial

namespace ChargeSeed

variable {c : Constants} {A : CollisionData} {strength : ℝ} {hs : 0 < strength}

/-- The original collision data with the chosen strength and solved trial charge. -/
def data (s : ChargeSeed c A hs) : CollisionData :=
  withTrialCharge (withSpectralStrength A hs) s.trial

theorem orderedEquation (s : ChargeSeed c A hs) : OrderedChargeEquation c s.data :=
  s.equation

theorem data_strength (s : ChargeSeed c A hs) : s.data.strength = strength := rfl

theorem data_charge (s : ChargeSeed c A hs) : s.data.u = chargeValue A.fixedPoint s.trial := rfl

/-- The signed windows, radii and contact inputs come from exactly the same data. -/
theorem data_parameters (s : ChargeSeed c A hs) :
    s.data.χ = A.χ ∧ s.data.μ = A.μ ∧ s.data.contact = A.contact ∧
    s.data.edge = A.edge ∧ s.data.fixedPoint = A.fixedPoint ∧
    s.data.bump = A.bump ∧ s.data.adjust = A.adjust ∧
    s.data.R = A.R ∧ s.data.Rs = A.Rs ∧
    s.data.ratio = A.ratio ∧ s.data.ceiling = A.ceiling :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem data_windows (s : ChargeSeed c A hs) (h : WindowSeparation A c) :
    WindowSeparation s.data c := h

/-- The reference and adjusted lifts both see the new charge. The separately
chosen strength only enters the scalar equation. -/
theorem data_prescribedBlock (s : ChargeSeed c A hs) (full : Bool) :
    prescribedBlock s.data c full = prescribedBlock (withTrialCharge A s.trial) c full := rfl

theorem data_cutoff_bounds (s : ChargeSeed c A hs) {T L : ℝ} {budget : ℕ → ℝ}
    (hbudget : ∀ n, A.R n < budget n) (hcap : max (A.R 5) A.Rs < L)
    (hmass : ∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs →
      c.G * m ^ 2 / c.hbar < T) :
    (∀ n, s.data.R n < budget n) ∧ max (s.data.R 5) s.data.Rs < L ∧
      ∀ m > (0 : ℝ), c.vertex * m ≤ max (s.data.R 5) s.data.Rs →
        c.G * m ^ 2 / c.hbar < T :=
  ⟨hbudget, hcap, hmass⟩

end ChargeSeed

/-- Fix the collision prescription first. Every sufficiently small positive
strength gives a charge seed on those same data. -/
theorem exists_chargeSeed_small_strength (c : Constants) (A : CollisionData) :
    ∃ ε > (0 : ℝ), ∀ (strength : ℝ) (hs : 0 < strength), strength < ε →
      Nonempty (ChargeSeed c A hs) := by
  obtain ⟨ε, hε, hex⟩ := existsUnique_orderedCharge_small_strength c A
  refine ⟨ε, hε, ?_⟩
  intro strength hs hsmall
  obtain ⟨r, hr, huniq⟩ := hex strength hs hsmall
  exact ⟨⟨r, hr, huniq⟩⟩

/-- A concrete collision seed from the canonical caps, with prescribed
matching inputs, degree budgets and fixed-point scale. The original caps
are fixed before the spectral strength or its solution is selected. -/
theorem exists_initial_chargeSeed (c : Constants) (T L : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, WindowSeparation A c ∧ A.χ = step ∧ A.μ = μ ∧
      A.contact = contact ∧ A.fixedPoint = g ∧ A.u = trialCharge g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      (∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m ^ 2 / c.hbar < T) ∧
      ∃ ε > (0 : ℝ), ∀ (strength : ℝ) (hs : 0 < strength), strength < ε →
        Nonempty (ChargeSeed c A hs) := by
  obtain ⟨A, hwin, hχ, hμ', hcontact, hg', _, hu, hbump, hadj, hratio, hbudget, hcap, hmass⟩ :=
    initial_trial c T L hT hL budget hb μ contact g 1 hμ hg one_pos
  exact ⟨A, hwin, hχ, hμ', hcontact, hg', hu, hbump, hadj, hratio, hbudget, hcap, hmass,
    exists_chargeSeed_small_strength c A⟩

/-- Collision data with a solved charge and all the canonical initial
cutoff and budget conditions, ready to receive a mixed adjustment. -/
theorem exists_solved_initial_collision (c : Constants) (T L : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ B : CollisionData, WindowSeparation B c ∧ B.χ = step ∧ B.μ = μ ∧
      B.contact = contact ∧ B.fixedPoint = g ∧ B.bump = ⇑bump ∧ B.adjust = 0 ∧ B.ratio = ratio ∧
      (∀ n, B.R n < budget n) ∧ max (B.R 5) B.Rs < L ∧
      (∀ m > (0 : ℝ), c.vertex * m ≤ max (B.R 5) B.Rs → c.G * m ^ 2 / c.hbar < T) ∧
      OrderedChargeEquation c B := by
  obtain ⟨A, hwin, hχ, hμ', hcontact, hg', _, hbump, hadj, hratio, hbudget, hcap, hmass, ε, hε, hex⟩ :=
    exists_initial_chargeSeed c T L hT hL budget hb μ contact g hμ hg
  obtain ⟨s⟩ := hex (ε / 2) (half_pos hε) (half_lt_self hε)
  exact ⟨s.data, s.data_windows hwin, hχ, hμ', hcontact, hg', hbump, hadj, hratio,
    hbudget, hcap, hmass, s.orderedEquation⟩

/-- The measured mixed compression with the same deflection as the canonical
unadjusted series, at every positive fibre. -/
def MeasuredDeflectionAgreement {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) : Prop :=
  ∀ t > (0 : ℝ), ∃ T, MeasuredSG p t T ∧ angularHS T ∧
    deflection T t = deflection (orderedExponential c A t) t

private theorem deflection_congr_ae {B D : AngularKernel} (t : ℝ)
    (h : ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, B v u = D v u) :
    deflection B t = deflection D t := by
  unfold deflection
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with v hv
  apply integral_congr_ae
  filter_upwards [hv] with u hu
  rw [hu]

/-- Once the scalar equation is supplied, the measured deflection comparison
is equivalent to the complete canonical deflection law. -/
theorem deflectionLaw_iff_measuredAgreement {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (hu : OrderedChargeEquation c A) :
    DeflectionLaw p A ↔ MeasuredDeflectionAgreement p A := by
  constructor
  · rintro ⟨B, T, h, _⟩ t ht
    obtain ⟨hexp, hmeas, hHS, _, hdef⟩ := h t ht
    refine ⟨T t, hmeas, hHS, hdef.trans ?_⟩
    exact deflection_congr_ae t (angularExp_unique hexp)
  · intro h
    exact deflectionLaw_of_measured p A h hu

/-- The actual reference series is insensitive to the mixed adjustment. -/
theorem orderedExponential_adjusted_eq (c : Constants) (A : CollisionData) (δ : Adjustment) :
    orderedExponential c (adjusted A δ) = orderedExponential c A :=
  funext fun t => congrArg angularSeries (adjusted_ordered A δ c t)

theorem orderedChargeEquation_adjusted (c : Constants) (A : CollisionData) (δ : Adjustment)
    (h : OrderedChargeEquation c A) : OrderedChargeEquation c (adjusted A δ) := by
  intro z hz
  change IntegrableOn (fun t => deflection (orderedExponential c (adjusted A δ) t) t / (t + z / hStar))
    (Ioi 0) ∧ (A.u z)⁻¹ = z⁻¹ + A.fixedPoint⁻¹ +
      A.strength * ∫ t in Ioi 0, deflection (orderedExponential c (adjusted A δ) t) t / (t + z / hStar)
  rw [orderedExponential_adjusted_eq c A δ]
  exact h z hz

namespace ChargeSeed

variable {c : Constants} {A : CollisionData} {strength : ℝ} {hs : 0 < strength}
variable {x : Realized c}

/-- Assemble `DeflectionLaw` on the solved data using the one remaining
measured-compression comparison. -/
theorem deflectionLaw (s : ChargeSeed c A hs) (p : Packets x)
    (h : MeasuredDeflectionAgreement p s.data) : DeflectionLaw p s.data :=
  (deflectionLaw_iff_measuredAgreement p _ s.equation).2 h

/-- The same assembly after a mixed adjustment, with the measured comparison
still made against the seed's unadjusted series. -/
theorem adjusted_deflectionLaw (s : ChargeSeed c A hs) (δ : Adjustment) (p : Packets x)
    (h : MeasuredDeflectionAgreement p s.data) : DeflectionLaw p (adjusted s.data δ) := by
  apply (deflectionLaw_iff_measuredAgreement p _ (orderedChargeEquation_adjusted c _ δ s.equation)).2
  intro t ht
  change ∃ T, MeasuredSG p t T ∧ angularHS T ∧
    deflection T t = deflection (orderedExponential c (adjusted s.data δ) t) t
  rw [orderedExponential_adjusted_eq c s.data δ]
  exact h t ht

/-- With the measured Hilbert–Schmidt representative given, equality of
deflection is the remaining condition even after adjustment. -/
theorem adjusted_deflectionLaw_of_equality (s : ChargeSeed c A hs) (δ : Adjustment)
    (p : Packets x) (T : ℝ → AngularKernel)
    (hmeas : ∀ t > (0 : ℝ), MeasuredSG p t (T t) ∧ angularHS (T t))
    (heq : ∀ t > (0 : ℝ), deflection (T t) t = deflection (orderedExponential c s.data t) t) :
    DeflectionLaw p (adjusted s.data δ) :=
  s.adjusted_deflectionLaw δ p (fun t ht => ⟨T t, (hmeas t ht).1, (hmeas t ht).2, heq t ht⟩)

end ChargeSeed


end QG.Scalar.Scattering
