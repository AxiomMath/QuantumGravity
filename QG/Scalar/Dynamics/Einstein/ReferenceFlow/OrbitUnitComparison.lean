import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitAnnularRegistered
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherBank
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherOrders
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingRegistered
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitEquation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitTest
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitVanish

/-! `sp:II:dy:fit-theorem`. The tracked signed solution supplies all the label orders and
the physical fluctuation on a single bank. The incident threshold may also pay for
selection and laboratory placement, which both precede the moving date. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (AmpCore TangentBound xNorm_nonneg)
open QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

open Canonical.CellRegion (scale)

/-- Choose the continuation, live bank and small input before taking
the signed solution. The same physical equation controls every fixed
order and the limiting tangent, including at zero incident energy. -/
theorem orbit_unit_comparison (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      S.blocks.a ≤ a₀ → S.blocks.a ≤ highFlightCap c →
      (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) → HighTrialAngular S.design trial.stages →
    ∀ {γ : ℝ}, 0 < γ → ∃ δ > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {u : Amp} {t : ℝ}, AmpCore c u → xNorm 6 u ≤ D.e.small → |t| * xNorm 6 u ≤ D.e.time →
    ∀ (H : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp}, Tendsto L atTop atTop →
    ∀ hl : ∀ n, 0 < L n, BroadEntry c L (fun _ => 1) x →
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (x n)) - u)) atTop (𝓝 0) →
      (xNorm 6 u = 0 → ∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0)) →
    ∃ T > |t|, (∀ᶠ n in atTop, (1+(T+1))*xNorm 6 (toEnergy c (x n)) ≤ γ) ∧
    ∃ B : ℕ → Finset ℕ,
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) ∧
    ∀ {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n)) →
      OrbitUnitMotion S trial H hl B T y z u (D.e.flow u t) t := by
  obtain ⟨a₁,ha₁,track⟩ := orbit_tracking_registered c
  obtain ⟨a₂,ha₂,annular⟩ := orbit_annular_registered c
  obtain ⟨a₃,ha₃,bank⟩ := orbit_higher_bank c
  refine ⟨min (min a₁ a₂) a₃,lt_min (lt_min ha₁ ha₂) ha₃,?_⟩
  intro A S bits ℓ C₀ trial hScale ha hWide hAngular γ hγ
  obtain ⟨h12,h3⟩ := le_min_iff.mp hScale
  obtain ⟨h1,h2⟩ := le_min_iff.mp h12
  obtain ⟨r,C,K,γ₁,hr,hOne,hRadius,hC,hK,hSmall,hγ₁,eqn⟩ :=
    orbit_unit_equation S trial ha hWide hAngular
  obtain ⟨γ₂,hγ₂,screen⟩ := orbit_unit_test S trial ha hWide hAngular
  obtain ⟨δ₁,hd₁,τ₁,ht₁,hCentre⟩ :=
    track S trial h1 hr hOne hRadius (lt_min hγ (lt_min hγ₁ hγ₂))
  obtain ⟨δ₂,hd₂,τ₂,ht₂,hTangent⟩ := annular S trial h2 hr hRadius
  refine ⟨min δ₁ δ₂,lt_min hd₁ hd₂,min τ₁ τ₂,lt_min ht₁ ht₂,?_⟩
  intro r₀ cap horizon D hc hh u t hu huD hWait H L x hL hl hx hClock hLimit hZero
  rcases (xNorm_nonneg 6 u).eq_or_lt with h | hp
  · exact orbit_unit_vanish S trial ha hWide hAngular hγ H h.symm _ t hL hl hClock (hZero h.symm)
  obtain ⟨T,ht,hTime,ref,hPrep,B,hLive,compare⟩ :=
    hCentre D (le_min_iff.mp hc).1 (le_min_iff.mp hh).1 hu.1 hp huD hWait H hL hl hx hLimit
  refine ⟨T,ht,hPrep.mono (fun _ hn => (le_min_iff.mp hn).1),B,hLive,?_⟩
  intro y z grad hArc
  have hT := (abs_nonneg t).trans ht.le
  let f := fun n => highTrialRow S.design trial.stages (hl n)
  let V := fun n => highBank S trial (hl n) (B n)
  have hPath : ∀ᶠ n in atTop,
      OrbitSignedEquation r K T (V n) (toEnergy c (x n)) (y n) (grad n) ∧
      ∀ i ∈ B n, ContDiff ℝ ∞ (f n i) ∧
        ∀ hi : S.blocks.trialPower ≤ i, 1 ≤ L n / scale i →
          OrbitRowReading S.design trial.stages (hl n) hi (f n i) ∧ OrbitRowRegular r C (f n i) := by
    filter_upwards [hL.eventually eqn,hArc,hClock,hLive,hPrep] with n e arc clock live prep
    exact e arc.choose_spec hT clock live (le_min_iff.mp (le_min_iff.mp prep).2).1
  have hRows := hPath.mono fun n hn (_ : 0 < L n) i hi => (hn.2 i hi).2
  have hEq := hPath.mono fun _ hn => hn.1
  obtain ⟨tracking,exit⟩ := compare hC.le hK.le hSmall (f := f) (y := y) (grad := grad) hRows hEq
  have hSize := (hArc.and hEq).mono fun _ h s hs =>
    And.intro (h.1.choose_spec.smooth s) (h.2.size s hs)
  have hInv : ∀ᶠ n in atTop, ∀ b z, V n (newtonTranslate b z) = V n z :=
    hArc.mono fun _ hn => hn.choose_spec.invariant
  obtain ⟨hSmooth,hOrder,hMass⟩ := orbit_reference_entry H hL hl hx hu.1 hLimit
  have jets := bank S trial h3 ref hr hOne hRadius hL hl hMass hLive
    (hPath.mono fun _ hn i hi => (hn.2 i hi).1) hSize tracking
  have hInitial (m : ℕ) : ∃ D ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (y n 0) ≤ D := by
    let d := xNorm m (newtonStrongCentre c u)
    have hd : 0 ≤ d := xNorm_nonneg _ _
    have hNorm := orbit_norm_limit (fun n => hSmooth n m) (newton_centre_smooth c hu.1 m) (hOrder m)
    refine ⟨d+1,by positivity,?_⟩
    filter_upwards [hArc,hNorm.eventually_le_const (lt_add_one d)] with n hn bound
    rwa [hn.choose_spec.initial]
  refine ⟨orbit_higher_orders hr hOne hK.le hSmall hT (hEq.and hInv) hInitial jets,?_⟩
  intro s p W hs hEntry hEnd hScreen
  have hTest := screen hL hl hClock hLive hArc
    (hPrep.mono fun _ hn => (le_min_iff.mp (le_min_iff.mp hn).2).2)
    (hs.abs.eventually_le_const ht) hScreen
  have hBound := hTest.mono fun _ hn => hn.1
  refine ⟨hBound,fun hz => (hp.ne hz.symm).elim,fun _ => ⟨?_,exit hs hEntry hEnd⟩⟩
  let P n q := highPhaseSymmetrizer (V n) (newtonPoint (y n q))
  refine hTangent D (le_min_iff.mp hc).2 (le_min_iff.mp hh).2 hu hp huD ht hTime ref
    H hL hl hs hMass hLive hC.le hK.le (f := f) hRows
    (hEq.mono fun _ hn => hn.jets) hInv hSize tracking (jets 2)
    (P := P) ?_ (hTest.mono fun _ hn => hn.2) ⟨2,hBound⟩
  filter_upwards [hArc] with n hn q _ w hw
  obtain ⟨_,h⟩ := hn
  refine ⟨high_phase_smooth h.price.1 h.price.2.1 h.invariant (h.smooth q) hw,?_⟩
  dsimp only [P,highPhaseSymmetrizer]
  rw [high_phase_lift_point,add_apply,ContinuousLinearMap.id_apply]
  rfl

end QG.Scalar.Dynamics.Einstein
