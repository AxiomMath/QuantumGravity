import QG.Scalar.Fields.Newton.Evolution.HighLiveJet
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceRegistered
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceSize
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingPath
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingExit

/-! `sp:II:dy:fit-theorem`. Registered positive restart at a moving date. The cap includes
the continuation of the actual finite solution. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private normAmp_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The same uniform comparison gives the physical limit for any
representative of the exit that agrees with the trajectory on the tail. -/
theorem orbit_tracked_exit {c : Constants} (H : Shear c)
    {a r T : ℝ} {u : Amp} {q : ℝ → Amp} (ref : OrbitReference c a r T u q)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {y : ℕ → ℝ → Amp}
    (hTrack : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε)
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t)) (ht : |t| < T)
    {v : Amp} (hv : X 2 v) (hCentre : q t = newtonStrongCentre c v)
    {p : ℕ → Amp} (hp : BroadEntry c L (fun _ => 1) p)
    (he : ∀ᶠ n in atTop, p n = toAmp c (y n (s n))) :
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (p n)) - v)) atTop (𝓝 0) := by
  apply orbit_tracking_exit H ref hL hl hp hs ht hv hCentre
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he,hs.abs.eventually_lt_const ht,hTrack (ε/2) (half_pos hε)]
    with n hn hTime hErr
  rw [dist_zero_right, Real.norm_of_nonneg
    (show 0 ≤ normAmp (toEnergy c (p n) - q (s n)) from Real.sqrt_nonneg _), hn,
    normAmp_ae ((toEnergy_toAmp c (y n (s n))).sub EventuallyEq.rfl)]
  exact (hErr _ hTime.le).trans_lt (half_lt_self hε)

/-- Choose the common scale cap before the trial and the two slab
caps before the history. The signed interval extends strictly past t.
The incident list and all comparison conclusions use this interval. -/
theorem orbit_tracking_registered (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ →
    ∀ {r γ : ℝ}, 0 < r → r ≤ 1 → r ≤ newtonPhaseRadius c S.blocks.a → 0 < γ →
    ∃ δ > (0:ℝ), ∃ τ > (0:ℝ), ∀ {r₀ cap horizon : ℝ}
      (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {u : Amp} {t : ℝ}, SmoothEnergy u → 0 < xNorm 6 u → xNorm 6 u ≤ D.e.small →
      |t| * xNorm 6 u ≤ D.e.time →
    ∀ (H : Shear c) {L : ℕ → ℝ} {x : ℕ → Amp},
      Tendsto L atTop atTop → (∀ n, 0 < L n) → BroadEntry c L (fun _ => 1) x →
      Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (x n)) - u)) atTop (𝓝 0) →
    let q := fun s => newtonStrongCentre c (D.e.flow u s)
    ∃ T > |t|, T * xNorm 6 u ≤ 2 * D.e.time ∧ OrbitReference c S.blocks.a r T u q ∧
      (∀ᶠ n in atTop, (1+(T+1))*xNorm 6 (toEnergy c (x n)) ≤ γ) ∧
    ∃ B : ℕ → Finset ℕ,
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
        (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) ∧
    ∀ {C K : ℝ}, 0 ≤ C → 0 ≤ K → K*r ≤ 1/2 →
    ∀ {f : ℕ → ℕ → E → ℝ} {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      (∀ᶠ n in atTop, ∀ (hl : 0 < L n) i, i ∈ B n → ∀ hi : S.blocks.trialPower ≤ i,
        1 ≤ L n / scale i → OrbitRowReading S.design trial.stages hl hi (f n i) ∧
          OrbitRowRegular r C (f n i)) →
      (∀ᶠ n in atTop, OrbitSignedEquation r K T (fun z => ∑ i ∈ B n, f n i z)
        (toEnergy c (x n)) (y n) (grad n)) →
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε) ∧
      ∀ {s : ℕ → ℝ} {p : ℕ → Amp}, Tendsto s atTop (𝓝 t) → BroadEntry c L (fun _ => 1) p →
        (∀ᶠ n in atTop, p n = toAmp c (y n (s n))) →
        Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo H (L n) (p n)) - D.e.flow u t))
          atTop (𝓝 0) := by
  obtain ⟨a₁,h₁,reference⟩ := orbit_reference_registered c
  obtain ⟨a₂,h₂,track⟩ := orbit_tracking_path c
  refine ⟨min a₁ a₂,lt_min h₁ h₂,?_⟩
  intro A S b ℓ C₀ trial ha r γ hr hUnit hRadius hγ
  obtain ⟨δ₁,hd₁,τ₁,ht₁,hRef⟩ := reference ⟨S.blocks.a_pos,ha.trans (min_le_left _ _)⟩ hr
  obtain ⟨δ₂,hd₂,τ₂,ht₂,hSize⟩ := orbit_reference_size c (half_pos hγ)
  refine ⟨min δ₁ δ₂,lt_min hd₁ hd₂,min τ₁ τ₂,lt_min ht₁ ht₂,?_⟩
  intro r₀ cap horizon D hc hh u t hu hp hs ht H L x hL hl hx hLimit q
  obtain ⟨T,hT,hTime,ref⟩ := hRef D (hc.trans (min_le_left _ _)) (hh.trans (min_le_left _ _))
    hu hp hs ht
  obtain ⟨hSmooth,hOrder,hMass⟩ := orbit_reference_entry H hL hl hx hu hLimit
  obtain ⟨d,hd,hBudget,hLate⟩ := hSize D (hc.trans (min_le_right _ _)) (hh.trans (min_le_right _ _))
    hu hp hs ref.orbit.time hTime hSmooth (hOrder 6)
  obtain ⟨B,hB⟩ := high_live_bank S trial L x
  have hLive := (hMass.eventually_const_lt ref.positive).mono fun n hn =>
    hB n (mul_pos (hl n) hn)
  refine ⟨T,hT,hTime,ref,?_,B,hLive,?_⟩
  · have hT₀ := ref.orbit.time
    filter_upwards [hLate] with n hn
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1+(T+1))).trans ?_
    linarith only [hBudget,mul_nonneg hT₀ hd.le]
  intro C K hC hK hSmall f y grad hRows hPath
  have hTracked := track S trial (ha.trans (min_le_right _ _)) hr hUnit hRadius ref hu H
    hL hl hx hLimit hLive hC hK hSmall (f := f) (y := y) (grad := grad) hRows hPath
  have hExit := (D.e.evolution u _ hu le_rfl ⟨hp,hs⟩).1.2 t
    (abs_le.mp ((le_div_iff₀ hp).mpr ht))
  exact ⟨hTracked,fun {_ _} hDate hEntry hEq =>
    orbit_tracked_exit H ref hL hl hTracked hDate hT hExit.1.1 rfl hEntry hEq⟩

end QG.Scalar.Dynamics.Einstein
