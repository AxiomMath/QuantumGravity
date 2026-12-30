import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinDyad
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinPair
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinFlight
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! A thin frequency test on the common signed bank. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open QG.Scalar.Geometry (xNorm_eq_of_ae)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem thin_sum {B : Finset ℕ} {D : ℝ} {F : ℕ → ℝ → ℝ} (hB : B.card ≤ 2) (hD : 0 ≤ D)
    (h : ∀ i ∈ B, BroadThinSlope (D/2) (F i)) :
    BroadThinSlope D (fun t => ∑ i ∈ B, F i t) := by
  unfold BroadThinSlope at h
  choose! p hp hb using h
  refine ⟨∑ i ∈ B, p i,HasDerivAt.fun_sum hp,(Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc
    _ ≤ ∑ _i ∈ B, D/2 := Finset.sum_le_sum hb
    _ = B.card * (D/2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 * (D/2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
    _ = D := by ring

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hcap : S.blocks.a ≤ broadThinCap c)

include windows hPay hcap

/-- The bank is chosen at the incident energy, while the test is at
an arbitrary smooth point of the small physical ball. -/
theorem broad_thin_bank :
    ∀ᶠ L : ℝ in atTop, ∀ {e : ℝ} {B : Finset ℕ}, e ≤ c.mass*S.blocks.a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive (c.mass*S.blocks.a) (L*e) B →
    ∀ {H : ↥freeSpace → ℝ}, NewtonKernelPair H →
      (∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
        H (trialStrongPoint h) = normAmp (toEnergy c f)^2 +
          ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) →
    ∀ {y u : Amp}, SmoothEnergy y → Amplitude (toAmp c y) →
      xNorm 2 y ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4) →
      X 2 u → newtonPoint u = newtonGradient H (newtonPoint y) →
    ∀ V : Set Space3, MeasurableSet V → volume V < ⊤ →
      |2 * (pairAmp u (vectorField (V.indicator y))).re| ≤
        L^(1/20:ℝ) * Real.sqrt (volume.real V) := by
  obtain ⟨K,hK,dyad⟩ := broad_thin_dyad S.design trial.stages trial.controls
    trial.positive trial.margin hcap
  obtain ⟨j₀,hWidth⟩ := eventually_atTop.1 (trial.width.eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    broad_thin_schedule windows hPay trial.bounds.scale_pos S.blocks.trialPower j₀ hK]
    with L hL schedule e B he hFloor hB H hH hValue y u hy hf hY hu hg V hV hVol
  let f := toAmp c y
  have hRound := toEnergy_toAmp c y
  have hX : SmoothEnergy (toEnergy c f) := fun m => x_of_ae (hy m) hRound.symm
  have hSmall : xNorm 2 (toEnergy c f) ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4) :=
    (xNorm_eq_of_ae 2 hRound).trans_le hY
  obtain ⟨hv,hn,hs,g,h₀,hg',hd⟩ := broad_thin_flight c hf hX (le_min_iff.mp hSmall).1 hV
  have hAbs (t : ℝ) (k : Space3) (p : _) : ‖g t k p‖ = ‖g 0 k p‖ := by
    rw [h₀]
    exact (hg' t).2.2 k p
  have hStart : xNorm 2 (toEnergy c (g 0)) ≤ Real.sqrt (c.mass*S.blocks.a)/4 := by
    rw [h₀]
    exact (le_min_iff.mp hSmall).2
  apply broad_thin_pair hH (F := fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i)
    hValue hy hu hg hv h₀ hg' hd
  apply thin_sum (F := fun i t => newtonSignedValue S.design trial.stages (g t) L i)
    (hB.card trial.bounds.scale_pos) (by positivity)
  intro i hi
  obtain ⟨hi₀,hj₀,hr,hCost⟩ := schedule he hFloor hB i hi
  apply (dyad hi₀ (hWidth _ hj₀) hL hr (fun t => ⟨(hg' t).1,(hg' t).2.1⟩) hAbs hStart
    hV hVol hv hn hs hd).mono
  apply (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCost (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Radiation
