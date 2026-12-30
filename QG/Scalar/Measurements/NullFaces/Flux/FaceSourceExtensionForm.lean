import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionHalf

/-! Pass the physical symplectic identity on individual sources to all affine energy data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields
open scoped InnerProductSpace

variable {B C : ℝ} {F G : Profile} {ι : Type} {r : ι → Profile} {y : ι → Amp}

theorem faceForm_extension (hb : 0 < B)
    (hr : ∀ i, energyDomain positive B (r i)) (hy : ∀ i, Amplitude (y i))
    (hd : ∀ G, energyDomain positive B G → ∀ ε > (0:ℝ),
      ∃ i, energyForm positive B (r i-G) < ENNReal.ofReal ε)
    (hσ : ∀ i j, 2*c.hbar*(pairAmp (y i) (y j)).im = c.hbar*faceSigma B (r i) (r j))
    {f : Profile → Amp} (hf : ∀ F, completed B F → Amplitude (f F))
    (ht : ∀ F, ∀ hF : completed B F, ∀ i : ℕ → ι,
      Tendsto (fun n => faceHalf (hr (i n)).1) atTop (𝓝 (faceHalf hF)) →
      Tendsto (fun n => ampLp (y (i n))) atTop (𝓝 (ampLp (f F))))
    (hF : energyDomain positive B F) (hG : energyDomain positive B G) :
    2*c.hbar*(pairAmp (f F) (f G)).im = c.hbar*faceSigma B F G := by
  obtain ⟨i,hi⟩ := faceEnergy_approx hb hr hd hF
  obtain ⟨j,hj⟩ := faceEnergy_approx hb hr hd hG
  have h₁ := ht F hF.1 i (faceHalf_of_energy_tendsto hb hF (fun n => hr (i n)) hi)
  have h₂ := ht G hG.1 j (faceHalf_of_energy_tendsto hb hG (fun n => hr (j n)) hj)
  have hpair := pair_tendsto (fun n => hy (i n)) (fun n => hy (j n)) (hf F hF.1) (hf G hG.1) h₁ h₂
  have hs := faceSigma_tendsto hb hF hG (fun n => hr (i n)) (fun n => hr (j n)) hi hj
  apply tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_im.continuousAt.tendsto.comp hpair).const_mul (2*c.hbar))
    (hs.const_mul c.hbar)
  exact Eventually.of_forall fun n => hσ (i n) (j n)

end QG.Scalar.Measurements.Stations
