import QG.Scalar.Dynamics.Einstein.Rotations.MiddleFormPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadQuadraticMarginal

/-! The free-energy imaginary form of the middle quadratic. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The full middle quadratic has free-energy imaginary form cost at most
one on the joint cut at the opening radius. -/
theorem middle_imaginary (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (p : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ l : ℝ in atTop, ∀ (I : Finset ℕ) (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))) →
      Amplitude (weightAmp (labelWeight (p+2)) f) →
      normAmp (weightAmp (labelWeight (p+2)) f) ≤ D * openingRadius W 1 l →
      ∀ A : EndJ, (∀ v, (A v).1 = ∑ i ∈ I, (completedSectors.scaling l).symm
        (newtonCubicQuadratic C w i hl hf
          (newtonCubicScaled c hl (newtonJointToFree completedSectors c v)))) →
        BroadImaginary Jc Ec p A 1 := by
  obtain ⟨K,hK,hMarginal⟩ := broad_quadratic_marginal C w p
  let δ := 1/(1+K)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hSmall : K*δ ≤ 1 := calc
    _ ≤ (1+K)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
    _ = _ := by dsimp only [δ]; rw [mul_div_cancel₀ _ (by positivity)]
  filter_upwards [middle_form_price hw p hD hδ] with l hSum
  intro I hl f hf hSoft hWeight hSize A hA
  have hKernel (i : ℕ) : ∃ Q : EndJ, BroadKernel C w i hl hf Q := by
    obtain ⟨_,_,h⟩ := broad_quadratic_joint C w hl i
    obtain ⟨Q,hQ,_⟩ := h hf hSoft
    exact ⟨Q,hQ⟩
  choose Q hQ using hKernel
  have hExact : A = ∑ i ∈ I, Q i := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [LinearMap.sum_apply, Submodule.coe_sum, hA v]
    exact Finset.sum_congr rfl fun i _ => (hQ i v).symm
  let price i := K * (pulseShellCost w i (dilate l (l • f)) *
    (1+l/idealColourCutRadius w i)^p)
  rw [hExact]
  refine (BroadImaginary.sum I (T := Q) (M := price) ?_).mono ?_
  · intro i _
    simpa only [price, mul_assoc] using hMarginal hl i hf hSoft (Q i) (hQ i)
  · dsimp only [price]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hSum I hf hWeight hSize) hK).trans hSmall

end QG.Scalar.Dynamics.Einstein
