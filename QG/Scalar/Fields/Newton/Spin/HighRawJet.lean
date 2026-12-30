import QG.Scalar.Fields.Newton.Spin.HighWickJet

/-! Common prices of the compressed physical Taylor and Gram rows. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The actual compressed operator, with the whole displaced polynomial
on the joint core.  The width and the degree are paid at order zero.
The higher prices are for the direction of the first variation. -/
def HighRawJet (c : Constants) (a L r : ℝ) (f : ℝ → Amp)
    (T : Op completedHilbert) (t : Amp → ℝ) (B : ℕ → ℝ) : Prop :=
  let J := completedSectors.jointEnergy c.hbar 1
  let P : Op completedHilbert := (base c).F.energy.P (Iic (c.mass*(4*a*r)))
  ∃ N : ℕ, (N:ℝ) ≤ B 0 ∧ ∃ Z : Op completedHilbert, ‖Z‖ ≤ B 0 ∧
    T = P * Z * P ∧
    ∃ A : ℕ → ℝ → Module.End ℂ (movingEnergyCore J),
      (∀ q, HighSpinBand completedSectors c q (B 0) (B 0) (A q)) ∧
      (∀ I, HighVariation c I (A 1) (A 2)) ∧
      (∀ s, HighSecond c (f s) t (A 2 s)) ∧
      (∀ q > N, ∀ s, A q s = 0) ∧ ∀ s,
        let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
        |t (f s)| ≤ B 0 ∧ A 0 s = (t (f s):ℂ) • 1 ∧
        (∃ D : Amp, NewtonJetLine completedSectors (f s) t D (A 1 s) (B 321) ∧
          ∀ p, normAmp (weightAmp (labelWeight p) D) ≤ B p) ∧
        ∀ v : movingEnergyCore J,
          P (Z (V v.val)) = P (V ((∑ q ∈ Finset.range (N+1),
            ((L⁻¹:ℝ):ℂ)^q • A q s) v).val)

end QG.Scalar.Fields
