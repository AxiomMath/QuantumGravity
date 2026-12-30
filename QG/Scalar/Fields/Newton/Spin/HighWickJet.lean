import QG.Scalar.Fields.Newton.Readings.HighSecond
import QG.Scalar.Fields.Newton.Spin.HighVariation
import QG.Scalar.Fields.Newton.Spin.HighSpinDegree
import QG.Scalar.Fields.Newton.Spin.HighSpinProject
import QG.Scalar.Fields.Newton.Spin.NewtonWickJet
import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

/-! The full polynomial on the common domain of the selected trial.
The prices are chosen before the two scales or the curve of centres. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private movingCorePower_zero from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "J" => S.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- A finite degree sum has a common joint graph bound. This lets us
extend its projected action from exponential columns to the whole core. -/
theorem high_spin_polynomial (N : ℕ) {d K : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    (A : ℕ → ℝ → EndJ) (hA : ∀ q, HighSpinBand S c q d K (A q)) (t : ℝ) (z : ℂ) :
    ∃ (m : ℕ) (C : ℝ), ∀ v : Core,
      ‖((∑ q ∈ Finset.range (N+1), z^q • A q t) v).val‖ ≤ C*‖movingCorePower J m v‖ := by
  choose C hC price using fun q => high_spin_graph S c q 0 hd
  let B := fun q => ‖z^q‖ * (C q * K)
  let m := (N+1)/2+2
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have hBound : movingCoreBound (∑ q ∈ Finset.range (N+1), z^q • A q t) 0 m
      (∑ q ∈ Finset.range (N+1), B q) := by
    apply movingCoreBound_sum _ _ B
    intro q hq
    have hqN := Finset.mem_range.mp hq
    apply movingCoreBound_smul
    exact movingCoreBound_mono_input hJ (by unfold m; omega) (mul_nonneg (hC q) hK)
      (price q hK (hA q) t)
  exact ⟨m,_,fun v => by simpa only [movingCorePower_zero] using hBound v⟩

/-- The compressed physical row and its scalar read use the same curve,
with a fixed common transfer width and prices for all label orders.
The physical cutoff acts on the right before compression and on the left
of the exact polynomial. -/
def HighWickJet (c : Constants) (j : ℕ) (a : ℝ)
    (T : ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : {g : Amp // Amplitude g} → ℂ) : Prop :=
  let x := RadialRegistration.base c
  let G := completedSectors.jointEnergy c.hbar 1
  ∃ d ≥ (1:ℝ), ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧ ∃ N : ℕ,
    ∀ {L r : ℝ}, 1 ≤ L → ∀ hr : 1 ≤ r,
      L ≤ ((j:ℝ)+1)^7*r → r ≤ ((j:ℝ)+1)*L →
      let P : Op completedHilbert := x.F.energy.P (Iic (c.mass*(4*a*r)))
      ∃ Z : Op completedHilbert, ‖Z‖ ≤ C 0 ∧
        P * carry (completedSectors.scaling r) (T r hr) * P = P * Z * P ∧
        ∀ {f : ℝ → Amp}, (∀ s, Amplitude (f s)) →
          (∀ s m, Amplitude (weightAmp (labelWeight m) (f s))) →
          Continuous (fun s => ampLp (f s)) → (∀ s, Amplitude (toEnergy c (f s))) →
          (∀ s, L * normAmp (toEnergy c (f s))^2 ≤ 2*(c.mass*a)*r) →
          ∃ A : ℕ → ℝ → Module.End ℂ (movingEnergyCore G),
            (∀ q, HighSpinBand completedSectors c q d (C 0) (A q)) ∧
            (∀ I, HighVariation c I (A 1) (A 2)) ∧
            (∀ s, HighSecond c (f s) (newtonShellValue t L r) (A 2 s)) ∧
            (∀ q > N, ∀ s, A q s = 0) ∧ ∀ s,
              let b := newtonShellValue t L r
              let V := (completedSectors.displacement (L • f s)).trans (completedSectors.scaling L)
              |b (f s)| ≤ C 0 ∧ A 0 s = (b (f s):ℂ) • 1 ∧
              (∃ D : Amp, NewtonJetLine completedSectors (f s) b D (A 1 s) (C 321) ∧
                ∀ p, normAmp (weightAmp (labelWeight p) D) ≤ C p) ∧
              ∀ v : movingEnergyCore G,
                P (Z (V v.val)) = P (V ((∑ q ∈ Finset.range (N+1),
                  ((L⁻¹:ℝ):ℂ)^q • A q s) v).val)

end QG.Scalar.Fields
