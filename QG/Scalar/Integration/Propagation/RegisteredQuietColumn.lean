import QG.Scalar.Integration.Propagation.RegisteredQuietAperture
import QG.Scalar.Integration.Propagation.RegisteredQuietScaled

/-! V, comparison and orbit. One polynomial in the normalized
ordinary centre and one comoving graph norm control the entire
active read, for an arbitrary cut Weyl and input column. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Recognition Fields QG.Spectral
open private length_pos from QG.Scalar.Integration.Propagation.RegisteredQuietExterior
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

def price (c : Constants) (n : ℕ) (C a M : ℝ) :=
  ((C * M + 2) / (c.length * (a/2))) ^ n +
    ((1 + C * (c.length * M) + c.hbar * (c.length * M) ^ 2) / c.mass) ^ (3*n)

theorem price_nonneg (c : Constants) (n : ℕ) {C a M : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 ≤ M) : 0 ≤ price c n C a M := by
  have hl := length_pos c
  have hμ := mass_pos (c := c)
  have hq := c.quantum
  unfold price
  positivity

private theorem weight_bound {f : Amp} (hf : Amplitude f)
    {m j : ℕ} (hm : m ≤ j) (hw : Amplitude (weightAmp (labelWeight j) f)) :
    normAmp (weightAmp (labelWeight m) f) ≤ normAmp (weightAmp (labelWeight j) f) := by
  simpa only [one_mul] using
    (weightAmp_budget hf (LabelBounds.measurable_labelWeight m) hw zero_le_one fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _), one_mul]
      exact labelWeight_mono hm k).2

/-- The constants precede the stage, date, preparation and column.
The residual is the full quadratic Wick action after recentering. -/
def ColumnBound (S : Sectors x.H) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (E : Shear c) (B : WhiteBasis) {R a b M : ℝ}, 1 ≤ R → 1 ≤ R*c.length → 0 < a →
    ∀ {g : Amp}, Amplitude g → ∀ s : Amp,
    selectedReceiverCenterEnergy E (R*c.length) g ∈ Icc a b →
    (∀ m, Amplitude (weightAmp (labelWeight m) (selectedCutCenter E (R*c.length) g))) →
    normAmp (weightAmp (labelWeight (3*n+5)) (selectedCutCenter E (R*c.length) g)) ≤ M →
    ∀ {u w : x.H.E},
      selectedCutResidual E S B (R*c.length) g s u ∈ movingEnergyCore (S.fock c.hbar).energy →
      Graph ((S.fock c.hbar).energy.power ((3*n:ℕ):ℝ))
        (selectedCutResidual E S B (R*c.length) g s u) w →
      ‖activePart x (lower c a) (upper c b) R (E.W S B g (x.F.D s u))‖ ≤
        R⁻¹ ^ n * price c n C a M * ‖w‖

theorem columns (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ColumnBound (x := x) S n C := by
  obtain ⟨C,hC,hoff⟩ := off_aperture S hF n
  obtain ⟨D,hD,hband⟩ := scaled_band S hF n
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro E B R a b M hR hL ha g hg s he hw hM u w hu hW
  let L := R * c.length
  let f := selectedCutCenter E L g
  let y := E.W S B g (x.F.D s u)
  let v := selectedCutResidual E S B L g s u
  let t := normAmp (weightAmp (labelWeight (n+1)) f)
  let z := normAmp (weightAmp (labelWeight (3*n+5)) f)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hf : Amplitude f :=
    line_valid (dilate_valid (inv_pos.mpr hL₀) (amplitude_add hg (config_valid _))) _
  have ht : t ≤ M := (weight_bound hf (by omega : n+1 ≤ 3*n+5) (hw _)).trans hM
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hz : z ≤ M := hM
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hM₀ := hz₀.trans hz
  have hR₀ := zero_lt_one.trans_le hR
  have hμ := mass_pos (c := c)
  have hl := length_pos c
  have hq := c.quantum
  have hDC := le_max_right C D
  have hCC := le_max_left C D
  have hE := (S.energyScale c.quantum).nonnegative
  have hlow : ‖movingCorePower (S.fock c.hbar).energy n ⟨v, hu⟩‖ ≤ ‖w‖ := by
    obtain ⟨w',hw',hle⟩ := powerMono hE
      (Nat.cast_le.mpr (by omega : n ≤ 3*n)) hW
    rw [graphUnique (movingCorePower_graph _ n ⟨v,hu⟩) hw']
    exact hle
  have hb := hband hR hL hf (hw _) hW
  have hword : ‖bandCut c S R y‖ = ‖bandCut c S R (S.scaling L (S.displacement (L • f) v))‖ := by
    obtain ⟨γ,hγ,h⟩ := selectedCut_centeredWord E S B hL₀ hg s
    unfold y
    rw [hF, h u, map_smul, norm_smul, hγ, one_mul]
  refine (RegisteredQuiet.split S hF _ _ _ y).trans ?_
  rw [hword, price, mul_add, add_mul]
  apply add_le_add
  · refine (hoff E B hL ha hg s he hw hu).trans ?_
    change R⁻¹ ^ n * ((C * t + 2) / (c.length * (a/2))) ^ n *
      ‖movingCorePower (S.fock c.hbar).energy n ⟨v,hu⟩‖ ≤ _
    gcongr
  · refine hb.trans ?_
    change R⁻¹ ^ n * ((1 + D * (c.length * z) + c.hbar * (c.length * z)^2) / c.mass) ^ (3*n) *
      ‖w‖ ≤ _
    gcongr

end QG.Scalar.Integration.RegisteredQuiet
