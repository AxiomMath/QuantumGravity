import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftInsertion
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Canonical Scattering Fields Radiation QG.Spectral
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- A graph price for the particle comparison at soft endpoints. -/
def SoftParticlePrice (f : Factors x) (S : Sectors x.H) (stage : ℝ → ℕ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ M : ℕ → ℝ, (∀ j, 0 ≤ M j) → ∃ k : ℕ, ∀ᶠ L : ℝ in atTop,
    ∀ {b A : ℝ}, L⁻¹ ≤ b → 0 ≤ A → ∀ {y : Amp}, SmoothEnergy y →
      (∀ j, xNorm j y ≤ M j) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1 + (stage (L^5) : ℝ)) ≤ ε →
      xNorm 2 y + normAmp (toAmp c y) + xNorm 2 y ≤ A * b →
      ∀ {u : x.H.E}, x.F.energy.graphBound k ((fittedFrame f S L 1 y).symm u) A →
        ParticleColumn f S L b y y (normAmp y ^ 2) u A

/-- The radial insertion error at a soft endpoint fits the particle price
on the entire controlled input graph. -/
theorem softParticlePrice_of_radial (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    SoftParticlePrice f S R₀.d.windows.stage := by
  obtain ⟨ε, hε, hInsert⟩ := softEnergy_reached_radial_graph R₀ S hF hControl hLower hUpper
    hd₀ hRadial hRadialInv hOrders
  refine ⟨ε, hε, fun M hM => ?_⟩
  obtain ⟨k, _, hInsert⟩ := hInsert M hM 0 (ξ := 1/2) (by norm_num) (by norm_num)
  refine ⟨k+1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hInsert] with L hL hInsert
  intro b A hb hA y hy hY hAmp hStage hSize u hu
  let v := (fittedFrame f S L 1 y).symm u
  obtain ⟨z, hz, hzn⟩ := hu
  have hGraph (j : ℕ) (hj : j ≤ k+1) : x.F.energy.graphBound j v A := by
    obtain ⟨w, hw, hwn⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr hj) hz
    exact ⟨w, hw, hwn.trans hzn⟩
  have hOne : (S.fock c.hbar).energy.graphBound 1 v A := by
    rw [← hF]
    simpa only [Nat.cast_one] using hGraph 1 (by omega)
  refine ⟨hy, hAmp, hy 2, hSize, hOne, Or.inr ⟨rfl, rfl, ?_⟩⟩
  intro a ha
  rw [fittedDisplacement_eq_soft S one_ne_zero] at ha ⊢
  obtain ⟨err, herr, hErr⟩ := hInsert hy hY hAmp hStage (hGraph k (Nat.le_succ k)) ha
  have hPrice : L ^ (-3 + 1/2 : ℝ) ≤ b := by
    refine le_trans ?_ hb
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨err, herr, ?_⟩
  rw [← hF]
  exact graphBound_mono_carry x.F.energy hErr (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hPrice hA)

end QG.Scalar.Dynamics.Einstein
