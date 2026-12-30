import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundPolar

/-! Finite real linear combinations of screened amplitude representatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open private idealColourVelocityPolar_pair idealColourVelocityPolarBra
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundPolar
open private idealColourVelocity_pair idealColourVelocityBra from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
open private idealColourVelocity_eq_of_pair from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws
open private idealColourPower_one_add idealColourPower_smul idealColourPolar_smul
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_add_left idealColourPolar_add_right from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourPolar_smul_right from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial

set_option autoImplicit false

variable {H : Hilbert}

private abbrev idealColourTaylorLabels : Submodule ℝ Amp where
  carrier := {f | Amplitude f}
  zero_mem' := zero_amplitude
  add_mem' := amplitude_add
  smul_mem' r _ hf := amplitude_smul (r : ℂ) hf

private def idealColourTaylorLp : idealColourTaylorLabels →ₗ[ℝ] RealFrameAmbient where
  toFun f := ampLp f
  map_add' f g := ampLp_add f.property g.property
  map_smul' r f := ampLp_smul (r : ℂ) f.property

private def idealColourTaylorPolar (S : Sectors H) (c : Constants) (A : Op H) :
    idealColourTaylorLabels →ₗ[ℝ] idealColourTaylorLabels →ₗ[ℝ] RealFrameAmbient where
  toFun f := {
    toFun g := ampLp (idealColourVelocityPolar S c A f.property g.property)
    map_add' g h := by
      change ampLp (idealColourVelocityPolar S c A f.property (amplitude_add g.property h.property)) = _
      have hg := idealColourVelocityPolar_amplitude S c A f.property g.property
      have hh := idealColourVelocityPolar_amplitude S c A f.property h.property
      exact (ampLp_congr (idealColourVelocityPolar_amplitude S c A _ _) (amplitude_add hg hh)
        (idealColourVelocityPolar_add_right S c A f.property g.property h.property)).trans (ampLp_add hg hh)
    map_smul' r g := by
      change ampLp (idealColourVelocityPolar S c A f.property (amplitude_smul (r : ℂ) g.property)) = _
      have hg := idealColourVelocityPolar_amplitude S c A f.property g.property
      exact (ampLp_congr (idealColourVelocityPolar_amplitude S c A _ _) (amplitude_smul _ hg)
        (idealColourVelocityPolar_real_smul_right S c A f.property g.property r)).trans (ampLp_smul _ hg) }
  map_add' f g := by
    ext h : 1
    change ampLp (idealColourVelocityPolar S c A (amplitude_add f.property g.property) h.property) = _
    have hf := idealColourVelocityPolar_amplitude S c A f.property h.property
    have hg := idealColourVelocityPolar_amplitude S c A g.property h.property
    exact (ampLp_congr (idealColourVelocityPolar_amplitude S c A _ _) (amplitude_add hf hg)
      (idealColourVelocityPolar_add_left S c A f.property g.property h.property)).trans (ampLp_add hf hg)
  map_smul' r f := by
    ext g : 1
    change ampLp (idealColourVelocityPolar S c A (amplitude_smul (r : ℂ) f.property) g.property) = _
    have hg := idealColourVelocityPolar_amplitude S c A f.property g.property
    exact (ampLp_congr (idealColourVelocityPolar_amplitude S c A _ _) (amplitude_smul _ hg)
      (idealColourVelocityPolar_real_smul_left S c A f.property g.property r)).trans (ampLp_smul _ hg)

private theorem idealColourTaylorPolar_norm (S : Sectors H) (c : Constants) (A : Op H)
    {K : ℝ} (hK : (3/c.hbar)*‖A‖ ≤ K) (f g : idealColourTaylorLabels) :
    ‖idealColourTaylorPolar S c A f g‖ ≤ K * normAmp f * normAmp g := by
  change ‖ampLp (idealColourVelocityPolar S c A f.property g.property)‖ ≤ _
  rw [ampLp_norm (idealColourVelocityPolar_amplitude S c A _ _)]
  exact (idealColourVelocityPolar_norm S c A f.property g.property).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

private def idealColourTaylorOne (S : Sectors H) : idealColourTaylorLabels →ₗ[ℝ] H.E where
  toFun f := datedGapPower S 1 f
  map_add' f g := idealColourPower_one_add S f.property g.property
  map_smul' r f := by
    change datedGapPower S 1 ((r : ℂ) • (f : Amp)) = r • datedGapPower S 1 (f : Amp)
    rw [idealColourPower_smul S _ 1 f.property, pow_one]
    rfl

private def idealColourTaylorTwoPolar (S : Sectors H) :
    idealColourTaylorLabels →ₗ[ℝ] idealColourTaylorLabels →ₗ[ℝ] H.E where
  toFun f := {
    toFun g := idealColourPolar S f g
    map_add' g h := idealColourPolar_add_right S g.property h.property f.property
    map_smul' r g := idealColourPolar_smul_right S (r : ℂ) f.property g.property }
  map_add' f g := by
    ext h : 1
    exact idealColourPolar_add_left S f.property g.property h.property
  map_smul' r f := by
    ext g : 1
    exact idealColourPolar_smul S (r : ℂ) f.property g.property

private theorem idealColourTaylorTwoPolar_diag (S : Sectors H) (f : idealColourTaylorLabels) :
    idealColourTaylorTwoPolar S f f = (2 : ℂ) • datedGapPower S 2 (f : Amp) := by
  change idealColourPolar S (f : Amp) (f : Amp) = _
  unfold idealColourPolar
  rw [← two_smul ℂ (f : Amp), idealColourPower_smul S (2 : ℂ) 2 f.property]
  norm_num
  module

private theorem idealColourTaylorPolar_diag (S : Sectors H) (c : Constants) (A : Op H)
    (f : idealColourTaylorLabels) :
    idealColourTaylorPolar S c A f f = ampLp (idealColourVelocity S c A f.property) := by
  change ampLp (idealColourVelocityPolar S c A f.property f.property) = _
  apply ampLp_congr (idealColourVelocityPolar_amplitude S c A _ _)
    (idealColourVelocity_amplitude S c A _)
  apply idealColourVelocity_eq_of_pair (idealColourVelocityPolar_amplitude S c A _ _)
    (idealColourVelocity_amplitude S c A _)
  intro a ha
  rw [idealColourVelocityPolar_pair S c A f.property f.property ha,
    idealColourVelocity_pair S c A f.property ha]
  unfold idealColourVelocityPolarBra idealColourVelocityBra
  have h := idealColourTaylorTwoPolar_diag S f
  change idealColourPolar S (f : Amp) (f : Amp) = _ at h
  rw [h, map_smul, inner_smul_right]
  ring

private theorem idealColourTaylor_bilinear_sum
    {V E : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid E] [Module ℝ E]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] E) (f : ℕ → V) (m : ℕ) (t : ℝ) :
    B (∑ j ∈ Finset.range m, t^j • f j) (∑ j ∈ Finset.range m, t^j • f j) =
      ∑ p ∈ (Finset.range m ×ˢ Finset.range m), t^(p.1+p.2) • B (f p.1) (f p.2) := by
  rw [Finset.sum_product]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
    ← mul_smul, ← pow_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]

end QG.Scalar.Dynamics.Radiation
