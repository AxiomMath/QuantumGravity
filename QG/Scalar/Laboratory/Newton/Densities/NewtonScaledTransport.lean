import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledMultiplier
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestPhase

/-! Transport between the scaled wave weight and its Hilbert phase representation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private phaseVectorL2 phaseVectorL2_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private pack phaseRealMul phaseRealMul_ae deweight deweight_measurable deweight_bound
  deweightPhase deweightWave vectorRealMul_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

private theorem test_wave_pack_taper (S : ℝ) (x : ↥freeSpace) {θ : Space3 → ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) :
    ⇑(pack (phaseRealMul hθ hθ₁ (newtonTestPhase S x))) =ᵐ[volume]
      newtonTestWave S (pack (phaseRealMul hθ hθ₁ (weakHilbert x))) := by
  let T := phaseRealMul hθ hθ₁
  let u := newtonTestPhase S x
  let v := weakHilbert x
  filter_upwards [phaseVectorL2_ae (T u), phaseVectorL2_ae (T v),
    ae_all_iff.mpr (phaseRealMul_ae hθ hθ₁ u), ae_all_iff.mpr (phaseRealMul_ae hθ hθ₁ v),
    ae_all_iff.mpr (newton_test_phase_ae S x)] with k hu hv hTu hTv hw
  change phaseVectorL2 (T u) k = ((1 + (‖k‖ / S) ^ 2 : ℝ) : ℂ) • phaseVectorL2 (T v) k
  rw [hu, hv]
  ext i : 1
  change (T u).ofLp i k = ((1 + (‖k‖ / S) ^ 2 : ℝ) : ℂ) * (T v).ofLp i k
  rw [hTu i, hTv i, hw i]
  ring

private theorem deweight_phase_injective : Function.Injective deweightPhase := by
  intro x y h
  ext i : 1
  apply Lp.ext
  filter_upwards [phaseRealMul_ae deweight_measurable deweight_bound x i,
    phaseRealMul_ae deweight_measurable deweight_bound y i] with k hx hy
  change (deweightPhase x).ofLp i k = _ at hx
  change (deweightPhase y).ofLp i k = _ at hy
  rw [h, hy] at hx
  have hn : (deweight k : ℂ) ≠ 0 := by
    unfold deweight
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  exact mul_left_cancel₀ hn hx.symm

private theorem deweight_test_wave (S : ℝ) (q : Wave)
    (hq : MemLp (newtonTestWave S q) 2 volume) :
    deweightWave (hq.toLp _) = (S⁻¹)^2 • q + (1 - (S⁻¹)^2) • deweightWave q := by
  let a : ℝ := (S⁻¹)^2
  let d := deweightWave q
  change deweightWave (hq.toLp _) = a • q + (1-a) • d
  apply Lp.ext
  filter_upwards [vectorRealMul_ae deweight_measurable deweight_bound (hq.toLp _),
    hq.coeFn_toLp, Lp.coeFn_add (a • q) ((1-a) • d), Lp.coeFn_smul a q,
    Lp.coeFn_smul (1-a) d, vectorRealMul_ae deweight_measurable deweight_bound q]
    with k hw hqk hAdd hqS hdS hd
  change deweightWave (hq.toLp _) k = _ at hw
  change d k = _ at hd
  rw [hw, hqk, newtonTestWave, smul_smul, hAdd, Pi.add_apply, hqS, hdS, Pi.smul_apply,
    Pi.smul_apply, hd]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  have hSymbol : deweight k * (1 + (‖k‖ / S) ^ 2) = a + (1-a) * deweight k := by
    rw [div_eq_mul_inv, mul_pow]
    change deweight k * (1 + ‖k‖ ^ 2 * a) = a + (1-a) * deweight k
    calc
      _ = a * (deweight k * (1 + ‖k‖ ^ 2)) + (1-a) * deweight k := by ring
      _ = _ := by
        have hOne : deweight k * (1 + ‖k‖ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
        rw [hOne, mul_one]
  have hComplex : (deweight k : ℂ) * ((1 + (‖k‖ / S) ^ 2 : ℝ) : ℂ) =
      (a : ℂ) + ((1-a : ℝ) : ℂ) * (deweight k : ℂ) := by exact_mod_cast hSymbol
  rw [hComplex]
  rfl

end QG.Scalar.Laboratory
