import QG.Scalar.Scattering.DatedPackets.DatedTensorVector
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Scattering.DatedPackets.DatedTensorDilation

/-! Pullback of a dated tensor wave on the original count-one carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open QG.Scalar.Binding.PressureFillingDilation (momentumDilation dilation_wave)

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
    {cut : ShearCut} {D : RareGapCut} {L : ℝ}

private theorem normalized_inverse_wave (hF : x.F = S.fock c.hbar) (hL : 0 < L) (v : x.H.E) :
    ∀ᵐ q : Shell 1 ∂volume, ∀ σ : Spins 1,
      x.F.wave 1 ((L : ℂ) • (S.scaling L).symm v) q σ =
        (Real.sqrt L⁻¹ : ℂ) * x.F.wave 1 v (L⁻¹ • q) σ := by
  have hScale : x.F.scaling L = S.scaling L := by rw [hF]; rfl
  have hD := dilation_wave x hL 1 v
  rw [momentumDilation, hScale] at hD
  have hS : x.F.wave 1 ((L : ℂ) • (S.scaling L).symm v) =ᵐ[volume]
      (L : ℂ) • x.F.wave 1 ((S.scaling L).symm v) := by
    rw [hF]
    exact S.wave_smul 1 (L : ℂ) ((S.scaling L).symm v)
  have hPower : L⁻¹ ^ (3 / 2 : ℝ) = L⁻¹ * Real.sqrt L⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (inv_pos.mpr hL),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hFactor : (L : ℂ) * (↑(L⁻¹ ^ (3 / 2 : ℝ)) : ℂ) = (Real.sqrt L⁻¹ : ℂ) := by
    rw [hPower, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  filter_upwards [hS, hD] with q hs hd σ
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul, hd σ, pow_one, ← mul_assoc, hFactor]

/-- Inverse Fock dilation with the physical factor `L` pulls back the
scalar vanishing, both ordered tensor fibre sums, and their integrability. -/
theorem DatedTensorWave.pullback {α γ β : ℂ} {f g : Amp} {v : x.H.E}
    (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (h : DatedTensorWave x cut D 1 α γ β (dilate L f) (dilate L g) v) :
    DatedTensorWave x cut D L α γ β f g ((L : ℂ) • (S.scaling L).symm v) := by
  obtain ⟨hScalar, hTensor⟩ := h
  have hWave := normalized_inverse_wave hF hL v
  have hDilation := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 1))
    (inv_ne_zero hL.ne')
  have hParent : ∀ᵐ q : Shell 1 ∂volume, q 0 ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => (volume : Measure Space3)) 0).ae
      ((volume : Measure Space3).ae_ne 0)
  refine ⟨?_, fun d => ?_⟩
  · filter_upwards [hWave, hDilation.ae hScalar] with q hq hs
    rw [hq, hs, mul_zero]
  · filter_upwards [hWave, hDilation.ae (hTensor d), hParent] with q hq hData hk
    dsimp only at hData ⊢
    simp only [Pi.smul_apply] at hData
    have hFibre (α : ℂ) (f g : Amp) (a b : Axis × Axis) :
        let F := datedTensorFibre c cut D 1 α β (dilate L f) (dilate L g) d a b (L⁻¹ • q 0)
        let G := datedTensorFibre c cut D L α β f g d a b (q 0)
        ((Real.sqrt L⁻¹ : ℂ) * (∫ y, F y) = ∫ y, G y) ∧
          (Integrable F ↔ Integrable G) :=
      datedTensor_dilation c cut D a b d α β hL f g hk
    constructor
    · rw [hq, hData.1, mul_add]
      simp only [Finset.mul_sum, (hFibre α f g _ _).1, (hFibre γ g f _ _).1]
    · intro a b
      exact ⟨(hFibre α f g a b).2.mp (hData.2 a b).1,
        (hFibre γ g f a b).2.mp (hData.2 a b).2⟩

end QG.Scalar.Scattering
