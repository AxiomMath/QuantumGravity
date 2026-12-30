import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The occupied carrier below a physical energy ceiling has a finite count window. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private occupiedProjection_wave from QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem anchor_count (c : Constants) (W : Windows) (Ec : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    let X : Op completedHilbert :=
      let E : Op completedHilbert := (base c).F.energy.P (Iic d)
      occupiedProjection c W Ec * E
    let n := ⌈(d / c.mass)^3⌉₊
    let P : Op completedHilbert := (base c).F.number.P (Ioc 4 (n : ℝ))
    P * X = X := by
  intro X n P
  have hCeil : (d / c.mass)^3 ≤ (n : ℝ) := by
    change (d / c.mass)^3 ≤ (⌈(d / c.mass)^3⌉₊ : ℝ)
    rw [natCast_ceil_eq_intCast_ceil (pow_nonneg (div_nonneg hd (mass_pos c).le) 3)]
    exact Int.le_ceil _
  let F : Fock completedHilbert c.hbar := (base c).F
  let E : Op completedHilbert := F.energy.P (Iic d)
  apply ContinuousLinearMap.ext
  intro v
  change P (X v) = X v
  have hX : X v = occupiedProjection c W Ec (E v) := rfl
  apply wave_extensionality F
  intro m
  have hEnergy : F.wave m (E v) =ᵐ[volume] fun k =>
      if (freeTotal c.hbar k).1 ∈ Iic d then F.wave m v k else 0 :=
    energy_wave (x := base c) measurableSet_Iic m v
  filter_upwards [F.count (Ioc (4 : ℝ) (n : ℝ)) measurableSet_Ioc m (X v),
    hEnergy, occupiedProjection_wave c W Ec m (E v),
    occupiedProjection_support c W Ec (E v) m] with k hp he hOcc hSupport
  change F.wave m (F.number.P (Ioc (4 : ℝ) (n : ℝ)) (X v)) k = _
  rw [hp]
  by_cases hm : (m : ℝ) ∈ Ioc 4 (n : ℝ)
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    funext σ
    by_contra hσ
    have hWave : F.wave m (X v) k σ ≠ 0 := fun hzero => hσ hzero.symm
    have hCarrier := hSupport σ (hX ▸ hWave)
    have hCut : (freeTotal c.hbar k).1 ≤ d := by
      by_contra hOut
      apply hWave
      have hOutside : (freeTotal c.hbar k).1 ∉ Iic d := hOut
      have hZero : F.wave m (X v) k = 0 := by
        rw [hX, hOcc, ite_eq_left hCarrier, he, ite_eq_right hOutside]
      exact congrFun hZero σ
    have hNonneg : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg (k i))
    have hPow : ((freeTotal c.hbar k).1 / c.mass)^3 ≤ (d / c.mass)^3 :=
      pow_le_pow_left₀ (div_nonneg hNonneg (mass_pos c).le)
        (div_le_div_of_nonneg_right hCut (mass_pos c).le) 3
    have hFive : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hCarrier.2.1
    exact hm ⟨(by norm_num : (4 : ℝ) < 5).trans_le hFive,
      (hCarrier.2.2.1.trans hPow).trans hCeil⟩

end QG.Scalar.Integration.RegisteredSplitting
