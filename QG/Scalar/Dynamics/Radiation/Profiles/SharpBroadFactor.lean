import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! Factorization of the actual broad Newton mask on its energy cap. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows energy)

namespace QG.Scalar.Dynamics.Radiation

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- On the original energy cap the carrier may be applied before or after the profile. -/
theorem broad_factor (Y : NewtonRows Z visible Ec δ a) (j i : ℕ) (P : Op completedHilbert)
    (wave : ∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
      ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k)
    {v : completedHilbert.E}
    (hv : boundedEnergy (base c) (c.mass * (r (Z.window.d+i))^2) v) :
    let H := newtonGlobalSmooth c δ a (r j) (r (Z.window.d+i)) (Z.window.J i)
    Y.mask j i v = P (H v) ∧ Y.mask j i v = H (P v) := by
  let s := r (Z.window.d+i)
  let t : ℝ := Z.window.J i
  let H := newtonGlobalSmooth c δ a (r j) s t
  change Y.mask j i v = P (H v) ∧ Y.mask j i v = H (P v)
  have hResult (n : ℕ) : ∀ᵐ k ∂volume,
      (completedSectors.wave n (Y.mask j i v) k = completedSectors.wave n (P (H v)) k) ∧
      (completedSectors.wave n (Y.mask j i v) k = completedSectors.wave n (H (P v)) k) := by
    have hEnergy := energy_wave (x := base c) (measurableSet_Iic (a := c.mass * s^2)) n v
    change ∀ᵐ k ∂volume,
      completedSectors.wave n ((base c).F.energy.P (Iic (c.mass * s^2)) v) k =
        (if (freeTotal c.hbar k).1 ∈ Iic (c.mass * s^2)
          then completedSectors.wave n v k else 0) at hEnergy
    change (base c).F.energy.P (Iic (c.mass * s^2)) v = v at hv
    rw [hv] at hEnergy
    filter_upwards [Y.profiles j i n v, wave n (H v), wave n v,
      newton_global_smooth_wave c δ a (r j) s t n v,
      newton_global_smooth_wave c δ a (r j) s t n (P v), hEnergy]
      with k hMask hPH hP hH hHP hCap
    change completedSectors.wave n (H v) k = _ at hH
    change completedSectors.wave n (H (P v)) k = _ at hHP
    change completedSectors.wave n (Y.mask j i v) k =
      ((newtonColourGlobal c W₀ Ec δ a (r j) s t).value n k : ℂ) •
        completedSectors.wave n v k at hMask
    rw [hMask, hPH, hHP, hH, hP]
    by_cases hk : energy c k ≤ s^2
    · constructor
      · simp only [newtonColourGlobal, ite_eq_left hk, Complex.ofReal_mul, smul_smul]
      · simp only [newtonColourGlobal, ite_eq_left hk, Complex.ofReal_mul, smul_smul, mul_comm]
    · have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
      have hOutside : (freeTotal c.hbar k).1 ∉ Iic (c.mass * s^2) := by
        intro hIn
        apply hk
        change (freeTotal c.hbar k).1 / c.mass ≤ s^2
        rw [div_le_iff₀ hMass, mul_comm]
        exact hIn
      have hZero : completedSectors.wave n v k = 0 := by
        simpa only [ite_eq_right hOutside] using hCap
      simp only [hZero, smul_zero, and_self]
  exact ⟨completedSectors.ext (fun n => (hResult n).mono fun _ h => h.1),
    completedSectors.ext (fun n => (hResult n).mono fun _ h => h.2)⟩

end QG.Scalar.Dynamics.Radiation
