import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

/-! The physical energy band as two closed lower spectral rays. -/

noncomputable section

open MeasureTheory Metric Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open Scattering.RadialRegistration (base)
open private labEnergyProjection_wave from QG.Scalar.Laboratory.Controls.LabPacketEnergy

set_option autoImplicit false

private abbrev signedEnergyLeg (c : Constants) (σ : ℝ) (k : Space3) : ℝ :=
  (σ * c.hbar) * ‖k‖

private theorem signedEnergyLeg_measurable (c : Constants) (σ : ℝ) :
    Measurable (signedEnergyLeg c σ) :=
  measurable_const.mul continuous_norm.measurable

/-- The signed free-energy observable is the sum of the signed energies
of the individual legs, including the vacuum value zero. -/
def newtonHitSignedEnergy (c : Constants) (σ : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable (signedEnergyLeg c σ) (signedEnergyLeg_measurable c σ)

/-- The one-leg function for signed free energy is measurable and has null
levels on every momentum band when the sign coefficient is nonzero. -/
theorem newton_hit_signed_energy_profile (c : Constants) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ h : Space3 → ℝ, Measurable h ∧
      (∀ n (p : Shell 1) (q : Shell n),
        (newtonHitSignedEnergy c σ).value (1+n) (Fin.append p q) =
          h (p 0) + (newtonHitSignedEnergy c σ).value n q) ∧
      ∀ t : ℝ, ∀ᵐ k ∂volume, h k ≠ t := by
  refine ⟨signedEnergyLeg c σ, signedEnergyLeg_measurable c σ, ?_, ?_⟩
  · intro n p q
    change ∑ j : Fin (1+n), signedEnergyLeg c σ ((Fin.append p q) j) = _
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
    rfl
  · intro t
    have hcoeff : σ * c.hbar ≠ 0 := mul_ne_zero hσ c.quantum.ne'
    have hLevel : {k : Space3 | signedEnergyLeg c σ k = t} =
        sphere 0 (t / (σ * c.hbar)) := by
      ext k
      change (σ * c.hbar) * ‖k‖ = t ↔ k ∈ sphere 0 (t / (σ * c.hbar))
      rw [mem_sphere, dist_zero_right, eq_div_iff hcoeff, mul_comm ‖k‖]
    exact ae_iff.mpr (by
      simpa only [not_not, hLevel] using
        Measure.addHaar_sphere volume (0 : Space3) (t / (σ * c.hbar)))

private theorem signedEnergy_value (c : Constants) (σ : ℝ) {n : ℕ} (k : Shell n) :
    (newtonHitSignedEnergy c σ).value n k = σ * (freeTotal c.hbar k).1 := by
  simp only [newtonHitSignedEnergy, sharpAdditiveObservable, signedEnergyLeg, freeTotal_time,
    Finset.mul_sum, mul_assoc]

private theorem hit_signed_energy_event (c : Constants) (σ : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (base c).F.energy.P ((σ * ·) ⁻¹' B) =
      ((newtonHitSignedEnergy c σ).spectral completedSectors).P B := by
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  have hPre : MeasurableSet ((σ * ·) ⁻¹' B) :=
    (measurable_const.mul measurable_id) hB
  filter_upwards [labEnergyProjection_wave (base c) hPre n v,
    (newtonHitSignedEnergy c σ).spectral_event completedSectors B hB n v] with k hL hR
  rw [signedEnergy_value] at hR
  exact hL.trans hR.symm

/-- The upper ray of physical energy is a lower ray of the negative
additive energy. The endpoint is included. -/
theorem newton_hit_energy_upper_ray (c : Constants) (a : ℝ) :
    (base c).F.energy.P (Ici a) =
      ((newtonHitSignedEnergy c (-1)).spectral completedSectors).P (Iic (-a)) := by
  rw [← hit_signed_energy_event c (-1) measurableSet_Iic]
  congr 1
  ext e
  simp

/-- The lower ray of physical energy uses the positive additive energy. -/
theorem newton_hit_energy_lower_ray (c : Constants) (b : ℝ) :
    (base c).F.energy.P (Iic b) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic b) := by
  rw [← hit_signed_energy_event c 1 measurableSet_Iic]
  simp

/-- The variable closed energy band used in the colour tests factors into
two lower rays of opposite signed energies, with both endpoints retained. -/
theorem newton_hit_colour_band_rays (c : Constants) (d k : ℝ) :
    (base c).F.energy.P (newtonColourBand d k) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic (d + k * (d/1000))) *
        ((newtonHitSignedEnergy c (-1)).spectral completedSectors).P (Iic (-(d - k * (d/1000)))) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let a := d - k * (d/1000)
  let b := d + k * (d/1000)
  have hFactor : E.P (newtonColourBand d k) = E.P (Iic b) * E.P (Ici a) := by
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Ici, inter_comm]
    rfl
  exact hFactor.trans (congrArg₂ (fun (A B : Op completedHilbert) => A * B)
    (newton_hit_energy_lower_ray c b) (newton_hit_energy_upper_ray c a))

end QG.Scalar.Laboratory
