import QG.Scalar.Scattering.Clustering.FastConversionDilation
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

/-! Positive dilation for freely evolved conversion entries and injected trials. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Canonical.LogMass
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private dilatedSector cartesian_rescale symmetrize_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

variable {c : Constants} {x : Realized c}

private theorem conversion_scaling_wave {a : ℝ} (ha : 0 < a) (n : ℕ) (v : x.H.E) :
    x.F.wave n (x.F.scaling a⁻¹ v) =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave n v) := by
  have hb : 0 < a⁻¹ := inv_pos.mpr ha
  have hd : a⁻¹ ^ (3 / 2 : ℝ) = a⁻¹ * Real.sqrt a⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hw := dilation_wave x ha n v
  rw [momentumDilation_eq_scaling_inv x ha v] at hw
  filter_upwards [hw] with k hk
  funext i
  simpa only [dilatedSector, hd, ← Complex.ofReal_pow, smul_eq_mul] using hk i

/-- The scaled free columns use the time `a * t` after pulling back the active kernel. -/
theorem fastConversion_free_dilate (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (n : ℕ) (K : KernelRS 2 2) {a : ℝ} (ha : 0 < a) (u v : x.H.E) (t : ℝ) :
    RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
      (x.F.free t (x.F.scaling a⁻¹ u)) (x.F.free t (x.F.scaling a⁻¹ v)) =
    RadialForms.lifted x (RadialForms.active p ϑ (some w) (fun k l => K (a • k) (a • l))) n
      (x.F.free (a * t) u) (x.F.free (a * t) v) := by
  have ht : a⁻¹ * (a * t) = t := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hfree (z : x.H.E) : x.F.free t (x.F.scaling a⁻¹ z) =
      x.F.scaling a⁻¹ (x.F.free (a * t) z) := by
    rw [hF]
    change (S.fock c.hbar).free t (S.scaling a⁻¹ z) =
      S.scaling a⁻¹ ((S.fock c.hbar).free (a * t) z)
    simpa only [ht] using S.free_scaling c.quantum (inv_pos.mpr ha) (a * t) z
  rw [hfree u, hfree v]
  exact fastConversion_lift_dilate p ϑ hw n K ha _ _ _ _
    (conversion_scaling_wave ha (2+n) (x.F.free (a * t) u))
    (conversion_scaling_wave ha (2+n) (x.F.free (a * t) v))

/-- Rescaling a physical packet gives the actual Fock dilation of its injection. -/
theorem fastConversion_trial_dilate (p : Packets x) {n : ℕ} {a : ℝ} (ha : 0 < a)
    (u : Sector n) (hu : Ordered (cartesian c u)) :
    p.trial a u = x.F.scaling a⁻¹ (p.inject n u) := by
  have hpull {m : ℕ} {f g : Sector m} (h : f =ᵐ[volume] g) :
      dilatedSector a⁻¹ f =ᵐ[volume] dilatedSector a⁻¹ g := by
    have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell m))
      (inv_ne_zero ha.ne')
    filter_upwards [hscale.ae h] with k hk
    change f (a⁻¹ • k) = g (a⁻¹ • k) at hk
    exact congrArg (fun row : Spins m → ℂ =>
      fun i => (((a⁻¹ * Real.sqrt a⁻¹)^m : ℝ) : ℂ) * row i) hk
  have hordered := ordered_rescale c a ha u hu
  apply wave_extensionality x.F
  intro m
  by_cases hm : m = n
  · subst m
    have hsource := hpull (p.same n u hu)
    have htrial := p.same n (rescalePacket a u) hordered
    rw [cartesian_rescale c a ha u, symmetrize_dilate] at htrial
    exact htrial.trans (hsource.symm.trans (conversion_scaling_wave ha n (p.inject n u)).symm)
  · have hzero := (conversion_scaling_wave ha m (p.inject n u)).trans
      (hpull (p.others n u hu m (Ne.symm hm)))
    have hscaledZero : x.F.wave m (x.F.scaling a⁻¹ (p.inject n u)) =ᵐ[volume] 0 := by
      refine hzero.trans (ae_of_all _ fun k => ?_)
      funext i
      change (((a⁻¹ * Real.sqrt a⁻¹)^m : ℝ) : ℂ) * 0 = 0
      exact mul_zero _
    exact (p.others n (rescalePacket a u) hordered m (Ne.symm hm)).trans hscaledZero.symm

end QG.Scalar.Scattering
