import QG.Boson.Cone
import QG.Scalar.Fields.Newton.Cubic.NewtonRadialEnergy
import QG.Spectral.Transport

/-! Radial energy on a free-band column in the inactive fitted region. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- At an inactive column, the free charge cone makes the fitted trial
energy equal to the free time coordinate. The band's lower edge pays
the inverse weight in the exact radial product. -/
theorem high_inactive_radial {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}
    (R₀ : Canonical.RadialProduct.Data pack collision F) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ d > (0 : ℝ), ∀ v w : x.H.E,
      let A := R₀.upper.fit.flat
      let V := R₀.pulse.apply.symm.trans F.radial
      (∀ s, MeasurableSet s → A.P s v = x.F.charge.P s v) →
      x.F.energy.P (Icc (d/2) (2*d)) v = v →
      Graph x.F.energy.operator v w →
        ∃ z, Graph x.F.energy.operator (V v) z ∧
          ‖z - V w‖ ≤ K * ((d/2)^k)⁻¹ * ‖v‖ := by
  obtain ⟨K, hK, hRadial⟩ := newton_radial_energy R₀ k
  refine ⟨K, hK, ?_⟩
  intro d hd v w A V hOutside hBand hw
  let B : Spectral x.H Four := x.F.charge
  let S : Set Four := Prod.fst ⁻¹' Icc (d/2) (2*d)
  let e (p : Four) : ℂ := p.1
  let t (p : Four) : ℂ := newtonTrialEnergy p
  let f (p : Four) : ℂ := ((((1+newtonTrialEnergy p)^k)⁻¹ : ℝ) : ℂ)
  have hS : MeasurableSet S := measurable_fst measurableSet_Icc
  have he : Measurable e := measurable_fst.complex_ofReal
  have ht : Measurable t := measurable_newtonTrialEnergy.complex_ofReal
  have hf : Measurable f :=
    ((measurable_const.add measurable_newtonTrialEnergy).pow_const k).inv.complex_ofReal
  have hFreeBand : B.P S v = v := by
    change x.F.charge.P (Prod.fst ⁻¹' Icc (d/2) (2*d)) v = v
    rwa [← x.F.totalEnergy _ measurableSet_Icc]
  have hFreeCone : B.P ScalarModel.cone v = v := by
    have hZero : B.P ScalarModel.coneᶜ v = 0 := by
      change x.F.charge.P ScalarModel.coneᶜ v = 0
      rw [charge_future x.F c.quantum.le, zero_apply]
    simpa only [hZero, add_zero] using newton_projection_compl B measurableCone v
  have hFixed : A.P (S ∩ ScalarModel.cone) v = v := by
    rw [A.inter S ScalarModel.cone hS measurableCone]
    change A.P S (A.P ScalarModel.cone v) = v
    rw [hOutside _ measurableCone, hFreeCone, hOutside _ hS, hFreeBand]
  have hSupport : ∀ᵐ p ∂A.law v, p ∈ S ∩ ScalarModel.cone := by
    have h := projLaw A (hS.inter measurableCone) v
    rw [hFixed] at h
    rw [h]
    exact ae_restrict_mem (hS.inter measurableCone)
  obtain ⟨hLaw, hEval⟩ := cyclicMatch (fromSpectral A) ((fromSpectral B).repr v)
    (fun s hs => (hOutside s hs).trans ((fromSpectral B).indicator hs v).symm)
  obtain ⟨hDomain, hValue⟩ := (graphSpectral B he).mp ((energyGraph x.F v w).mp hw)
  have hLaw' : A.law v = B.law v := hLaw
  have hTime : Graph (A.mult e) v w :=
    (graphSpectral A he).mpr ⟨hLaw'.symm ▸ hDomain, (hEval e).trans hValue⟩
  have hTrial (p : Four) (hp : p ∈ ScalarModel.cone) : newtonTrialEnergy p = p.1 := max_eq_left hp
  have hTrialGraph : Graph (A.mult t) v w :=
    (graphCongr A he ht (hSupport.mono fun p hp => by simp only [e, t, hTrial p hp.2])).mp hTime
  have hd₂ := half_pos hd
  have hBound : ∀ᵐ p ∂A.law v, ‖f p‖ ≤ ((d/2)^k)⁻¹ * ‖(1 : Four → ℂ) p‖ := by
    filter_upwards [hSupport] with p hp
    have hpLo : d/2 ≤ p.1 := hp.1.1
    have hLe : d/2 ≤ 1+newtonTrialEnergy p := by
      rw [hTrial p hp.2]
      exact hpLo.trans (le_add_of_nonneg_left zero_le_one)
    have hPos := hd₂.trans_le hLe
    simp only [f, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hPos.le k)),
      Pi.one_apply, norm_one, mul_one]
    exact inv_anti₀ (pow_pos hd₂ k) (pow_le_pow_left₀ hd₂.le hLe k)
  obtain ⟨r, hr, hrN⟩ := graphOfDomination hf measurable_const (graphOne A v)
    (inv_nonneg.mpr (pow_nonneg hd₂.le k)) hBound
  obtain ⟨z, hz, hzN⟩ := hRadial v w r hTrialGraph hr
  refine ⟨z, hz, hzN.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hrN hK

end QG.Scalar.Fields
