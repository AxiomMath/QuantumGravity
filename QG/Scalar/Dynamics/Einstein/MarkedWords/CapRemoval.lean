import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps

/-! Energy and removal-moment support from the ordinary and clipped-square caps. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private energyProjection_of_shell freeTotal_eq_mass_mul mass_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private clipSpectrum from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

set_option autoImplicit false

/-- A column with ordinary and clipped-square caps has the two spectral cutoffs used for removal. -/
theorem ClippedCaps.removal {c : Constants} {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (0:ℝ), ∀ {A : ℝ}, 1 ≤ A → ∀ v, ClippedCaps c K A v →
      (base c).F.energy.P (Iic (D * A^(46/15 : ℝ))) v = v ∧
      (clipSpectrum completedSectors).P (Iic (D * A^(23/15 : ℝ))) v = v := by
  let C := max K (K / c.mass)
  have hC : 1 ≤ C := hK.trans (le_max_left _ _)
  obtain ⟨B, hB, hMoment⟩ := response_clipped_moment (c := c) hC
  let D := max K B
  have hMass : 0 < c.mass := mass_pos
  have hK₀ := zero_le_one.trans hK
  refine ⟨D, hK₀.trans (le_max_left _ _), ?_⟩
  intro A hA v hv
  let d := A ^ (5/3 : ℝ)
  have hA₀ := zero_le_one.trans hA
  have hd : 1 ≤ d := Real.one_le_rpow hA (by norm_num)
  have hPrice : d ^ (3/5 : ℝ) ≤ C * A := by
    dsimp only [d]
    rw [← Real.rpow_mul hA₀, show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one]
    exact le_mul_of_one_le_left hA₀ hC
  have hExponent : d ^ (17/20 : ℝ) = A ^ (17/12 : ℝ) := by
    dsimp only [d]
    rw [← Real.rpow_mul hA₀, show (5/3 : ℝ) * (17/20) = 17/12 by norm_num]
  have hCaps (n : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ D * A^(46/15 : ℝ) ∧
        responseMomentObservable.value n k ≤ D * A^(23/15 : ℝ) := by
    have hEnergy := face_energy_read (c := c) (measurableSet_Iic (a := K*d)) v n
    have hProjection : (base c).F.energy.P (Iic (K*d)) v = v := hv.1
    rw [hProjection] at hEnergy
    have hSquare := (clippedSquare c.hbar).spectral_event completedSectors (Iic (K*A^(17/12 : ℝ)))
      measurableSet_Iic n v
    change ∀ᵐ k ∂volume, completedSectors.wave n
        ((clippedSquareSpectrum completedSectors c.hbar).P (Iic (K*A^(17/12 : ℝ))) v) k =
      (if (clippedSquare c.hbar).value n k ≤ K*A^(17/12 : ℝ) then completedSectors.wave n v k else 0)
      at hSquare
    have hSquareProjection :
        (clippedSquareSpectrum completedSectors c.hbar).P (Iic (K*A^(17/12 : ℝ))) v = v := hv.2
    rw [hSquareProjection] at hSquare
    filter_upwards [hEnergy, hSquare] with k hEnergy hSquare hk
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hk
    have hOrd : (freeTotal c.hbar k).1 ≤ K*d := by
      by_contra h
      exact hσ ((hEnergy σ).trans (ite_eq_right h))
    have hClip : (clippedSquare c.hbar).value n k ≤ C*d^(17/20 : ℝ) := by
      rw [hExponent]
      have hClipK : (clippedSquare c.hbar).value n k ≤ K*A^(17/12 : ℝ) := by
        by_contra h
        exact hk (hSquare.trans (ite_eq_right h))
      exact hClipK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hA₀ _))
    have hBody : Body.energy c k ≤ C*d := by
      have h := hOrd
      rw [freeTotal_eq_mass_mul, mul_comm c.mass] at h
      calc
        _ ≤ (K*d)/c.mass := (le_div_iff₀ hMass).mpr h
        _ = (K/c.mass)*d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hd)
    constructor
    · exact hOrd.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (5/3 : ℝ) ≤ 46/15)) hK₀).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hA₀ _)))
    · exact (hMoment hd hPrice hBody hClip).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hA₀ _))
  constructor
  · apply energyProjection_of_shell (base c) measurableSet_Iic v
    intro n
    filter_upwards [hCaps n] with k hk σ hσ
    exact (hk (fun h => hσ (congrFun h σ))).1
  · apply completedSectors.ext
    intro n
    have hRead := responseMomentObservable.spectral_event completedSectors (Iic (D*A^(23/15 : ℝ)))
      measurableSet_Iic n v
    filter_upwards [hCaps n, hRead] with k hk hRead
    rw [show completedSectors.wave n ((clipSpectrum completedSectors).P (Iic (D*A^(23/15 : ℝ))) v) k =
      (if responseMomentObservable.value n k ≤ D*A^(23/15 : ℝ) then completedSectors.wave n v k else 0)
      from hRead]
    by_cases h : completedSectors.wave n v k = 0
    · simp only [h, ite_self]
    · rw [ite_eq_left (hk h).2]

end QG.Scalar.Dynamics.Radiation
