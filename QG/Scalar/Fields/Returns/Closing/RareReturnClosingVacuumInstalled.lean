import QG.Scalar.Fields.Returns.Closing.RareReturnClosingVacuumTaylor
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonDriftBound

/-! Read the quadratic vacuum displacement through the registered map. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_nonlinear_lab_inputs from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The actual restored displacement on the vacuum has a uniform
half-order remainder of order `s²` after carrying its exact single.
The comoving label has bounded support above and a uniform norm
independently of the dilation. -/
theorem rareReturn_closing_vacuum_price_of_scaled_carry (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ)
    (hCarry : ∃ p C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      let D := (x.F.scaling L).symm
      Graph (x.F.energy.power p) (D u) y →
        x.F.energy.graphBound (1/2) (D (x.energyMap (x.J u))) (C*‖y‖)) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {b : ℝ}, L*b^2 ≤ 1 →
      let t := L*T
      let g := L • dilate L (amplitude c.hbar z)
      let q := freeFlight t g
      let τ := -1 / c.hbar
      let X := configuration ((A.form (shift q)).drift (-τ)) +
        freeFlight t (configuration ((A.form (shift g)).drift τ))
      let F := L⁻¹ • dilate L⁻¹ X
      let P := S.displacement (((b^2 : ℝ) : ℂ) • X)
      let D := (x.F.scaling L).symm
      let V := (x.J.trans x.energyMap).trans D
      let s := L*b^2
      ∃ v, S.wave 1 v =ᵐ[volume] rareSingleSector F ∧
        (∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0) ∧
        x.F.energy.graphBound (1/2)
          (V (P S.vac) - x.F.o - (s : ℂ) • V (D.symm v)) (K*s^2) := by
  obtain ⟨p, C, hC, hCarry⟩ := hCarry
  obtain ⟨m, hm⟩ := exists_nat_ge p
  obtain ⟨δ, R, hδ, hδR, hSupp⟩ := hz.2.2
  have hR := (hδ.trans hδR).le
  obtain ⟨M, hM, hDrift⟩ := rareReturn_closing_normalized_drift_uniform A hδ hR
  let N₀ := 2*normAmp (amplitude c.hbar z)
  let τ := -1 / c.hbar
  let N := M * |τ| * (N₀^2 + N₀^2)
  obtain ⟨K, hK, hTaylor⟩ := rareReturn_closing_coherent_vacuum_taylor (N := N) S c m
    (show 0 ≤ 2*R by positivity)
  refine ⟨C*K, mul_nonneg hC hK, ?_⟩
  intro L hL b hs t g q τ' X F P D V s
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hg, hq, hgs, hqs, hNg, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hSupp T hL₀
  obtain ⟨hBound, hBand⟩ := hDrift hL₀ g q t τ
    (shift_support hg hgs) (shift_support hq hqs)
  have hX : Amplitude X := amplitude_add (config_valid _)
    (freeFlight_valid _ (config_valid _))
  have hF₀ : Amplitude F := line_valid (dilate_valid (inv_pos.mpr hL₀) hX) _
  have hN₀ : 0 ≤ N₀ := by dsimp only [N₀, normAmp]; positivity
  have hFg : normAmp F ≤ N := hBound.trans (mul_le_mul_of_nonneg_left
    (add_le_add
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hL₀.le) ((div_le_iff₀ hL₀).mpr
        (by simpa only [N₀, mul_comm N₀ L] using hNq)) 2)
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hL₀.le) ((div_le_iff₀ hL₀).mpr
        (by simpa only [N₀, mul_comm N₀ L] using hNg)) 2))
    (mul_nonneg hM.le (abs_nonneg _)))
  obtain ⟨v, hv, hv₀⟩ := exists_rareSingleVector S hF₀
  obtain ⟨y, hy, hyN⟩ := hTaylor hF₀ hFg hBand hv hv₀
    ⟨mul_nonneg hL₀.le (sq_nonneg _), hs⟩
  have hVac : D S.vac = S.vac := by
    dsimp only [D]
    rw [hF]
    exact (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL₀).symm
  have hMove : D (P S.vac) = S.displacement (s • F) S.vac := by
    have h := rareReturn_closing_displacement_scale S hL₀ b hX S.vac
    have hD : D = (S.scaling L).symm := by dsimp only [D]; rw [hF]; rfl
    rw [← hD, hVac] at h
    exact h
  let u := P S.vac - (S.vac + (s : ℂ) • D.symm v)
  have hu : Graph (x.F.energy.power m) (D u) y := by
    have he : D u = S.displacement (s • F) S.vac - (S.vac + (s : ℂ) • v) := by
      simp only [u, map_sub, map_add, map_smul, hMove, hVac, D.apply_symm_apply]
    rw [he, hF]
    exact hy
  obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive hm hu
  obtain ⟨a, ha, haN⟩ := hCarry hL hw
  have hVacId : x.o = x.F.o := x.Q.vacuum
  have ho : x.o = S.vac := by rw [hVacId, hF]; rfl
  have hDo : D x.F.o = x.F.o := by rw [← hVacId, ho, hVac]
  have hV : V S.vac = x.F.o := by
    have hP := (f.symmetries f.particle (by simp)).1
    have hR := (f.symmetries f.radial (by simp)).1
    change D (x.energyMap (x.J S.vac)) = x.F.o
    rw [← ho, fieldMap_preserves_vacuum hAssigned, hAssigned.1, hVacId,
      LinearIsometryEquiv.trans_apply, f.particle.symm_apply_eq.mpr hP.symm, hR, hDo]
  change Graph (x.F.energy.power (1/2)) (V u) a at ha
  have hRead : V u = V (P S.vac) - x.F.o - (s : ℂ) • V (D.symm v) := by
    simp only [u, map_sub, map_smul, hV, sub_add_eq_sub_sub]
  rw [hRead] at ha
  exact ⟨v, hv, hv₀, a, ha, (haN.trans (mul_le_mul_of_nonneg_left (hwN.trans hyN) hC)).trans_eq
    (mul_assoc _ _ _).symm⟩

end QG.Scalar.Fields
