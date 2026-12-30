import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterUniformJets

/-! Bounds for the high polar coefficients in the physical conformal chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def stationPolarRho (Q : QuotientPoint → QuotientPoint) (p : QuotientPoint) : ℝ :=
  -(fderiv ℝ Q p (1,1)).1/2

def stationPolarKappa (Q : QuotientPoint → QuotientPoint) (p : QuotientPoint) : ℝ :=
  -(fderiv ℝ Q p (1,-1)).2

/-- The high polar connection and the regular part of its potential are uniformly bounded. -/
theorem StationProbeChart.polarBounds {P : SeedDiamondRawInputs e z τ b}
    (hχ : Completion χ) (hz : Seed c χ θ z) {d t : ℝ}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) :
    ∃ C ≥ (1:ℝ), ∀ a ≥ (6:ℝ), ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
      let r := stationPolarRho Q p
      let k := stationPolarKappa Q p
      ‖r • seedMasterPolarConnection P a (Q p)‖ ≤ C/a ∧
      ‖(-(r*k)) • seedMasterPolarPotential P a (Q p) -
        (a*(1+p.2^2*u p)/p.2^2) • (1 : Block2)‖ ≤ C := by
  let K : Set QuotientPoint := {p | t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2}
  have hK : IsCompact K := by
    have hClosed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
    refine (isCompact_Icc (a := t) (b := d) |>.prod
      (isCompact_Icc (a := 0) (b := d-t))).of_isClosed_subset hClosed ?_
    intro p hp
    obtain ⟨ht, hd, hr⟩ : t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2 := hp
    exact ⟨⟨ht, by linarith⟩, ⟨hr, by linarith⟩⟩
  have hChart (p : QuotientPoint) (hp : p ∈ K) :
      ContDiffAt ℝ 1 Q p ∧ Q p ∈ P.U ×ˢ (P.S ∩ Ici 0) := by
    obtain ⟨ht, hd, hr⟩ : t ≤ p.1 ∧ p.1+p.2 ≤ d ∧ 0 ≤ p.2 := hp
    by_cases hZero : p.2 = 0
    · have hp₀ : p = (p.1,0) := Prod.ext rfl hZero
      have hs : p.1 ∈ Icc t d := ⟨ht, by linarith⟩
      rw [hp₀]
      obtain ⟨hQ, hU, hRadial⟩ := h.axis p.1 hs
      refine ⟨hQ, hU, ?_⟩
      rw [hRadial]
      exact ⟨P.arc ⟨le_rfl, P.rim_pos.le⟩, mem_Ici.mpr le_rfl⟩
    · obtain ⟨hQ, hMem, hPos, _⟩ := h.interior p ht hd (lt_of_le_of_ne hr (Ne.symm hZero))
      exact ⟨hQ.of_le (by norm_num), hMem.1, hMem.2, hPos.le⟩
  have hQ : ContinuousOn Q K := fun p hp => (hChart p hp).1.continuousAt.continuousWithinAt
  have hImage : Q '' K ⊆ P.U ×ˢ (P.S ∩ Ici 0) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hChart p hp).2
  obtain ⟨J, _, hJ⟩ := P.seedMaster_uniformJets hχ hz (hK.image_of_continuousOn hQ) hImage 0
  let rates (p : QuotientPoint) := (stationPolarRho Q p, -(stationPolarRho Q p * stationPolarKappa Q p))
  have hRates : ContinuousOn rates K := by
    intro p hp
    have hF := (hChart p hp).1.continuousAt_fderiv one_ne_zero
    have hR : ContinuousAt (stationPolarRho Q) p :=
      ((hF.clm_apply (continuousAt_const (y := ((1,1) : QuotientPoint)))).fst.neg).div_const 2
    have hκ : ContinuousAt (stationPolarKappa Q) p :=
      (hF.clm_apply (continuousAt_const (y := ((1,-1) : QuotientPoint)))).snd.neg
    exact (hR.prodMk (hR.mul hκ).neg).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hRates
  let C := max 1 (M * J)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro a ha p ht hd hr r k
  have hp : p ∈ K := ⟨ht, hd, hr.le⟩
  obtain ⟨_, _, hPos, ρ, κ, _, _, hOut, hIn, hAngular, _⟩ := h.interior p ht hd hr
  have hR : r = ρ p := by
    change -(fderiv ℝ Q p (1,1)).1 / 2 = ρ p
    have hOutEq : (fun q => fderiv ℝ Q q (1,1)) =ᶠ[𝓝 p]
        fun q => (-2*ρ q, ρ q * (P.fields.V (Q q)/(Q q).2)) := hOut
    rw [hOutEq.eq_of_nhds]
    ring
  have hκ : k = κ := by
    change -(fderiv ℝ Q p (1,-1)).2 = κ
    rw [hIn]
    simp
  have hRate₁ : ‖r‖ ≤ M := (norm_fst_le (rates p)).trans (hM p hp)
  have hRate₂ : ‖-(r*k)‖ ≤ M := (norm_snd_le (rates p)).trans (hM p hp)
  have hM₀ : 0 ≤ M := (norm_nonneg r).trans hRate₁
  have hJet := hJ a ha (Q p) (mem_image_of_mem Q hp) hPos
  simp only [norm_iteratedFDeriv_zero] at hJet
  constructor
  · calc
      ‖r • seedMasterPolarConnection P a (Q p)‖ =
          ‖r‖ * ‖seedMasterPolarConnection P a (Q p)‖ := norm_smul _ _
      _ ≤ M * (J/a) := mul_le_mul hRate₁ hJet.1 (norm_nonneg _) hM₀
      _ = (M * J)/a := (mul_div_assoc _ _ _).symm
      _ ≤ C/a := div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hCancel : a*(1+p.2^2*u p)/p.2^2 = r*k*(a*P.fields.k (Q p)/(Q p).2^2) := by
      rw [mul_div_assoc, hAngular, hR, hκ]
      ring
    have hRegular :
        (-(r*k)) • (seedMasterPolarPotential P a (Q p) +
          (a*P.fields.k (Q p)/(Q p).2^2) • (1 : Block2)) =
        (-(r*k)) • seedMasterPolarPotential P a (Q p) -
          (a*(1+p.2^2*u p)/p.2^2) • (1 : Block2) := by
      simp only [smul_add, smul_smul, neg_mul, hCancel, sub_eq_add_neg, neg_smul]
    rw [← hRegular, norm_smul]
    exact (mul_le_mul hRate₂ hJet.2 (norm_nonneg _) hM₀).trans (le_max_right _ _)

end QG.Scalar.Measurements.Stations
