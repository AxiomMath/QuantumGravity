import QG.Scalar.Fields.Returns.Gap.RareReturnGapColumn
import QG.Scalar.Fields.Occupation.FockBlocks
import QG.Canonical.FactorBounds

/-! The ordered assigned identification on the incoming rare-return columns. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- In the energy coordinates the particle factor cancels its assigned
inverse. All remaining factors keep their given order. -/
theorem rareReturn_assigned_energy_order (h : Assigned x f) (v : x.H.E) :
    x.energyMap (x.J v) = f.radial (f.regular (f.placement
      (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))))) := by
  rw [h.1, h.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

private theorem rareReturn_low_number (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {v : x.H.E} (h : ∀ n, 2 < n → S.wave n v =ᵐ[volume] 0) :
    x.F.number.P (Set.Iic 2) v = v := by
  rw [hF]
  change particleCut S 2 v = v
  apply S.ext
  intro n
  by_cases hn : n ≤ 2
  · simpa only [ite_eq_left hn] using particleCut_wave S 2 n v
  · exact ((particleCut_wave S 2 n v).trans
      (EventuallyEq.of_eq (ite_eq_right hn))).trans (h n (lt_of_not_ge hn)).symm

/-- On a graph column supported in occupations at most two the registered
late factors fix the input under the low-sector support hypothesis. The
three remaining factors act on the unaltered input in their actual order. -/
theorem rareReturn_assigned_low_column (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hLow : Canonical.NewSupports f) {v : x.H.E}
    (hv : ∀ n, 2 < n → S.wave n v =ᵐ[volume] 0) :
    x.energyMap (x.J v) = f.radial (f.regular (f.placement v)) := by
  have hP := rareReturn_low_number S hF hv
  have he := hLow f.emission (by simp) v
  have ho := hLow f.occupied (by simp) v
  have hc := hLow f.clockRotation (by simp) v
  have hb := hLow f.binding (by simp) v
  rw [hP] at he ho hc hb
  rw [rareReturn_assigned_energy_order h, he, ho, f.clockRotation.symm_apply_eq.mpr hc.symm, hb]

/-- The low occupation map defect uses the resulting three-factor product
before the exact ordinary comoving dilation. -/
theorem rareReturn_low_map_defect (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hLow : Canonical.NewSupports f) (L : ℝ) {v : x.H.E}
    (hv : ∀ n, 2 < n → S.wave n v =ᵐ[volume] 0) :
    rareReturn_mapDefect x L v = (x.F.scaling L).symm
      (f.radial (f.regular (f.placement v)) - v) := by
  rw [rareReturn_mapDefect, rareReturn_assigned_low_column S hF h hLow hv]

end QG.Scalar.Fields
