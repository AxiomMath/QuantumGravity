import QG.Scalar.Fields.Returns.Closing.RareReturnOuterWindowSupport
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! Physical spectral projection onto the visible energy entering the
common part of the two outer slab generators. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The original visible-energy test, with all other momenta left as
spectators, defines a permutation-invariant shell observable. -/
def rareReturn_outerVisibleObservable (c : Constants) (cut : ℝ) : ShellObservable ℝ where
  value _ k := rareReturn_outerVisibleEnergy c cut k
  measurable n := by
    unfold rareReturn_outerVisibleEnergy
    refine Finset.measurable_sum _ fun j _ => ?_
    have hj : Measurable (fun k : Shell n => frequency c (k j)) :=
      measurable_const.mul (measurable_pi_apply j).norm
    exact hj.ite (measurableSet_le measurable_const hj) measurable_const
  perm _ σ k := Equiv.sum_comp σ fun j => if cut ≤ frequency c (k j) then frequency c (k j) else 0

/-- The lower visible-energy event kills a vector in the fixed
laboratory energy window, including on arbitrarily large occupations. -/
theorem rareReturn_outer_visible_event_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {cut d h : ℝ} (hh : h < c.mass*d) {v : x.H.E} (hv : boundedEnergy x h v) :
    ((rareReturn_outerVisibleObservable c cut).spectral S).P (Ici d) v = 0 := by
  let B := rareReturn_outerVisibleObservable c cut
  let E := B.spectral S
  let P := E.P (Ici d)
  have hP : Body.project P := ⟨E.symm _ measurableSet_Ici, by
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Ici measurableSet_Ici, inter_self]⟩
  refine rareReturn_outer_visible_projection_zero hP (cut := cut) hh hv ?_
  intro u n
  rw [hF]
  filter_upwards [B.spectral_event S (Ici d) measurableSet_Ici n u] with k hk σ hσ
  by_contra hn
  have hWave : S.wave n (P u) k = 0 := hk.trans (ite_eq_right hn)
  exact hσ (congrFun hWave σ)

/-- One common subtraction term vanishes on the low input even with the
further chosen-window, count and square-energy screens retained in its
carrier projection. The right support condition follows from the visible
gate on that same carrier. -/
theorem rareReturn_outer_common_term_kernel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {cut d h : ℝ} (hh : h < c.mass*d) {D : Op x.H}
    (hSupport : D.comp (((rareReturn_outerVisibleObservable c cut).spectral S).P (Ici d)) = D)
    (K : Op x.H) {v : x.H.E} (hv : boundedEnergy x h v) : D (K (D v)) = 0 := by
  have hD : D v = 0 := by
    rw [← DFunLike.congr_fun hSupport v, ContinuousLinearMap.comp_apply,
      rareReturn_outer_visible_event_zero S hF hh hv, map_zero]
  rw [hD, map_zero, map_zero]

end QG.Scalar.Fields
