import QG.Scalar.Geometry.Dirichlet.CandidateRay
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Fields.Peierls.WaitEulerParameterJets

/-! The canonical affine ray inputs to the compact ADM differentiation. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- One radius gives smoothness, ADM regularity, and finiteness on a neighborhood
of zero for any fixed smooth full-chart direction. -/
theorem compactChartRay_eventually_regular_finite (c : Constants) :
    ∃ r > 0, ∀ {y v : Amp} {a w : Auxiliary 2},
      SmoothEnergy y → SmoothEnergy v →
      (∀ f ∈ auxFields (realizeAux a), ContDiff ℝ ∞ f) →
      (∀ f ∈ auxFields (realizeAux w), ContDiff ℝ ∞ f) →
      xNorm 2 y + ‖a‖ < r →
      ∀ᶠ s : ℝ in 𝓝 0,
        SmoothEnergy (y + s • v) ∧
        Energy.RegularPoint c (y + s • v) (realizeAux (a + s • w)) ∧
        (∀ f ∈ auxFields (realizeAux (a + s • w)), ∀ n : ℕ, ContDiff ℝ n f) ∧
        Energy.finite c (y + s • v) 0 (realizeAux (a + s • w)) := by
  obtain ⟨r,hr,hReg⟩ := realizeAux_regularPoint c
  obtain ⟨δ,hδ,hFin⟩ := realizeAux_finite c
  refine ⟨min r δ,lt_min hr hδ,fun {y v a w} hy hv ha hw hsmall => ?_⟩
  filter_upwards [candidateRay_eventually_small (b := w) (hy 2) (hv 2) hsmall] with s hs
  have hY : SmoothEnergy (y + s • v) := fun n => x_add (hy n) (x_smul s (hv n))
  have hA : ∀ f ∈ auxFields (realizeAux (a + s • w)), ∀ n : ℕ, ContDiff ℝ n f := by
    intro f hf
    obtain ⟨i,rfl⟩ := mem_auxFields_iff.mp hf
    have he : auxiliarySlot (realizeAux (a + s • w)) i =
        auxiliarySlot (realizeAux a) i + s • auxiliarySlot (realizeAux w) i := by
      rw [realizeAux_affine]
      rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
    rw [he]
    exact contDiff_infty.mp ((ha _ (auxiliarySlot_mem _ i)).add
      ((hw _ (auxiliarySlot_mem _ i)).const_smul s))
  exact ⟨hY,hReg _ _ hY (hs.trans_le (min_le_left ..)) hA,hA,hFin _ _ hY
    (hs.trans_le (min_le_right ..))⟩

/-- A jointly smooth geometric slot has the same first parameter jet as
the affine family formed from its values and derivatives at zero. -/
theorem SameParameterTangent.affine_of_hasDerivAt {O : Set (ℝ × ScalarModel.Four)}
    {f : ℝ × ScalarModel.Four → ℝ} {f₀ f₁ : ScalarModel.Four → ℝ}
    (hf : ContDiffOn ℝ ∞ f O)
    (h₀ : ContDiffOn ℝ ∞ (fun z : ℝ × ScalarModel.Four => f₀ z.2) O)
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × ScalarModel.Four => f₁ z.2) O)
    (hb : ∀ x, (0,x) ∈ O → f (0,x) = f₀ x)
    (hd : ∀ x, (0,x) ∈ O → HasDerivAt (fun s => f (s,x)) (f₁ x) 0) :
    SameParameterTangent O (fun z => f₀ z.2 + z.1 * f₁ z.2) f := by
  refine ⟨h₀.add (contDiffOn_fst.mul h₁),hf,fun x hx => ?_,fun x hx => ?_⟩
  · simp [hb x hx]
  · exact ⟨f₁ x, by simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (f₁ x)).const_add (f₀ x)), hd x hx⟩

end QG.Scalar.Fields
