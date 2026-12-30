import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupReturn
import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedFree
import QG.Scalar.Dynamics.Einstein.MarkedWords.SeriesMixed
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperInverse

/-! The weight on the retained part of a spectral input is taken
before the signed date. There is only one inverse in the estimate. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Canonical QG.Scalar.Scattering
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {f : Factors x}
    {p : Packets x} {collision : CollisionData}

/-- Support of a retained group, including the TT and hard-patch tests. -/
def ResponseRetainedInput (S : Sectors x.H) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (j : ℕ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
    ∃ i l, responseRetainedTest c C R₀ patch (i,j,l) k σ

/-- A norm estimate on the inverse on each group, independent of the
date. The original price is retained even when a group has many dyads. -/
def ResponseRaisedInverse (x : Realized c) (S : Sectors x.H) (C R₀ : ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) : Prop :=
  ∃ F ≥ (1 : ℝ), ∀ a ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
    ∀ (j : ℕ) (v : x.H.E), ResponseRetainedInput S C R₀ patch j v →
    ∃ z : x.H.E, ‖z‖ ≤ ‖v‖ ∧
      (∀ n, ∀ᵐ k ∂volume, S.wave n z k ≠ 0 → ResponsePropagationShell c F (r j) k) ∧
      ‖(x.J.trans x.energyMap).symm v - z‖ ≤ B * r j ^ (-a-2) * ‖v‖

/-- The returned series at every signed date from a single inverse
comparison and the incident square estimate, with no ordinary-energy
graph hypothesis on the full input. -/
theorem response_return_of_groups (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    {C R₀ : ℝ} (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀)
    {patch : SpinShellObservable (ResponseRetainedRow → Prop)}
    (hInv : ResponseRaisedInverse x S C R₀ patch) :
    ∃ M ≥ (1 : ℝ), ∀ (A : ℝ) (order : ResponseRetainedRow ≃ ℕ) (v : x.H.E)
      {P : ℝ}, 0 ≤ P →
      (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) *
        ‖responseRetainedGroup S C R₀ patch A order v j‖)^2 ≤ P^2) →
      ∀ t : ℝ,
      let W := (x.J.trans x.energyMap).symm.trans (response_wait_without_lower R t)
      ResponseReturnSeries x S (∑' i, W (responseRetainedVector S C R₀ patch A order v i))
        (M * P) := by
  obtain ⟨q,K,hq,hK,hPower⟩ := h.2.2.2.2 2 (by norm_num)
  obtain ⟨D,hD,free⟩ := response_retained_group_free S hF hC
  obtain ⟨F,hF',inverse⟩ := hInv
  obtain ⟨a,ha,returns⟩ := response_group_return S hF hD hF' hq hK.le
  obtain ⟨B,hB,hRows⟩ := inverse a ha
  obtain ⟨J,hJ,ret⟩ := returns B hB
  obtain ⟨L,hL,transfer⟩ := response_upper_transfer S hF h R hEnd
  refine ⟨2*L*J,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hJ,?_⟩
  intro A order v P hP hBudget t W
  let g := responseRetainedGroup S C R₀ patch A order v
  let U := (x.J.trans x.energyMap).symm
  let u := ∑' i, W (responseRetainedVector S C R₀ patch A order v i)
  have hSum : HasSum g (W.symm u) := by
    have hSumW : HasSum (fun j => W (g j)) u :=
      (response_retained_group S C R₀ patch A order hF v W).1
    exact (hSumW.map W.symm W.symm.continuous).congr_fun fun j => (W.symm_apply_apply (g j)).symm
  have hFlight := (hSum.mapL (x.F.free t)).map U U.continuous
  have hMixed : ResponseCutMixedBound x S (x.J (U (x.F.free t (W.symm u)))) (J * P) := by
    apply ret U (fun _ _ hy => closing_apply_graphControl hPower hy)
      (v := fun j => x.F.free t (g j)) hP hFlight
    · simpa only [free_norm (x := x),g] using hBudget
    · exact fun j => (free hR₀ patch A order v t j).1
    · exact fun j => hRows j _ (free hR₀ patch A order v t j).2
  have hWait : ResponseCutMixedBound x S (x.J (W (W.symm u))) (L * (J * P)) :=
    transfer t (W.symm u) hMixed
  rw [W.apply_symm_apply] at hWait
  rw [mul_assoc, mul_assoc]
  exact response_series_of_mixed hWait

end QG.Scalar.Fields
