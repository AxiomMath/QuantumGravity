import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangentDensity
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent

/-! Passage from the weighted inverse estimates to a fitted tangent. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- An eventually symplectic family with Weyl covariance and vanishing
weighted inverse displacement gives the fitted tangent with identity limit. -/
theorem broad_tangent_exit {H : Hilbert} (S : Sectors H) {V : ℕ → Unitary H H}
    {T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (∀ u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im) ∧
      (∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        T n (amplitudePoint hf) = amplitudePoint hg →
        ∀ v, S.displacement g (V n v) = V n (S.displacement f v)) ∧
      ‖(T n).symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ x : ValidAmp, Amplitude (weightAmp (labelWeight 2) x.1) →
        ‖(T n).symm (amplitudePoint x.2) - amplitudePoint x.2‖ ≤
          ε * (normAmp x.1 + normAmp (weightAmp (labelWeight 2) x.1))) :
    FittedTangentAt S V atTop := by
  classical
  let symplectic (n : ℕ) : Prop := ∀ u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im
  let T' (n : ℕ) := if symplectic n then T n else ContinuousLinearEquiv.refl ℝ amplitudeSpace
  have hGood := h 1 zero_lt_one
  have hEq : ∀ᶠ n in atTop, T' n = T n :=
    hGood.mono fun n hn => ite_eq_left (show symplectic n from hn.1)
  have hSymplectic (n : ℕ) (u v : amplitudeSpace) :
      (⟪T' n u, T' n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im := by
    by_cases hs : symplectic n
    · have he : T' n = T n := ite_eq_left hs
      simpa only [he] using hs u v
    · have he : T' n = ContinuousLinearEquiv.refl ℝ amplitudeSpace := ite_eq_right hs
      rw [he]
      rfl
  have hBound : ∀ᶠ n in atTop, ‖(T' n).symm.toContinuousLinearMap‖ ≤ 2 := by
    filter_upwards [hEq, hGood] with n he hn
    simpa only [he] using hn.2.2.1
  refine ⟨T', LinearIsometryEquiv.refl ℂ amplitudeSpace, 2, hSymplectic, ?_, hBound, ?_⟩
  · intro u
    change Tendsto (fun n => (T' n).symm u) atTop (𝓝 u)
    apply broad_tangent_limit hBound _ u
    intro f hf hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    let W := normAmp f + normAmp (weightAmp (labelWeight 2) f)
    have hW : 0 ≤ W := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    let δ := ε / (W + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hEq, h δ hδ] with n he hn
    rw [dist_eq_norm, he]
    refine (hn.2.2.2 ⟨f, hf⟩ (hw 2)).trans_lt ?_
    change δ * W < ε
    calc
      _ < δ * (W + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · filter_upwards [hEq, hGood] with n he hn
    intro f g hf hg hPoint v
    exact hn.2.1 hf hg (by simpa only [he] using hPoint) v

end QG.Scalar.Dynamics.Radiation
