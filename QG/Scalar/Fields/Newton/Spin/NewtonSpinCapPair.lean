import QG.Scalar.Fields.Newton.Spin.NewtonSpinCap
import QG.Scalar.Fields.Newton.Spin.NewtonSpinFibre

/-! A fibrewise spin operator preserves the spectator part of a joint cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering FittedCartesianSymmetry

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
/-- A pairing with a capped input reads only the output allowed by the
same spectator energy plus the cost of the output legs. -/
theorem newton_spin_cap_pair {H : Hilbert} (S : Sectors H) (h : ℝ) {V : Set Space3}
    (hV : MeasurableSet V) {t R : ℝ} (ht : 0 < t) (hR : ∀ x ∈ V, ‖x‖ ≤ R)
    (s d l k : ℕ) (b : ℝ) (B : NewtonSpin k →L[ℂ] NewtonSpin l) (v w : H.E) :
    let τ := spectatorMeasure V s d
    let I := fun n => (newtonSpinFibre τ n).toContinuousLinearMap.comp
      (trialAnnularFockChangedLegInput (S.fock h) hV s d n)
    let P := fun c => (S.jointEnergy t 1).P (Set.Iic c)
    ⟪I l (P (b+l*(1+t*R)) v), B.compLpL 2 τ (I k (P b w))⟫_ℂ =
      ⟪I l v, B.compLpL 2 τ (I k (P b w))⟫_ℂ := by
  intro τ I P
  let b' := b + (l:ℝ)*(1+t*R)
  have hFibre (n : ℕ) (u : H.E) :
      ∀ᵐ x ∂τ, ∀ᵐ p : Shell n ∂volume,
        (I n u x) p = trialAnnularFockChangedLegInput (S.fock h) hV s d n u (x,p) :=
    newtonSpinFibre_ae τ n _
  have hInput : ∀ᵐ x ∂τ, b < newtonSpinSpectatorEnergy t x → I k (P b w) x = 0 := by
    filter_upwards [hFibre k (P b w), Measure.ae_ae_of_ae_prod
      (newton_spin_cap S h hV ht hR s d k b w)] with x hF hCap
    intro hx
    apply Lp.ext
    filter_upwards [hF, hCap, Lp.coeFn_zero (EuclideanSpace ℂ (Spins k)) 2
      (volume : Measure (Shell k))] with p hp hRow hZero
    exact hp.trans ((hRow.1 hx).trans hZero.symm)
  have hOutput : ∀ᵐ x ∂τ,
      newtonSpinSpectatorEnergy t x + (l:ℝ)*(1+t*R) ≤ b' → I l (P b' v) x = I l v x := by
    filter_upwards [hFibre l (P b' v), hFibre l v, Measure.ae_ae_of_ae_prod
      (newton_spin_cap S h hV ht hR s d l b' v)] with x hF hV' hCap
    intro hx
    apply Lp.ext
    filter_upwards [hF, hV', hCap] with p hp hp' hRow
    exact hp.trans ((hRow.2 hx).trans hp'.symm)
  change ⟪I l (P b' v), B.compLpL 2 τ (I k (P b w))⟫_ℂ =
    ⟪I l v, B.compLpL 2 τ (I k (P b w))⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hInput, hOutput, B.coeFn_compLpL (I k (P b w))] with x hIn hOut hB
  by_cases hx : b < newtonSpinSpectatorEnergy t x
  · change (B.compLpL 2 τ (I k (P b w))) x = B (I k (P b w) x) at hB
    rw [hB, hIn hx, map_zero, inner_zero_right, inner_zero_right]
  · exact congrArg (fun a => ⟪a, (B.compLpL 2 τ (I k (P b w))) x⟫_ℂ)
      (hOut (add_le_add (le_of_not_gt hx) le_rfl))

end QG.Scalar.Fields
