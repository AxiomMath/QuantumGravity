import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingReset
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingIdeal
import QG.Scalar.Laboratory.Communication.Offers.DatedPilotTarget

/-! The normalized working reset controls each outgoing ideal pilot branch. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step)
open private centreColumnError_comp_le centreColumnError_four_mul workingSpectator_phase_error
  workingSpectator_datedGate_apply from QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingReset
open private commute_unitary_symm_apply from QG.Scalar.Laboratory.Communication.Offers.DatedPilotTarget

set_option autoImplicit false

private theorem workingIdealRow_smul {H : Hilbert} {β : Type}
    (enabled : Bool) (write : Iso H H) (l : β) (f : Option β) (z : ℂ) (v : H.E) :
    z • idealPilotRow enabled write l v f = idealPilotRow enabled write l (z • v) f := by
  cases f with
  | none => cases enabled <;> simp [idealPilotRow, map_smul]
  | some k => by_cases hk : k = l <;> cases enabled <;> simp [idealPilotRow, hk]

private theorem workingIdealRow_norm_sub_le {H : Hilbert} {β : Type}
    (enabled : Bool) (write : Iso H H) (l : β) (f : Option β) (v w : H.E) :
    ‖idealPilotRow enabled write l v f - idealPilotRow enabled write l w f‖ ≤ ‖v - w‖ := by
  cases f with
  | none => cases enabled <;> simp [idealPilotRow, ← map_sub, write.norm_map]
  | some k => by_cases hk : k = l <;> cases enabled <;> simp [idealPilotRow, hk]

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)}
  {slots : List (ℝ × ℝ)}

/-- The outgoing centre list is compared with the corresponding ideal flag
of the same normalized reset, with the inverse gate taken at the offer date. -/
theorem workingBranch_centre_le
    (shear : Shear c) (K : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary K basis)
    (C : Circle D S ε y g slots) (R : Op D.rem) (hR : ‖R‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (Jg : Unitary x.H x.H) (hJg : QG.Scalar.Laboratory.LabWorkingGauge A Jg)
    (hUse : uses C (StageParity.drive D S)) (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ v, G (-1) v = v) (t a : ℝ)
    (enabled : Bool) (write : Iso x.H x.H) (p : (ι → ℕ) → ι → ℕ)
    (hWrite : ∀ d v, write (D.V d v) = D.V (p d) v) (l : β) (f : Option β)
    (τ σ : State x.H) (X raw : ℕ → x.H.E) {B : ℝ} (hB : 0 ≤ B)
    (hFirst : centreColumnError X (fun i => z • Jg (workingSpectator D.toColumns R (raw i))) ≤
      ENNReal.ofReal B)
    (hSecond : centreColumnError raw
      (fun i => x.F.D (datedPilotLabel A y (a / S))
        (G (a / S) ((G (t / S)).symm (idealPilotRow enabled write l (τ.vec i) f)))) ≤ ENNReal.ofReal B)
    (hClose : centreColumnError (fun i => z • workingSpectator D.toColumns R (τ.vec i)) σ.vec ≤
      ENNReal.ofReal (4 * B)) :
    centreColumnError X
      (fun i => Jg (x.F.D (datedPilotLabel A y (a / S))
        (G (a / S) ((G (t / S)).symm (idealPilotRow enabled write l (σ.vec i) f))))) ≤
          ENNReal.ofReal (16 * B) := by
  let W := workingSpectator D.toColumns R
  let V := x.F.D (datedPilotLabel A y (a / S))
  let T : Unitary x.H x.H := (((G (t / S)).symm.trans (G (a / S))).trans V).trans Jg
  let u (i : ℕ) := z • W (τ.vec i)
  let M (v : x.H.E) := T (idealPilotRow enabled write l v f)
  let target (i : ℕ) := V (G (a / S) ((G (t / S)).symm (idealPilotRow enabled write l (τ.vec i) f)))
  have hInverse (v : x.H.E) : W ((G (t / S)).symm v) = (G (t / S)).symm (W v) :=
    commute_unitary_symm_apply W (G (t / S))
      (workingSpectator_commute_gateDerivative C R hUse hSep hG hInit (t / S)) v
  have hIdeal (v : x.H.E) : W (idealPilotRow enabled write l v f) =
      idealPilotRow enabled write l (W v) f :=
    workingSpectator_idealPilotRow D R enabled write p hWrite l f v
  have hFactor (i : ℕ) : z • Jg (W (target i)) = M (u i) := by
    dsimp only [target]
    rw [workingSpectator_datedGate_apply shear K basis hx C R Jg hJg hUse hSep hG hInit a
      ((G (t / S)).symm (idealPilotRow enabled write l (τ.vec i) f)), hInverse, hIdeal]
    simp only [M, T, u, V, ← workingIdealRow_smul, LinearIsometryEquiv.trans_apply, map_smul]
  have hApprox : centreColumnError X (M ∘ u) ≤ ENNReal.ofReal (4 * B) := by
    have h := workingSpectator_phase_error D R hR z hz Jg X raw target hB hFirst hSecond
    have hImage : (M ∘ u) = (fun i => z • Jg (W (target i))) := (funext hFactor).symm
    rw [hImage]
    exact h
  have hM (v w : x.H.E) : ‖M v - M w‖ ≤ ‖v - w‖ := by
    simp only [M, ← map_sub, T.norm_map]
    exact workingIdealRow_norm_sub_le enabled write l f v w
  have hTransport : centreColumnError (M ∘ u) (M ∘ σ.vec) ≤ ENNReal.ofReal (4 * B) :=
    (centreColumnError_comp_le M hM u σ.vec).trans hClose
  have h := centreColumnError_four_mul X (M ∘ u) (M ∘ σ.vec) (by positivity) hApprox hTransport
  have hBudget : 4 * (4 * B) = 16 * B := by ring
  rw [hBudget] at h
  exact h

end QG.Scalar.Measurements.Laboratory
