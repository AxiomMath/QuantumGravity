import QG.Scalar.Laboratory.Communication.Controllers.SingleLadder
import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison

/-! The one-plane vacuum and its level changes act on a specified axis
of the installed occupation columns. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Approximation Oscillator Recognition Fields Canonical.InstalledSupply
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection vacuumProjection_eq)

variable {c : Constants} {x : Realized c} {K : Hilbert} {ι : Type}
  (A : PlaneAction x.H (1+0)) (B : Resolution 1 0) (U : K.E ≃ₗᵢ[ℂ] Osc (1+0))
  (ht : Total (ket one_pos B U))

/-- The zero column of the plane is the inclusion of its ground space. -/
theorem singlePlane_vacuumColumn (u : A.spectator.E) :
    (A.columns B U ht).V 0 u = A.includeGround u := by
  have hk : ket one_pos B U 0 = occupationBasis one_pos U 0 := by
    rw [Approximation.ket, disp_zero]
  have hp : PlaneAction.point B 0 = 0 := by
    simp [PlaneAction.point, project_zero]
  rw [A.column_apply B U ht, ← hk, A.copy_ket B U ht, PlaneAction.orbit, hp, A.zero]

variable (D : Columns x.H (ι → ℕ)) {i : ι} {Q P : Spectrum x.H}
  (hD : ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) Q P i)
  (hQ : Stone Q fun t => A.W (PlaneAction.point B (t • axisKick B 0)))
  (hP : Stone P fun t => A.W (PlaneAction.point B (t • phaseTurn (axisKick B 0))))

include B U ht hD hQ hP

/-- The plane vacuum projection tests just the occupation of its own axis. -/
theorem singlePlane_vacuumProjection (b : ι → ℕ) (v : D.rem.E) :
    vacuumProjection A (D.V b v) = if b i = 0 then D.V b v else 0 := by
  let T := A.columns B U ht
  have hT : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) Q P 0 :=
    A.ladder B U 0 hQ hP
  obtain ⟨u, hu⟩ := singleLadder_intertwine D T hD hT b v
  change A.spectator.E at u
  have hb : D.V b v = T.V (fun _ => b i) u := by
    simpa only [changeNumber, Function.update_eq_self] using hu (b i)
  let : CompleteSpace A.ground := A.ground_closed.completeSpace_coe
  rw [vacuumProjection_eq]
  by_cases hi : b i = 0
  · rw [ite_eq_left hi, hb, hi]
    have hGround : T.V (fun _ => 0) u = A.includeGround u := singlePlane_vacuumColumn A B U ht u
    rw [hGround]
    exact Submodule.starProjection_eq_self_iff.mpr u.property
  · rw [ite_eq_right hi, hb]
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    intro z hz
    let w : A.spectator.E := ⟨z, hz⟩
    have hGround : T.V 0 w = z := singlePlane_vacuumColumn A B U ht w
    rw [← hGround]
    exact T.orthogonal 0 (fun _ => b i) (fun h => hi (congrFun h 0).symm) w u

/-- A level operator with the specified action on the plane ground
changes that axis of every vacant original column. -/
theorem singlePlane_change (n : ℕ) (R : Op x.H)
    (hR : ∀ u : A.spectator.E, R (A.includeGround u) = (A.columns B U ht).V (fun _ => n) u)
    (b : ι → ℕ) (v : D.rem.E) (hb : b i = 0) :
    R (D.V b v) = D.V (changeNumber b i n) v := by
  let T := A.columns B U ht
  have hT : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) Q P 0 :=
    A.ladder B U 0 hQ hP
  obtain ⟨u, hu⟩ := singleLadder_intertwine D T hD hT b v
  change A.spectator.E at u
  have hVac : changeNumber b i 0 = b := by
    rw [← hb, changeNumber, Function.update_eq_self]
  have hGround : T.V (fun _ => 0) u = A.includeGround u := singlePlane_vacuumColumn A B U ht u
  have hZero : D.V b v = A.includeGround u := by
    simpa only [hVac, hGround] using hu 0
  exact (congrArg R hZero).trans ((hR u).trans (hu n).symm)

end QG.Scalar.Measurements.Laboratory
