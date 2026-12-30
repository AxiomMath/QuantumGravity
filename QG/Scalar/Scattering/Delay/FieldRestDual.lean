import QG.Scalar.Scattering.Delay.FieldRestReturn
import QG.Scalar.Scattering.Delay.DelayStarColumnDual

/-! Fixed spin-column representatives of the oscillating Cartesian test dual. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private LowerClockCartesianL2 lowerClock_cartesianRow
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

variable {c : Constants}

/-- Read one screened rest-spin coordinate of a Fock vector. -/
def fieldRestCoord (x : Realized c) (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (j : Spins (2+m)) :
    x.H.E →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n) :=
  (ContinuousLinearMap.proj j).comp
    ((lowerClock_screenedColumns m n).subtypeL.comp (lowerClock_restInputCLM ϑ m n a))

private theorem fieldRestDual_trialPhase_symm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ ψ : X → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (h : ∀ z, -φ z = ψ z) (v : Lp ℂ 2 μ) :
    (trialPhaseIsometry μ hφ).symm v = trialPhaseIsometry μ hψ v := by
  have he : -φ = ψ := funext h
  subst ψ
  rfl

private theorem fieldRestDual_slot_symm (c : Constants) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (v : LowerClockCartesianL2 m n) :
    (fieldSlotPhase c π t).symm v = fieldSlotPhase c π (-t) v := by
  unfold fieldSlotPhase
  apply fieldRestDual_trialPhase_symm
  intro z
  simp [neg_div]

private theorem fieldRestDual_rest_symm (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (π : SignedPhasePartition (2+m+n)) (t : ℝ) (v : Lp ℂ 2 (spectatorRestVolume m n)) :
    (fieldRestPhase c ϑ π t).symm v = fieldRestPhase c ϑ π (-t) v := by
  unfold fieldRestPhase fieldPacketPhase
  apply fieldRestDual_trialPhase_symm
  intro z
  simp [neg_div]

/-- The Cartesian return adjoint on an oscillating test is a sum of rest-spin
adjoints acting on fixed coefficients with the corresponding rest phase. -/
theorem fieldRestDual (x : Realized c) (ϑ : Cutoff) {m n : ℕ}
    (a : Spins n) (i : Spins (2+m)) (π : SignedPhasePartition (2+m+n))
    (D : lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n)
    (T : Lp ℂ 2 (spectatorRestVolume m n) →L[ℂ] Lp ℂ 2 (spectatorRestVolume m n))
    (hD : ∀ v j, (D v).val j = T (v.val j)) (u : LowerClockCartesianL2 m n) :
    ∃ b : Spins (2+m) → Lp ℂ 2 (spectatorRestVolume m n), ∀ t,
      ((lowerClock_cartesianRow c ϑ m n i).comp
        (D.comp (lowerClock_restInputCLM (x := x) ϑ m n a))).adjoint (fieldSlotPhase c π t u) =
        ∑ j, (fieldRestCoord x ϑ m n a j).adjoint (T.adjoint (fieldRestPhase c ϑ π t (b j))) := by
  classical
  let E := Lp ℂ 2 (spectatorRestVolume m n)
  let R := lowerClock_cartesianRow c ϑ m n i
  let U := lowerClock_restInputCLM (x := x) ϑ m n a
  let F : StrongDual ℂ (lowerClock_screenedColumns m n) := (innerSL ℂ u).comp R
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (lowerClock_screenedColumns m n) F
  let g (j : Spins (2+m)) :=
    G.comp (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : Spins (2+m) => E) j)
  let b (j : Spins (2+m)) := (InnerProductSpace.toDual ℂ E).symm (g j)
  have hrep (v : lowerClock_screenedColumns m n) :
      ⟪u, R v⟫_ℂ = ∑ j, ⟪b j, v.val j⟫_ℂ := by
    change F v = _
    calc
      F v = G v.val := (hG v).symm
      _ = G (∑ j, Pi.single j (v.val j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ =>
          (InnerProductSpace.toDual_symm_apply (y := g j) (x := v.val j)).symm
  refine ⟨b, fun t => ext_inner_right ℂ fun w => ?_⟩
  let V := D (U w)
  rw [adjoint_inner_left, sum_inner]
  calc
    ⟪fieldSlotPhase c π t u, R V⟫_ℂ =
        ⟪u, R (fieldRestModulate c ϑ π (-t) V)⟫_ℂ := by
      rw [LinearIsometryEquiv.inner_map_eq_flip, fieldRestDual_slot_symm, fieldRestReturn]
    _ = ∑ j, ⟪b j, (fieldRestModulate c ϑ π (-t) V).val j⟫_ℂ := hrep _
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_inner_left, adjoint_inner_left]
      change ⟪b j, fieldRestPhase c ϑ π (-t) ((D (U w)).val j)⟫_ℂ =
        ⟪fieldRestPhase c ϑ π t (b j), T ((U w).val j)⟫_ℂ
      rw [hD, LinearIsometryEquiv.inner_map_eq_flip, fieldRestDual_rest_symm]

end QG.Scalar.Scattering
