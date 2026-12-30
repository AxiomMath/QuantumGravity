import QG.Scalar.Scattering.DatedPackets.DatedFlightLocality
import QG.Scalar.Scattering.DatedPackets.DatedFlightMask
import QG.Scalar.Scattering.Products.FieldOpeningNorm
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! Low-energy support of the adjoint opening on arbitrary incident factors. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right comp_apply)
open private opening_adjoint_project from QG.Scalar.Scattering.Products.FieldOpeningNorm
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

private theorem datedFlight_oneSector_zero {H : Hilbert} (S : Sectors H)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : H.E →L[ℂ] E) (hF : ∀ a : realFrameSpace, F (orderedPower S 1 a) = 0)
    (z : H.E) : F (orderedCount S 1 z) = 0 := by
  have hspan : Submodule.span ℂ (Set.range (orderedPower S 1)) ≤ F.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hF a)
  exact closure_minimal hspan F.isClosed_ker (orderedPower_span S 1 z)

/-- A low first incident factor confines the adjoint opening to the larger
low-energy ball. The second factor is arbitrary. -/
theorem datedFlight_adjoint_local {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : x.H.E,
      x.F.energy.P (Set.Iic (c.hbar * (1 / L))) u = u →
      x.F.energy.P (Set.Iic (c.hbar * L ^ (-1 + ε)))
        ((orderedOpening S T).adjoint (orderedPure u v)) =
          (orderedOpening S T).adjoint (orderedPure u v) := by
  filter_upwards [datedFlight_shear_local A hε] with L hlocal
  let R := L ^ (-1 + ε)
  let P := x.F.energy.P (Set.Iic (c.hbar * (1 / L)))
  let Q := x.F.energy.P (Set.Iic (c.hbar * R))
  let M := (orderedOpening S T).adjoint
  let E := Q ∘L M - M
  have hQ : Q.adjoint = Q := x.F.energy.symm _ measurableSet_Iic
  have hP (z : x.H.E) : orderedCount S 1 (P z) = P (orderedCount S 1 z) := by
    have hC : orderedCount S 1 = x.F.number.P {(1 : ℝ)} := by
      rw [hF]
      simp only [orderedCount, Sectors.fock, Nat.cast_one]
    rw [hC]
    exact DFunLike.congr_fun
      (energy_number_commute x measurableSet_Iic (measurableSet_singleton (1 : ℝ))).symm.eq z
  have hReal (a b : realFrameSpace) :
      E (orderedPure (P (orderedPower S 1 a)) (orderedPower S 1 b)) = 0 := by
    obtain ⟨low, hlow, hPa⟩ := datedFlight_power_mask p S hF (1 / L) a
    have hlow' : ∀ᵐ k : Space3 ∂volume, 1 / L < ‖k‖ → frameRep low k = 0 :=
      hlow.mono fun k hk h => hk.trans (ite_eq_right (not_le.mpr h))
    rw [show P (orderedPower S 1 a) = orderedPower S 1 low from hPa]
    let Y := orderedPure (orderedPower S 1 low) (orderedPower S 1 b)
    let y := M Y
    let z := Q y - y
    change z = 0
    have hy : y = orderedPower S 1 (orderedLeg A low b) := hT.crossed low b
    obtain ⟨d, _, hd⟩ := datedFlight_power_mask p S hF R (orderedLeg A low b)
    have hz : orderedCount S 1 z = z := by
      change orderedCount S 1 (Q y - y) = Q y - y
      rw [hy, show Q (orderedPower S 1 (orderedLeg A low b)) = orderedPower S 1 d from hd]
      simp only [map_sub, orderedCount_power]
    have hPair (r : realFrameSpace) : ⟪orderedPower S 1 r, z⟫_ℂ = 0 := by
      obtain ⟨s, hs, hQs⟩ := datedFlight_power_mask p S hF R r
      have hhigh : ∀ᵐ k : Space3 ∂volume, ‖k‖ ≤ R → frameRep (r - s : realFrameSpace) k = 0 :=
        (datedFlight_frame_compl R r s hs).mono fun k hk h => hk.trans (ite_eq_left h)
      have hsub : orderedPower S 1 (r - s) = orderedPower S 1 r - orderedPower S 1 s := by
        apply eq_sub_of_add_eq
        rw [← orderedPower_add, sub_add_cancel]
      change ⟪orderedPower S 1 r, Q y - y⟫_ℂ = 0
      rw [inner_sub_right, ← adjoint_inner_left, hQ,
        show Q (orderedPower S 1 r) = orderedPower S 1 s from hQs, ← inner_sub_left]
      rw [← neg_sub (orderedPower S 1 r) (orderedPower S 1 s), inner_neg_left,
        neg_eq_zero, ← hsub]
      change ⟪orderedPower S 1 (r - s), (orderedOpening S T).adjoint Y⟫_ℂ = 0
      rw [adjoint_inner_right, ← inner_conj_symm, hT.opening,
        A.swap₁ (r - s) low b, hlocal low (r - s) b hlow' hhigh]
      simp only [Complex.ofReal_zero, mul_zero, map_zero]
    have hSelf := datedFlight_oneSector_zero S (innerSL ℂ z)
      (fun r => inner_eq_zero_symm.mp (hPair r)) z
    change ⟪z, orderedCount S 1 z⟫_ℂ = 0 at hSelf
    rw [hz] at hSelf
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp hSelf
  have hFirst (b : realFrameSpace) (u : x.H.E) :
      E (orderedPure (P (orderedCount S 1 u)) (orderedPower S 1 b)) = 0 := by
    let F := E ∘L orderedSwap ∘L orderedInsert (orderedPower S 1 b) ∘L P
    have hF' (a : realFrameSpace) : F (orderedPower S 1 a) = 0 := by
      simpa only [F, comp_apply, orderedInsert_apply, orderedSwap_pure] using hReal a b
    simpa only [F, comp_apply, orderedInsert_apply, orderedSwap_pure] using
      datedFlight_oneSector_zero S F hF' u
  intro u v hu
  change Q (M (orderedPure u v)) = M (orderedPure u v)
  apply sub_eq_zero.mp
  change E (orderedPure u v) = 0
  have hReduce : M (orderedPure u v) =
      M (orderedPure (P (orderedCount S 1 u)) (orderedCount S 1 v)) := by
    apply opening_adjoint_project S T
    · rw [hP, orderedCount_count, ite_eq_left rfl, ← hP, show P u = u from hu]
    · rw [orderedCount_count, ite_eq_left rfl]
  rw [show E (orderedPure u v) =
      E (orderedPure (P (orderedCount S 1 u)) (orderedCount S 1 v)) from
    by simp only [E, comp_apply, sub_apply, hReduce]]
  let F := E ∘L orderedInsert (P (orderedCount S 1 u))
  exact datedFlight_oneSector_zero S F (fun b => hFirst b u) v

end QG.Scalar.Scattering
