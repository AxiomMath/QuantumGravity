import QG.Scalar.Scattering.DatedPackets.DatedFlightAdjoint

/-! Both daughter momenta of an opened low-energy leg lie in the larger low ball. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right comp_apply)
open private datedFlight_oneSector_zero from QG.Scalar.Scattering.DatedPackets.DatedFlightAdjoint
open private opening_adjoint_project from QG.Scalar.Scattering.Products.FieldOpeningNorm
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

set_option maxHeartbeats 850000 in
/-- On a low-energy input, the ordered opening is fixed by clipping each
daughter separately to the larger energy ball. -/
theorem datedFlight_daughters_local {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u : x.H.E, x.F.energy.P (Set.Iic (c.hbar * (1 / L))) u = u →
      let P := x.F.energy.P (Set.Iic (c.hbar * L ^ (-1 + ε)))
      orderedTensorMap P P (orderedOpening S T u) = orderedOpening S T u := by
  filter_upwards [datedFlight_shear_local A hε] with L hlocal
  let R := L ^ (-1 + ε)
  let P := x.F.energy.P (Set.Iic (c.hbar * (1 / L)))
  let Q := x.F.energy.P (Set.Iic (c.hbar * R))
  let D := orderedTensorMap Q Q
  let Λ := orderedOpening S T
  let C := orderedCount S 1
  have hQ : Q.adjoint = Q := x.F.energy.symm _ measurableSet_Iic
  have hComm (B : ℝ) (v : x.H.E) :
      C (x.F.energy.P (Set.Iic B) v) = x.F.energy.P (Set.Iic B) (C v) := by
    have hC : C = x.F.number.P {(1 : ℝ)} := by
      rw [hF]
      simp only [C, orderedCount, Sectors.fock, Nat.cast_one]
    rw [hC]
    exact DFunLike.congr_fun
      (energy_number_commute x measurableSet_Iic (measurableSet_singleton (1 : ℝ))).symm.eq v
  have hCC (v : x.H.E) : C (C v) = C v := by
    change orderedCount S 1 (orderedCount S 1 v) = orderedCount S 1 v
    rw [orderedCount_count, ite_eq_left rfl]
  have hRead (v : x.H.E) : Λ (C v) = Λ v := by
    simp only [Λ, C, orderedOpening, comp_apply, hT.input]
  have hD (a b : x.H.E) : D.adjoint (orderedPure a b) = orderedPure (Q a) (Q b) := by
    apply orderedPure_ext
    intro i j
    simp only [adjoint_inner_right, D, orderedTensorMap_pure, orderedPure_inner,
      ← Q.adjoint_inner_right, hQ]
  intro u hu
  let y := Λ u
  let z := D y - y
  change D y = y
  apply sub_eq_zero.mp
  change z = 0
  have hCountPair (a b : x.H.E) :
      ⟪orderedPure a b, z⟫_ℂ = ⟪orderedPure (C a) (C b), z⟫_ℂ := by
    have hBase : Λ.adjoint (orderedPure a b) = Λ.adjoint (orderedPure (C a) (C b)) :=
      opening_adjoint_project S T (hCC a).symm (hCC b).symm
    have hMask :
        Λ.adjoint (orderedPure (Q a) (Q b)) = Λ.adjoint (orderedPure (Q (C a)) (Q (C b))) := by
      apply opening_adjoint_project S T
      · exact (hComm _ a).trans (by rw [show C (Q (C a)) = Q (C (C a)) from hComm _ _, hCC])
      · exact (hComm _ b).trans (by rw [show C (Q (C b)) = Q (C (C b)) from hComm _ _, hCC])
    simp only [z, y, inner_sub_right, ← adjoint_inner_left, hD, hBase, hMask]
  have hReal (a b : realFrameSpace) :
      ⟪orderedPure (orderedPower S 1 a) (orderedPower S 1 b), z⟫_ℂ = 0 := by
    obtain ⟨a₀, ha₀, haQ⟩ := datedFlight_power_mask p S hF R a
    obtain ⟨b₀, hb₀, hbQ⟩ := datedFlight_power_mask p S hF R b
    have ha : ∀ᵐ k : Space3 ∂volume, ‖k‖ ≤ R → frameRep (a - a₀ : realFrameSpace) k = 0 :=
      (datedFlight_frame_compl R a a₀ ha₀).mono fun k hk h => hk.trans (ite_eq_left h)
    have hb : ∀ᵐ k : Space3 ∂volume, ‖k‖ ≤ R → frameRep (b - b₀ : realFrameSpace) k = 0 :=
      (datedFlight_frame_compl R b b₀ hb₀).mono fun k hk h => hk.trans (ite_eq_left h)
    let W := orderedPure (orderedPower S 1 a) (orderedPower S 1 b)
    let W₀ := orderedPure (orderedPower S 1 a₀) (orderedPower S 1 b₀)
    have hW : D.adjoint W = W₀ := by
      rw [show W = orderedPure (orderedPower S 1 a) (orderedPower S 1 b) from rfl, hD]
      exact congrArg₂ orderedPure haQ hbQ
    let F := (innerSL ℂ (W₀ - W)) ∘L Λ ∘L P
    have hTest (r : realFrameSpace) : F (orderedPower S 1 r) = 0 := by
      obtain ⟨r₀, hr₀, hrP⟩ := datedFlight_power_mask p S hF (1 / L) r
      have hlow : ∀ᵐ k : Space3 ∂volume, 1 / L < ‖k‖ → frameRep r₀ k = 0 :=
        hr₀.mono fun k hk h => hk.trans (ite_eq_right (not_le.mpr h))
      have h₁ := hlocal r₀ (a - a₀) b hlow ha
      have h₂ := hlocal r₀ (b - b₀) a₀ hlow hb
      simp only [map_sub, sub_apply] at h₁ h₂
      have hA : A.A r₀ a₀ b₀ = A.A r₀ a b := by
        rw [A.swap₂ r₀ a₀ b₀, ← sub_eq_zero.mp h₂, A.swap₂ r₀ b a₀, ← sub_eq_zero.mp h₁]
      simp only [F, comp_apply, innerSL_apply_apply, show P (orderedPower S 1 r) =
        orderedPower S 1 r₀ from hrP, inner_sub_left, W, W₀, Λ, hT.opening, hA, sub_self]
    have hFu : F (C u) = 0 := datedFlight_oneSector_zero S F hTest u
    change ⟪W₀ - W, Λ (P (C u))⟫_ℂ = 0 at hFu
    rw [← show C (P u) = P (C u) from hComm _ _, hRead, show P u = u from hu] at hFu
    change ⟪W, D y - y⟫_ℂ = 0
    rwa [inner_sub_right, ← adjoint_inner_left, hW, ← inner_sub_left]
  apply orderedPure_ext
  intro a b
  rw [inner_zero_right, hCountPair]
  have hFirst (s : realFrameSpace) : ⟪z, orderedPure (C a) (orderedPower S 1 s)⟫_ℂ = 0 := by
    let F := (innerSL ℂ z) ∘L orderedSwap ∘L orderedInsert (orderedPower S 1 s)
    have hF' (r : realFrameSpace) : F (orderedPower S 1 r) = 0 := by
      simpa only [F, comp_apply, orderedInsert_apply, orderedSwap_pure, innerSL_apply_apply] using
        inner_eq_zero_symm.mp (hReal r s)
    simpa only [F, comp_apply, orderedInsert_apply, orderedSwap_pure, innerSL_apply_apply] using
      datedFlight_oneSector_zero S F hF' a
  let F := (innerSL ℂ z) ∘L orderedInsert (C a)
  exact inner_eq_zero_symm.mp (datedFlight_oneSector_zero S F hFirst b)

end QG.Scalar.Scattering
