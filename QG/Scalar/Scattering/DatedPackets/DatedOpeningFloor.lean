import QG.Scalar.Scattering.DatedPackets.DatedLegFloor
import QG.Scalar.Scattering.DatedPackets.DatedFlightInvariant

/-! The opening and the join of a hard marked slot miss a smaller
momentum ball. This follows by duality from the two low-leg estimates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right)
open private config_total from QG.Boson.Removal.Extension
open private opening_adjoint_project from QG.Scalar.Scattering.Products.FieldOpeningNorm

private theorem floor_open_swap {H : Hilbert} (S : Sectors H) (B : Op H) (a b v : H.E) :
    ⟪orderedPure a b, orderedOpening S B v⟫_ℂ =
      ⟪orderedPure b a, orderedOpening S B v⟫_ℂ := by
  have he : innerSL ℂ (orderedPure a b) ∘L orderedSplit S 1 1 =
      innerSL ℂ (orderedPure b a) ∘L orderedSplit S 1 1 := by
    apply onTotal (config_total S)
    intro r
    simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,orderedSplit_exp,
      orderedPure_inner,mul_comm]
  exact DFunLike.congr_fun he (B v)

theorem datedOpening_floor (p : Packets x) (hT : OrderedVertex S A T)
    (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u : x.H.E, x.F.energy.P (Iic (c.hbar * L ^ (-1+ε))) u = 0 →
      let P := datedLegFloor S (1/L)
      let F := orderedOpening S T
      orderedTensorMap P P (F u) = F u ∧
        ∀ y, P (F.adjoint (orderedPure u y)) = F.adjoint (orderedPure u y) := by
  filter_upwards [datedFlight_adjoint_local p hT hF hε,
    datedFlight_daughters_local p hT hF hε] with L ha hd u hu P F
  let C := orderedCount S 1
  let Q := x.F.energy.P (Iic (c.hbar * (1/L)))
  let M := x.F.energy.P (Iic (c.hbar * L ^ (-1+ε)))
  have hQ : Q.adjoint = Q := x.F.energy.symm _ measurableSet_Iic
  have hM : M.adjoint = M := x.F.energy.symm _ measurableSet_Iic
  have hid (v : x.H.E) : Q (Q v) = Q v := by
    rw [← mul_apply_eq_comp]
    unfold Q
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨hp,_,_,_,hpc⟩ := datedLegFloor_projection p S hF (1/L)
  have hp' : P.adjoint = P := hp
  constructor
  · have hleft (a b : x.H.E) :
        ⟪orderedPure (P a) b,F u⟫_ℂ = ⟪orderedPure a b,F u⟫_ℂ := by
      have hproject (v : x.H.E) :
          ⟪orderedPure v b,F u⟫_ℂ = ⟪orderedPure (C v) b,F u⟫_ℂ := by
        rw [← adjoint_inner_left, ← adjoint_inner_left F]
        have hC : C v = C (C v) := by
          rw [show C = orderedCount S 1 from rfl,orderedCount_count,ite_eq_left rfl]
        rw [show F = orderedOpening S T from rfl, opening_adjoint_project S T hC rfl]
      have hz : ⟪orderedPure (Q (C a)) b,F u⟫_ℂ = 0 := by
        have hf : M (F.adjoint (orderedPure (Q (C a)) b)) = F.adjoint (orderedPure (Q (C a)) b) :=
          ha _ _ (hid _)
        rw [← adjoint_inner_left, ← hf, ← adjoint_inner_right, hM,
          show M u = 0 from hu, inner_zero_right]
      have hc : C (P a) = C a - Q (C a) :=
        (datedLegFloor_count S (1/L) 1 a).symm.trans (hpc a)
      rw [hproject (P a), hproject a, hc, ← orderedSwap_pure b, ← orderedInsert_apply,
        map_sub, map_sub, orderedInsert_apply, orderedInsert_apply, orderedSwap_pure,
        orderedSwap_pure, inner_sub_left, hz, sub_zero]
    apply orderedPure_ext
    intro a b
    rw [← adjoint_inner_left, orderedTensorMap_adjoint, hp', orderedTensorMap_pure, hleft]
    change ⟪orderedPure a (P b),orderedOpening S T u⟫_ℂ = ⟪orderedPure a b,orderedOpening S T u⟫_ℂ
    rw [floor_open_swap, floor_open_swap S T a b]
    exact hleft _ _
  · intro y
    let v := F.adjoint (orderedPure u y)
    have hc : C v = v := by
      apply ext_inner_left ℂ
      intro a
      rw [← adjoint_inner_left, show C.adjoint = C from orderedCount_adjoint S 1]
      simp only [v,F,adjoint_inner_right,orderedOpening,ContinuousLinearMap.comp_apply,C,hT.input]
    have hz : Q v = 0 := by
      apply ext_inner_left ℂ
      intro a
      have h : orderedTensorMap M M (F (Q a)) = F (Q a) := hd _ (hid _)
      rw [inner_zero_right, ← adjoint_inner_left,hQ,show v = F.adjoint (orderedPure u y) from rfl,
        adjoint_inner_right, ← h, ← adjoint_inner_right, orderedTensorMap_adjoint, hM,
        orderedTensorMap_pure, show M u = 0 from hu]
      simp only [orderedPure,TensorProduct.zero_tmul,UniformSpace.Completion.coe_zero,
        inner_zero_right]
    have he : P (C v) = C v - Q (C v) := hpc v
    rw [hc,hz,sub_zero] at he
    exact he

end QG.Scalar.Scattering
