import QG.Scalar.Scattering.Products.MarkLine
import QG.Scalar.Scattering.Products.MarkSingle
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedVertex

/-! The cut vacuum derivative in terms of the ordered creation vertex. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {x : Realized c} (p : Packets x)
  {S : Sectors x.H} {A : Shear c} {T : Op x.H}

/-- The free single is fixed by the exact one-particle projection. -/
theorem orderedCount_one_single (hF : x.F = S.fock c.hbar) {g : Amp} (hg : Amplitude g) :
    orderedCount S 1 (p.single g) = p.single g := by
  have hCount := (single_range p (p.single g)).mpr ⟨g, hg, rfl⟩
  rw [hF] at hCount
  simpa only [orderedCount, Nat.cast_one, Sectors.fock] using hCount

set_option maxHeartbeats 600000 in
private theorem cutLine_ordered (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {g : Amp} (hg : Amplitude g) :
    cutLine A S B g = p.single g + Complex.I • orderedCount S 2 (T (orderedShift S g)) := by
  apply eqByTotal (config_total S)
  intro u
  have hSingle : ⟪S.expVec (configuration u), p.single g⟫_ℂ = pairAmp (configuration u) g := calc
    _ = ⟪S.expVec (configuration u), orderedCount S 1 (p.single g)⟫_ℂ := by
      rw [orderedCount_one_single p hF hg]
    _ = ⟪orderedPower S 1 u, p.single g⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint, orderedPower]
    _ = _ := orderedPower_single_pair p S hF u hg
  have hPair : ⟪S.expVec (configuration u), orderedCount S 2 (T (orderedShift S g))⟫_ℂ =
      3 / (c.hbar : ℂ) * A.A (shift g) u u := by
    rw [← ContinuousLinearMap.adjoint_inner_left, orderedCount_adjoint]
    exact hT.diagonal (shift g) u
  rw [(cutLine_spec A S B hg).2 u, inner_add_right, inner_smul_right, hSingle, hPair, mul_assoc]

/-- The marked cut consists of the input single and the count-two
projection of the ordered vertex on the marked shift. -/
theorem cutMark_ordered (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    cutMark A S B j g = p.single g +
      Complex.I • orderedCount S 2 (T (markComplex j (orderedShift S) g)) := by
  let L : Op x.H := (Complex.I • orderedCount S 2).comp T
  have hMark :
      markComplex j (cutLine A S B) g =
        markComplex j (fun f => p.single f + L (orderedShift S f)) g := by
    have hLine (f : Amp) (hf : Amplitude f) :
        (ContinuousLinearMap.id ℂ x.H.E) (cutLine A S B f) =
          p.single f + L (orderedShift S f) := cutLine_ordered p hT B hF hf
    simpa only [ContinuousLinearMap.id_apply] using
      (markComplex_map (ContinuousLinearMap.id ℂ x.H.E) (cutLine A S B)
        (fun f => p.single f + L (orderedShift S f)) hLine j hg)
  have hAdd :
      markComplex j (fun f => p.single f + L (orderedShift S f)) g =
        markComplex j p.single g + markComplex j (fun f => L (orderedShift S f)) g := by
    cases j <;> simp only [markComplex, markComponent, smul_add] <;> abel
  have hMap := markComplex_map L (orderedShift S) (fun f => L (orderedShift S f))
    (fun _ _ => rfl) j hg
  change markComplex j (cutLine A S B) g = p.single g + L (markComplex j (orderedShift S) g)
  rw [hMark, hAdd, markComplex_single p j hg, ← hMap]

include p in
theorem cutMark_count_zero (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    orderedCount S 0 (cutMark A S B j g) = 0 := by
  have hSingle : orderedCount S 0 (p.single g) = 0 := by
    rw [← orderedCount_one_single p hF hg, orderedCount_count, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
  rw [cutMark_ordered p hT B hF j hg, map_add, map_smul, hSingle, orderedCount_count,
    ite_eq_right (by decide : (0 : ℕ) ≠ 2), smul_zero, add_zero]

theorem cutMark_count_one (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    orderedCount S 1 (cutMark A S B j g) = p.single g := by
  rw [cutMark_ordered p hT B hF j hg, map_add, map_smul, orderedCount_one_single p hF hg,
    orderedCount_count, ite_eq_right (by decide : (1 : ℕ) ≠ 2), smul_zero, add_zero]

end QG.Scalar.Scattering
