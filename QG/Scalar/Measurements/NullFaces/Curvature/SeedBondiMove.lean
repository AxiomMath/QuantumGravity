import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCancellation
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove

/-! Bondi gauge for the complete signed Green pair on the original curved chart. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi tangentBlock tangentMix)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceLie_add flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem seedBondi_pair_add (M N : Tensor) (v w : Four) :
    metricPair (M + N) v w = metricPair M v w + metricPair N v w := by
  simp only [metricPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem seedBondi_pair_scale (M : Tensor) (v w : Four) (a s t : ℝ) :
    metricPair (a • M) (s • v) (t • w) = (a * s * t) * metricPair M v w :=
  flatFaceMetricPair_scale M v w a s t

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The same displacement imposes all Bondi rows at every positive point of
the unspecialized raw seed chart. The axis factor and correction remain
available separately as signed-chart suppliers for the vertex estimates. -/
theorem SeedDiamondRawInputs.signedGreen_bondiRows
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (X : Four → Four) (H : FlatFaceRayPoint → Tensor),
        (∀ m : ℕ, ContDiffOn ℝ m X (Prod.fst ⁻¹' D.slab)) ∧
        (∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S)) ∧
        (∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3,
          ((A-R).1 + lie D.g X) (radialMap P.q a n) = a.2^2 • H (a,n)) ∧
        let ξ := X + P.bondiCorrection H
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          ∀ m : ℕ, ContDiffAt ℝ m ξ (radialMap D.q a n)) ∧
        Bondi D (movePoints D.g D.field (A-R) ξ).1 := by
  intro D J R A hR hA
  obtain ⟨X,hX,H,hH,hAxis⟩ := P.signedGreen_axisFactor hχ hz hR hA
  let Y := P.bondiCorrection H
  let ξ := X + Y
  let h := (movePoints D.g D.field (A-R) ξ).1
  have hg (a : QuotientPoint) (ha : a ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1)
      (m : ℕ) : ContDiffAt ℝ m X (radialMap D.q a n) ∧
        ContDiffAt ℝ m Y (radialMap D.q a n) := by
    have hb : a ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
    have ha' : a ∈ P.U ×ˢ P.S := ⟨hb.1,hb.2.1⟩
    exact ⟨(hX m).contDiffAt ((D.regular.1.preimage continuous_fst).mem_nhds
        (P.date a ha')), P.bondiCorrection_smooth hH ha' hb.2.2 hn m⟩
  refine ⟨X,H,hX,hH,hAxis,fun a ha n hn m => (hg a ha n hn m).1.add (hg a ha n hn m).2,?_⟩
  change Bondi D h
  intro a ha n hn
  have hb : a ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
  have ha' : a ∈ P.U ×ˢ P.S := ⟨hb.1,hb.2.1⟩
  let p := radialMap P.q a n
  let L := polarFrame P.q a n (0,1) 0
  let S (i : Axis) := polarFrame P.q a n 0 (axis i)
  let M := lie D.g Y p
  let r := a.2
  let q : FlatFaceRayPoint := (a,n)
  have hMoved : h p = r^2 • H q + M := by
    change (A-R).1 p + lie D.g (X+Y) p = _
    rw [flatFaceLie_add (g := D.g) (p := p) ((hg a ha n hn 1).1.differentiableAt_one)
      ((hg a ha n hn 1).2.differentiableAt_one),← add_assoc]
    change ((A-R).1 + lie D.g X) p + M = _
    rw [hAxis a ha' n]
  obtain ⟨hRR,hRA,hTr⟩ := P.bondiCorrection_contractions hχ hz hH ha' hb.2.2 hn
  have hL : L = seedBondiRayTangent P.q (0,1) q := P.bondiRayTangent_eq a (0,1) n
  have hS (i : Axis) : S i = r • seedBondiScreen P.q (axis i) q :=
    P.bondiScreen_eq ha' n (axis i)
  have hRawRR : metricPair (r^2 • H q) L L = r^2 * seedBondiRawRR P.q H q := by
    simpa only [one_smul,mul_one,hL,seedBondiRawRR] using
      seedBondi_pair_scale (H q) L L (r^2) 1 1
  have hRawRA (i : Axis) : metricPair (r^2 • H q) L (S i) =
      r^3 * seedBondiRawRA P.q H q i := by
    rw [hS i,← one_smul ℝ L,seedBondi_pair_scale,hL,mul_one,← pow_succ]
    rfl
  have hRawTr : (∑ i, metricPair (r^2 • H q) (S i) (S i)) =
      r^4 * seedBondiRawTrace P.q H q := by
    change _ = r^4 * ∑ i : Axis, metricPair (H q)
      (seedBondiScreen P.q (axis i) q) (seedBondiScreen P.q (axis i) q)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hS i,seedBondi_pair_scale,← pow_succ,← pow_succ]
  change metricPair (h p) L L = 0 ∧ (∀ i, metricPair (h p) L (S i) = 0) ∧
    (tangentBlock D h a n).trace = 0
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [hMoved,seedBondi_pair_add,hRawRR]
    exact (congrArg (_ + ·) hRR).trans (add_neg_cancel _)
  · rw [hMoved,seedBondi_pair_add,hRawRA]
    exact (congrArg (_ + ·) (hRA i)).trans (add_neg_cancel _)
  · change (∑ i, metricPair (h p) (S i) (S i)) = 0
    simp only [hMoved,seedBondi_pair_add,Finset.sum_add_distrib,hRawTr]
    exact (congrArg (_ + ·) hTr).trans (add_neg_cancel _)

end QG.Scalar.Laboratory
