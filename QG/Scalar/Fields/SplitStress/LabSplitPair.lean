import QG.Scalar.Fields.SplitStress.LabSplitOrdered
import QG.Scalar.Fields.SplitStress.LabSplitAxes
import QG.Scalar.Fields.SplitStress.LabSplitTensor

/-! Before averaging, symmetrize the two physical field products and
subtract the vacuum value of the same pair. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}
  (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
  {Y : fifth x → ℝ → Label → x.H.E}
  (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

/-- Symmetric vacuum subtraction on the entire fifth domain. -/
def labSplitPair (s : ℝ) (z w : Label) : fifth x →ₗ[ℂ] x.H.E :=
  (1/2 : ℝ) • (T s z w + T s w z) - (⟪V z,V w⟫_ℂ).re • (fifth x).subtype

include hPair in
theorem labSplitPair_symmetric (s : ℝ) (z w : Label) (v u : fifth x) :
    ⟪v.val, labSplitPair V T s z w u⟫_ℂ = ⟪labSplitPair V T s z w v, u.val⟫_ℂ := by
  have hSwap (a b : Label) : ⟪T s a b v, u.val⟫_ℂ = ⟪Y v s b, Y u s a⟫_ℂ := by
    rw [← inner_conj_symm, hPair, inner_conj_symm]
  simp only [labSplitPair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Submodule.subtype_apply, inner_sub_left, inner_sub_right, inner_smul_right_eq_smul,
    inner_smul_left_eq_smul, inner_add_right, inner_add_left, hPair, hSwap]
  rw [add_comm]

include hPair in
theorem labSplitPair_diagonal (s : ℝ) (z w : Label) (v : fifth x) :
    (⟪v.val, labSplitPair V T s z w v⟫_ℂ).re =
      (⟪Y v s z, Y v s w⟫_ℂ).re - ‖v.val‖^2 * (⟪V z,V w⟫_ℂ).re := by
  have hSwap : (⟪Y v s w, Y v s z⟫_ℂ).re = (⟪Y v s z, Y v s w⟫_ℂ).re := by
    rw [← inner_conj_symm (Y v s w), Complex.conj_re]
  simp only [labSplitPair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Submodule.subtype_apply, inner_sub_right, inner_smul_right_eq_smul, inner_add_right, hPair,
    Complex.sub_re, Complex.smul_re, Complex.add_re, smul_eq_mul, hSwap]
  rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  ring

/-- Joint continuity before substituting the physical frame probes. -/
theorem labSplitPair_continuous (hV : Continuous V)
    (hT : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v)) (v : fifth x) :
    Continuous (fun p : ℝ × Label × Label => labSplitPair V T p.1 p.2.1 p.2.2 v) := by
  have hSwap : Continuous (fun p : ℝ × Label × Label => T p.1 p.2.2 p.2.1 v) :=
    (hT v).comp (show Continuous (fun p : ℝ × Label × Label => (p.1, p.2.2, p.2.1)) by fun_prop)
  have hVac : Continuous (fun p : ℝ × Label × Label => (⟪V p.2.1,V p.2.2⟫_ℂ).re) :=
    Complex.continuous_re.comp ((hV.comp (continuous_fst.comp continuous_snd)).inner
      (hV.comp (continuous_snd.comp continuous_snd)))
  exact (((hT v).add hSwap).const_smul (1/2 : ℝ)).sub (hVac.smul continuous_const)

/-- The pointwise split product in frame coordinates, with the stage
and point of the prescribed translated bump shared by both probes. -/
def labSplitPoint (R : Smoothing) (n : ℕ) (i j : Index) (h : Mat3) (s : ℝ) (a : Space3) :
    fifth x →ₗ[ℂ] x.H.E :=
  let z := labSplitAxes c h (labSplitBump R n a)
  labSplitTensor (fun k l => labSplitPair V T s (z k) (z l)) i j

include hPair in
theorem labSplitPoint_symmetric (R : Smoothing) (n : ℕ) (i j : Index) (h : Mat3)
    (s : ℝ) (a : Space3) (v u : fifth x) :
    ⟪v.val, labSplitPoint V T R n i j h s a u⟫_ℂ =
      ⟪labSplitPoint V T R n i j h s a v, u.val⟫_ℂ := by
  let z := labSplitAxes c h (labSplitBump R n a)
  exact labSplitTensor_symmetric (fun k l => labSplitPair V T s (z k) (z l))
    (fun k l => labSplitPair_symmetric V T hPair s (z k) (z l)) i j v u

theorem labSplitPoint_continuousOn (hV : Continuous V)
    (hT : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (R : Smoothing) (n : ℕ) (i j : Index) (v : fifth x) :
    ContinuousOn (fun p : Mat3 × ℝ × Space3 => labSplitPoint V T R n i j p.1 p.2.1 p.2.2 v)
      {p | p.1.PosDef} := by
  let z (p : Mat3 × ℝ × Space3) := labSplitAxes c p.1 (labSplitBump R n p.2.2)
  let f (p : Mat3 × ℝ × Space3) := (p.1, p.2.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hz (k : Index) : ContinuousOn (fun p => z p k) {p | p.1.PosDef} := by
    change ContinuousOn ((fun q : Mat3 × Space3 => labSplitAxes c q.1 (labSplitBump R n q.2) k) ∘ f)
      {p | p.1.PosDef}
    exact (labSplitBumpAxes_continuousOn c R n k).comp
      (f := f) (s := {p | p.1.PosDef}) hf.continuousOn (fun _ hp => hp)
  let P (p : Mat3 × ℝ × Space3) (k l : Index) := labSplitPair V T p.2.1 (z p k) (z p l)
  have hP (k l : Index) (u : fifth x) :
      ContinuousOn (fun p => P p k l u) {p | p.1.PosDef} := by
    let g (p : Mat3 × ℝ × Space3) := (p.2.1, z p k, z p l)
    have hg : ContinuousOn g {p | p.1.PosDef} :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk ((hz k).prodMk (hz l))
    change ContinuousOn ((fun p : ℝ × Label × Label => labSplitPair V T p.1 p.2.1 p.2.2 u) ∘ g)
      {p | p.1.PosDef}
    exact (labSplitPair_continuous V T hV hT u).comp_continuousOn hg
  exact labSplitTensor_continuousOn P hP i j v

include hPair in
/-- Literal real diagonal in terms of the maximal graphs at the offset
input and at the assigned vacuum, prior to the ordinary rotation. -/
theorem labSplitPoint_diagonal
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (R : Smoothing) (n : ℕ) (i j : Index) (h : Mat3) (s : ℝ) (a : Space3) (v : fifth x) :
    let z := labSplitAxes c h (labSplitBump R n a)
    ∃ B D, bilinear x z (offset x s v.val) B ∧ bilinear x z x.o D ∧
      (⟪v.val, labSplitPoint V T R n i j h s a v⟫_ℂ).re = frameRow (B - (‖v.val‖^2) • D) i j := by
  intro z
  let B : Tensor := Matrix.of fun k l => (⟪Y v s (z k), Y v s (z l)⟫_ℂ).re
  let D : Tensor := Matrix.of fun k l => (⟪V (z k), V (z l)⟫_ℂ).re
  refine ⟨B, D, ⟨fun k => Y v s (z k), fun k => hY v s (z k), fun _ _ => rfl⟩,
    ⟨fun k => V (z k), fun k => hV (z k), fun _ _ => rfl⟩, ?_⟩
  exact labSplitTensor_diagonal (fun k l => labSplitPair V T s (z k) (z l)) v _
    (fun k l => labSplitPair_diagonal V T hPair s (z k) (z l) v) i j

end QG.Scalar.Fields
