import QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisODE
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads

/-! Hessian coefficients that cancel the first metric derivative on the axis. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev SeedAxisCoordinate := Option (Sum Index (Index × Index))
private abbrev SeedAxisJet := SeedAxisCoordinate → ℝ

private def seedAxis_base (t : ℝ) : Four := (t,0)

private def seedAxis_value (a : Index) : SeedAxisCoordinate := some (.inl a)
private def seedAxis_first (i a : Index) : SeedAxisCoordinate := some (.inr (i,a))

private def seedAxis_loweredHessian {T : Type*} [AddCommGroup T] [Module ℝ T]
    (R : Index → Index → Index → T) (k i j : Index) : T :=
  (-(1 : ℝ)/2) • (R k i j + R i k j - R j k i)

private def seedAxis_raiseHessian {T : Type*} [AddCommGroup T] [Module ℝ T]
    (G : Tensor) (R : Index → Index → Index → T) (k i a : Index) : T :=
  ∑ b : Index, G⁻¹ a b • seedAxis_loweredHessian R k i b

private theorem seedAxis_hessian_symm (G : Tensor) (R : Index → Index → Index → ℝ)
    (hR : ∀ k i j, R k i j = R k j i) (k i a : Index) :
    seedAxis_raiseHessian G R k i a = seedAxis_raiseHessian G R i k a := by
  unfold seedAxis_raiseHessian
  exact Finset.sum_congr rfl fun b _ => by
    simp only [seedAxis_loweredHessian, hR b i k, add_comm (R i k b) (R k i b)]

private theorem seedAxis_hessian_cancels (G : Tensor) (R : Index → Index → Index → ℝ)
    (hG : G.IsSymm) (hd : IsUnit G.det) (hR : ∀ k i j, R k i j = R k j i) (k i j : Index) :
    R k i j + (∑ a : Index, G a j * seedAxis_raiseHessian G R k i a) +
      (∑ a : Index, G i a * seedAxis_raiseHessian G R k j a) = 0 := by
  have hLower (a b j : Index) :
      (∑ k : Index, G j k * seedAxis_raiseHessian G R a b k) = seedAxis_loweredHessian R a b j := by
    change (G *ᵥ (G⁻¹ *ᵥ seedAxis_loweredHessian R a b)) j = _
    rw [mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  have hSym : (∑ a : Index, G a j * seedAxis_raiseHessian G R k i a) =
      (∑ a : Index, G j a * seedAxis_raiseHessian G R k i a) :=
    Finset.sum_congr rfl fun a _ => by rw [hG.apply j a]
  rw [hSym,hLower,hLower]
  simp only [seedAxis_loweredHessian,smul_eq_mul,hR k j i]
  ring

private def seedAxis_linearResidual (g h : Metric4) (t : ℝ)
    (k i j : Index) : SeedAxisJet →L[ℝ] ℝ :=
  let p := seedAxis_base t
  d4 (fun z => h z i j) k p • ContinuousLinearMap.proj none +
    (∑ a : Index, (
      d4 (fun z => g z i j) a p • ContinuousLinearMap.proj (seedAxis_first k a) +
      d4 (d4 (fun z => g z i j) a) k p • ContinuousLinearMap.proj (seedAxis_value a) +
      d4 (fun z => g z a j) k p • ContinuousLinearMap.proj (seedAxis_first i a) +
      d4 (fun z => g z i a) k p • ContinuousLinearMap.proj (seedAxis_first j a)))

private def seedAxis_residual (g h : Metric4) (t : ℝ) (v : SeedAxisJet) (k i j : Index) : ℝ :=
  seedAxis_linearResidual g h t k i j v

private theorem seedAxis_residual_apply (g h : Metric4) (t : ℝ) (v : SeedAxisJet) (k i j : Index) :
    seedAxis_residual g h t v k i j =
      d4 (fun z => h z i j) k (seedAxis_base t) * v none +
        (∑ a : Index, (d4 (fun z => g z i j) a (seedAxis_base t) * v (seedAxis_first k a) +
          d4 (d4 (fun z => g z i j) a) k (seedAxis_base t) * v (seedAxis_value a) +
          d4 (fun z => g z a j) k (seedAxis_base t) * v (seedAxis_first i a) +
          d4 (fun z => g z i a) k (seedAxis_base t) * v (seedAxis_first j a))) := by
  simp only [seedAxis_residual,seedAxis_linearResidual,_root_.add_apply,
    _root_.smul_apply,_root_.sum_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

private def seedAxis_hessian (g h : Metric4) (t : ℝ) (v : SeedAxisJet) (k i a : Index) : ℝ :=
  seedAxis_raiseHessian (g (seedAxis_base t)) (seedAxis_residual g h t v) k i a

private def seedAxis_linearRhs (g h : Metric4) (t : ℝ) : SeedAxisCoordinate → SeedAxisJet →L[ℝ] ℝ
  | none => 0
  | some (.inl a) => ContinuousLinearMap.proj (seedAxis_first 0 a)
  | some (.inr (i,a)) =>
    seedAxis_raiseHessian (g (seedAxis_base t)) (seedAxis_linearResidual g h t) 0 i a

private def seedAxis_operator (g h : Metric4) (t : ℝ) : SeedAxisJet →L[ℝ] SeedAxisJet :=
  ∑ i : SeedAxisCoordinate, (seedAxis_linearRhs g h t i).smulRight (Pi.single i 1)

private theorem seedAxis_operator_apply (g h : Metric4) (t : ℝ) (v : SeedAxisJet)
    (i : SeedAxisCoordinate) :
    seedAxis_operator g h t v i = seedAxis_linearRhs g h t i v := by
  classical
  simp only [seedAxis_operator, _root_.sum_apply, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,Pi.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem seedAxis_linearRhs_first (g h : Metric4) (t : ℝ) (v : SeedAxisJet) (i a : Index) :
    seedAxis_linearRhs g h t (seedAxis_first i a) v = seedAxis_hessian g h t v 0 i a := by
  simp only [seedAxis_first,seedAxis_linearRhs,seedAxis_raiseHessian,
    seedAxis_loweredHessian,seedAxis_hessian,seedAxis_residual,_root_.sum_apply,
    _root_.smul_apply,_root_.add_apply,_root_.sub_apply]

private def seedAxis_initial (g h : Metric4) : SeedAxisJet
  | none => 1
  | some (.inl _) => 0
  | some (.inr (i,a)) =>
    ((g (seedAxis_base 0))⁻¹ *ᵥ (fun j => -h (seedAxis_base 0) i j / 2)) a

private theorem seedAxis_initial_lower (g h : Metric4)
    (hg : (g (seedAxis_base 0)).IsSymm) (hd : IsUnit (g (seedAxis_base 0)).det) (i j : Index) :
    (∑ a : Index, g (seedAxis_base 0) a j * seedAxis_initial g h (seedAxis_first i a)) =
      -h (seedAxis_base 0) i j / 2 := by
  have hSym : (∑ a : Index, g (seedAxis_base 0) a j * seedAxis_initial g h (seedAxis_first i a)) =
      (∑ a : Index, g (seedAxis_base 0) j a * seedAxis_initial g h (seedAxis_first i a)) :=
    Finset.sum_congr rfl fun a _ => by rw [hg.apply j a]
  rw [hSym]
  change (g (seedAxis_base 0) *ᵥ ((g (seedAxis_base 0))⁻¹ *ᵥ _)) j = _
  rw [mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]

private theorem seedAxis_operator_smooth {g h : Metric4} {I : Set ℝ} (hI : IsOpen I)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) (Prod.fst ⁻¹' I))
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h p i j) (Prod.fst ⁻¹' I))
    (hd : ∀ t ∈ I, (g (seedAxis_base t)).det ≠ 0) :
    ContDiffOn ℝ ∞ (seedAxis_operator g h) I ∧
      ∀ k i a, ContDiffOn ℝ ∞ (fun t => seedAxis_raiseHessian
        (g (seedAxis_base t)) (seedAxis_linearResidual g h t) k i a) I := by
  have hS : IsOpen (Prod.fst ⁻¹' I : Set Four) := hI.preimage continuous_fst
  have hLine : ContDiff ℝ ∞ seedAxis_base := contDiff_id.prodMk contDiff_const
  have hl {F : Function4} (hF : ContDiffOn ℝ ∞ F (Prod.fst ⁻¹' I)) :
      ContDiffOn ℝ ∞ (fun t => F (seedAxis_base t)) I :=
    hF.comp hLine.contDiffOn (fun _ ht => ht)
  have hdG := fun k i j => contDiffOn_d4_of_isOpen hS (hg i j) k
  have hdH := fun k i j => contDiffOn_d4_of_isOpen hS (hh i j) k
  have hAxisEntry (i j : Index) : ContDiffOn ℝ ∞ (fun p : Four => g (seedAxis_base p.1) i j)
      (Prod.fst ⁻¹' I) := (hl (hg i j)).comp contDiffOn_fst (fun _ hp => hp)
  have hi (i j : Index) : ContDiffOn ℝ ∞ (fun t => (g (seedAxis_base t))⁻¹ i j) I :=
    hl (inv_contDiffOn_entries hAxisEntry (fun p hp => hd p.1 hp) i j)
  have hR (k i j : Index) : ContDiffOn ℝ ∞ (fun t => seedAxis_linearResidual g h t k i j) I := by
    unfold seedAxis_linearResidual
    refine ((hl (hdH k i j)).smul contDiffOn_const).add (ContDiffOn.sum fun a _ => ?_)
    exact ((((hl (hdG a i j)).smul contDiffOn_const).add
      ((hl (contDiffOn_d4_of_isOpen hS (hdG a i j) k)).smul contDiffOn_const)).add
      ((hl (hdG k a j)).smul contDiffOn_const)).add ((hl (hdG k i a)).smul contDiffOn_const)
  have hL (k i a : Index) : ContDiffOn ℝ ∞ (fun t => seedAxis_raiseHessian
      (g (seedAxis_base t)) (seedAxis_linearResidual g h t) k i a) I := by
    unfold seedAxis_raiseHessian seedAxis_loweredHessian
    exact ContDiffOn.sum fun b _ => (hi a b).smul
      ((contDiffOn_const (c := (-(1 : ℝ)/2))).smul (((hR k i b).add (hR i k b)).sub (hR b k i)))
  have hRhs (i : SeedAxisCoordinate) : ContDiffOn ℝ ∞ (fun t => seedAxis_linearRhs g h t i) I := by
    rcases i with _ | (a | ⟨i,a⟩)
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hL 0 i a
  refine ⟨?_,hL⟩
  unfold seedAxis_operator
  exact ContDiffOn.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ SeedAxisJet SeedAxisJet).contDiff
    |>.comp_contDiffOn (hRhs i) |>.clm_apply contDiffOn_const

end QG.Scalar.Laboratory
