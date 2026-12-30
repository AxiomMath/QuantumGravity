import QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisJets
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisPolynomial

/-! Normalize the actual curved metric variation on the Cartesian observer axis. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.ADM (d4_time contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_sum d4_mul)
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private wardBackground_smooth wardBackground_invertible from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private incoming_constant_of_deriv_zero from QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
open private faceCartesian_d4_eventuallyEq from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
open private SeedAxisCoordinate SeedAxisJet seedAxis_base seedAxis_value seedAxis_first
  seedAxis_loweredHessian seedAxis_raiseHessian seedAxis_hessian_symm seedAxis_hessian_cancels seedAxis_residual
  seedAxis_residual_apply seedAxis_linearResidual seedAxis_hessian seedAxis_linearRhs
  seedAxis_linearRhs_first seedAxis_operator seedAxis_operator_apply seedAxis_operator_smooth
  seedAxis_initial seedAxis_initial_lower from QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisJets

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem seedAxis_differentiable_d4 {F : Function4} {p : Four}
    (hF : ContDiffAt ℝ 2 F p) (i : Index) : DifferentiableAt ℝ (d4 F i) p :=
  ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private theorem seedAxis_metric_derivative {g h : Metric4} {X : Four → Four} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hh : ∀ i j, DifferentiableAt ℝ (fun q => h q i j) p)
    (hX : ContDiffAt ℝ 2 X p) (i j : Index) :
    let F (q : Four) := (h + lie g X) q i j
    let x (a : Index) (q : Four) := at4 (X q) a
    let D (k a : Index) := d4 (x a) k
    DifferentiableAt ℝ F p ∧ ∀ k, d4 F k p =
      d4 (fun q => h q i j) k p + (∑ a : Index,
        (D k a p * d4 (fun q => g q i j) a p +
          x a p * d4 (d4 (fun q => g q i j) a) k p +
          d4 (fun q => g q a j) k p * D i a p +
          d4 (fun q => g q i a) k p * D j a p +
          g p a j * d4 (D i a) k p + g p i a * d4 (D j a) k p)) := by
  intro F x D
  have hx (a : Index) : ContDiffAt ℝ 2 (x a) p := by
    simp only [x,← coordinate_apply]
    exact (coordinate a).contDiff.contDiffAt.comp p hX
  let A (a : Index) (q : Four) := x a q * d4 (fun q => g q i j) a q
  let B (a : Index) (q : Four) := g q a j * D i a q
  let C (a : Index) (q : Four) := g q i a * D j a q
  have hA (a : Index) : DifferentiableAt ℝ (A a) p :=
    ((hx a).differentiableAt two_ne_zero).mul (seedAxis_differentiable_d4 (hg i j) a)
  have hB (a : Index) : DifferentiableAt ℝ (B a) p :=
    ((hg a j).differentiableAt two_ne_zero).mul (seedAxis_differentiable_d4 (hx a) i)
  have hC (a : Index) : DifferentiableAt ℝ (C a) p :=
    ((hg i a).differentiableAt two_ne_zero).mul (seedAxis_differentiable_d4 (hx a) j)
  have hSum : DifferentiableAt ℝ (fun q => ∑ a : Index, (A a q+B a q+C a q)) p :=
    DifferentiableAt.fun_sum fun a _ => ((hA a).fun_add (hB a)).fun_add (hC a)
  have hEq : F = fun q => h q i j + (∑ a : Index, (A a q+B a q+C a q)) := rfl
  refine ⟨by rw [hEq]; exact (hh i j).fun_add hSum,fun k => ?_⟩
  rw [hEq,dadd (hh i j) hSum,d4_sum Finset.univ (fun a _ => ((hA a).fun_add (hB a)).fun_add (hC a))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dadd ((hA a).fun_add (hB a)) (hC a),dadd (hA a) (hB a)]
  change d4 (fun q => x a q * d4 (fun q => g q i j) a q) k p +
    d4 (fun q => g q a j * D i a q) k p + d4 (fun q => g q i a * D j a q) k p = _
  rw [d4_mul ((hx a).differentiableAt two_ne_zero) (seedAxis_differentiable_d4 (hg i j) a),
    d4_mul ((hg a j).differentiableAt two_ne_zero) (seedAxis_differentiable_d4 (hx a) i),
    d4_mul ((hg i a).differentiableAt two_ne_zero) (seedAxis_differentiable_d4 (hx a) j)]
  change D k a p * _ + _ + (_ + _) + (_ + _) = _
  ring

private theorem seedAxis_jetResidual_symm {g h : Metric4} {I : Set ℝ} (hI : IsOpen I)
    (hg : ∀ p : Four, p.1 ∈ I → (g p).IsSymm) (hh : ∀ p : Four, p.1 ∈ I → (h p).IsSymm)
    {t : ℝ} (ht : t ∈ I) (v : SeedAxisJet) (k i j : Index) :
    seedAxis_residual g h t v k i j = seedAxis_residual g h t v k j i := by
  let p := seedAxis_base t
  have hS : IsOpen (Prod.fst ⁻¹' I : Set Four) := hI.preimage continuous_fst
  have hn : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ I := hS.mem_nhds ht
  have hG (i j : Index) : (fun q => g q i j) =ᶠ[𝓝 p] (fun q => g q j i) :=
    hn.mono fun q hq => (hg q hq).apply j i
  have hH : (fun q => h q i j) =ᶠ[𝓝 p] (fun q => h q j i) :=
    hn.mono fun q hq => (hh q hq).apply j i
  rw [seedAxis_residual_apply,seedAxis_residual_apply,(faceCartesian_d4_eventuallyEq hH k).eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(faceCartesian_d4_eventuallyEq (hG i j) a).eq_of_nhds,
    (faceCartesian_d4_eventuallyEq (faceCartesian_d4_eventuallyEq (hG i j) a) k).eq_of_nhds,
    (faceCartesian_d4_eventuallyEq (hG a j) k).eq_of_nhds,
    (faceCartesian_d4_eventuallyEq (hG i a) k).eq_of_nhds]
  ring

private theorem seedAxis_normalize {g h : Metric4} {τ : ℝ} (hτ : 0 < τ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) (Prod.fst ⁻¹' Ioo (-τ) τ))
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun q => h q i j) (Prod.fst ⁻¹' Ioo (-τ) τ))
    (hgs : ∀ p : Four, p.1 ∈ Ioo (-τ) τ → (g p).IsSymm)
    (hhs : ∀ p : Four, p.1 ∈ Ioo (-τ) τ → (h p).IsSymm)
    (hd : ∀ t ∈ Ioo (-τ) τ, (g (seedAxis_base t)).det ≠ 0) :
    ∃ X : Four → Four, (∀ n : ℕ, ContDiffOn ℝ n X (Prod.fst ⁻¹' Ioo (-τ) τ)) ∧
      ∀ t ∈ Ioo (-τ) τ, (h + lie g X) (t,0) = 0 ∧
        ∀ k i j, d4 (fun p => (h + lie g X) p i j) k (t,0) = 0 := by
  let I := Ioo (-τ) τ
  let S : Set Four := Prod.fst ⁻¹' I
  have hI : IsOpen I := isOpen_Ioo
  have hS : IsOpen S := hI.preimage continuous_fst
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hτ,hτ⟩
  obtain ⟨hA,hL⟩ := seedAxis_operator_smooth hI hg hh hd
  obtain ⟨v,hv,hvS,hv'⟩ := seedAxis_affineTransport (seedAxis_operator g h) (fun _ => 0) hτ
    (contDiffOn_infty.mp hA) (fun _ => contDiffOn_const) (seedAxis_initial g h)
  have hAxisDeriv (t : ℝ) (ht : t ∈ I) (i : SeedAxisCoordinate) :
      HasDerivAt (fun s => v s i) (seedAxis_linearRhs g h t i (v t)) t := by
    let L : SeedAxisJet →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hD : HasDerivAt (fun s => v s i) (L (seedAxis_operator g h t (v t) + 0)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hv' t ht)
    simpa only [L,ContinuousLinearMap.proj_apply,add_zero,seedAxis_operator_apply] using hD
  have hOneDeriv (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s => v s none) 0 t :=
    hAxisDeriv t ht none
  have hOne (t : ℝ) (ht : t ∈ I) : v t none = 1 :=
    (incoming_constant_of_deriv_zero hI (convex_Ioo _ _) hOneDeriv ht h0).trans (by rw [hv]; rfl)
  let A (a : Index) (t : ℝ) := v t (seedAxis_value a)
  let B (i a : Index) (t : ℝ) := v t (seedAxis_first i a)
  let C (k i a : Index) (t : ℝ) := seedAxis_hessian g h t (v t) k i a
  have hAS (a : Index) (n : ℕ) : ContDiffOn ℝ n (A a) I := contDiffOn_pi.mp (hvS n) _
  have hBS (i a : Index) (n : ℕ) : ContDiffOn ℝ n (B i a) I := contDiffOn_pi.mp (hvS n) _
  have hCS (k i a : Index) (n : ℕ) : ContDiffOn ℝ n (C k i a) I := by
    have hEq (t : ℝ) : C k i a t = seedAxis_raiseHessian (g (seedAxis_base t))
        (seedAxis_linearResidual g h t) k i a (v t) := by
      simp only [C,seedAxis_hessian,seedAxis_raiseHessian,seedAxis_residual,seedAxis_loweredHessian,
        _root_.sum_apply,_root_.smul_apply,_root_.add_apply,_root_.sub_apply]
    exact (((contDiffOn_infty.mp (hL k i a)) n).clm_apply (hvS n)).congr (fun t _ => hEq t)
  have hRS (t : ℝ) (ht : t ∈ I) := seedAxis_jetResidual_symm hI hgs hhs ht (v t)
  have hCC (t : ℝ) (ht : t ∈ I) (k i a : Index) : C k i a t = C i k a t :=
    seedAxis_hessian_symm (g (seedAxis_base t)) (seedAxis_residual g h t (v t)) (hRS t ht) k i a
  obtain ⟨X,hX,hXjet⟩ := seedAxis_displacement_of_jets hI hAS hBS hCS hCC
    (fun t ht a => hAxisDeriv t ht (seedAxis_value a))
    (fun t ht i a => (hAxisDeriv t ht (seedAxis_first i a)).congr_deriv (seedAxis_linearRhs_first g h t (v t) i a).symm)
  let M := h + lie g X
  have hM (t : ℝ) (ht : t ∈ I) (i j : Index) :=
    seedAxis_metric_derivative (p := (t,0))
      (fun a b => ((hg a b).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (hS.mem_nhds ht))
      (fun a b => (((hh a b).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
        (hS.mem_nhds ht)).differentiableAt one_ne_zero)
      ((hX 2).contDiffAt (hS.mem_nhds ht)) i j
  have hZeroJet (t : ℝ) (ht : t ∈ I) (k i j : Index) : d4 (fun p => M p i j) k (t,0) = 0 := by
    have hZ := (hM t ht i j).2 k
    dsimp only at hZ
    simp_rw [show ∀ a, at4 (X (t,0)) a = A a t from fun a => (hXjet t ht a).1,
      show ∀ i a, d4 (fun p => at4 (X p) a) i (t,0) = B i a t from fun i a => (hXjet t ht a).2.1 i,
      show ∀ k i a, d4 (d4 (fun p => at4 (X p) a) i) k (t,0) = C k i a t from fun k i a => (hXjet t ht a).2.2 k i] at hZ
    have he : d4 (fun p => (h + lie g X) p i j) k (t,0) = seedAxis_residual g h t (v t) k i j +
        (∑ a : Index, g (seedAxis_base t) a j * C k i a t) +
        (∑ a : Index, g (seedAxis_base t) i a * C k j a t) := by
      rw [hZ,seedAxis_residual_apply,hOne t ht,mul_one]
      simp only [A,B,seedAxis_base,add_assoc,← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    exact he.trans (seedAxis_hessian_cancels (g (seedAxis_base t)) (seedAxis_residual g h t (v t))
      (hgs (t,0) ht) (isUnit_iff_ne_zero.mpr (hd t ht)) (hRS t ht) k i j)
  have hInitial (i j : Index) : M (0,0) i j = 0 := by
    have hA0 (a : Index) : A a 0 = 0 := by
      change v 0 (seedAxis_value a) = 0
      rw [hv]
      rfl
    have hB0 (i a : Index) : B i a 0 = seedAxis_initial g h (seedAxis_first i a) := by
      exact congrFun hv (seedAxis_first i a)
    have hEntry (a : Index) := (hXjet 0 h0 a).1.trans (hA0 a)
    have hy (i a : Index) := ((hXjet 0 h0 a).2.1 i).trans (hB0 i a)
    have hLower (i j : Index) :
        (∑ a : Index, g (0,0) a j * seedAxis_initial g h (seedAxis_first i a)) = -h (0,0) i j / 2 :=
      seedAxis_initial_lower g h (hgs (0,0) h0) (isUnit_iff_ne_zero.mpr (hd 0 h0)) i j
    change h (0,0) i j + lie g X (0,0) i j = 0
    simp only [lie,Matrix.of_apply,hEntry,hy,zero_mul,zero_add,Finset.sum_add_distrib]
    rw [show (∑ a : Index, g (0,0) i a * seedAxis_initial g h (seedAxis_first j a)) =
      ∑ a : Index, g (0,0) a i * seedAxis_initial g h (seedAxis_first j a) from
      Finset.sum_congr rfl fun a _ => by rw [(hgs (0,0) h0).apply a i]]
    change h (0,0) i j + (_ + _) = 0
    rw [hLower i j,hLower j i,(hhs (0,0) h0).apply i j]
    ring
  refine ⟨X,hX,fun t ht => ⟨?_,hZeroJet t ht⟩⟩
  ext i j
  have htDeriv (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun s => M (s,0) i j) 0 s := by
    have hDiff : DifferentiableAt ℝ (fun q : Four => M q i j) (s,0) := (hM s hs i j).1
    have hEq := d4_time hDiff
    rw [hZeroJet s hs 0 i j] at hEq
    have hLine : DifferentiableAt ℝ (fun t : ℝ => (t,(0 : Space3))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hCut : DifferentiableAt ℝ (fun t => M (t,0) i j) s := by
      change DifferentiableAt ℝ ((fun q : Four => M q i j) ∘ fun t : ℝ => (t,(0 : Space3))) s
      exact hDiff.comp s hLine
    exact hCut.hasDerivAt.congr_deriv hEq.symm
  exact (incoming_constant_of_deriv_zero hI (convex_Ioo _ _) htDeriv ht h0).trans (hInitial i j)

/-- The value and first Cartesian jet of the moved signed Green variation
vanish on the observer axis of the original curved seed slab. -/
theorem SeedDiamondRawInputs.signedGreen_axisMove
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ}
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {p : Param}
    (hχ : Completion χ) (hz : Seed c χ p z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ X : Four → Four, (∀ n : ℕ, ContDiffOn ℝ n X (Prod.fst ⁻¹' D.slab)) ∧
        ∀ t ∈ D.slab, ((A-R).1 + lie D.g X) (t,0) = 0 ∧
          ∀ k i j, d4 (fun p => ((A-R).1 + lie D.g X) p i j) k (t,0) = 0 := by
  intro D J R A hR hA
  have hSlab : D.slab = Ioo (-τ) τ := rfl
  have hh (i j : Index) : ContDiffOn ℝ ∞ (fun p => (A-R).1 p i j) (Prod.fst ⁻¹' D.slab) := by
    apply contDiffOn_infty.mpr
    intro n
    let E : Tensor ≃L[ℝ] (Index → Index → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    have hM := ((hA.1 n).1.sub (hR.1 n).1)
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (E.contDiff.comp_contDiffOn hM) i) j
  have hSym (p : Four) (hp : p.1 ∈ D.slab) : ((A-R).1 p).IsSymm :=
    (hA.2 p hp).1.sub (hR.2 p hp).1
  rw [hSlab] at hh hSym ⊢
  exact seedAxis_normalize (P.future_mem.1.trans P.future_mem.2)
    (fun i j => hSlab ▸ wardBackground_smooth D i j) hh
    (fun p hp => original_symm p (hSlab ▸ hp)) hSym
    (fun t ht => wardBackground_invertible D (t,0) (hSlab ▸ ht))

end QG.Scalar.Laboratory
