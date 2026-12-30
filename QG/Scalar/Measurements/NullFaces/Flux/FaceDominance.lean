import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine
import QG.Scalar.Measurements.NullFaces.Operators.ClosedPatch
import Mathlib.Tactic.ComputeDegree

/-! Uniform angular representatives on the compact affine annulus. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

private def coefficientsContinuousOn (P : ℝ → Polynomial ℝ) (U : Set ℝ) : Prop :=
  ∀ m : ℕ, ContinuousOn (fun r => (P r).coeff m) U

private theorem coefficientsContinuousOn.C {f : ℝ → ℝ} {U : Set ℝ} (hf : ContinuousOn f U) :
    coefficientsContinuousOn (fun r => Polynomial.C (f r)) U := by
  intro m
  cases m with
  | zero => simpa only [Polynomial.coeff_C_zero] using hf
  | succ m => simpa only [Polynomial.coeff_C_succ] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) U)

private theorem coefficientsContinuousOn.const (p : Polynomial ℝ) (U : Set ℝ) :
    coefficientsContinuousOn (fun _ => p) U :=
  fun _ => continuousOn_const

private theorem coefficientsContinuousOn.add {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsContinuousOn P U) (hQ : coefficientsContinuousOn Q U) :
    coefficientsContinuousOn (fun r => P r + Q r) U := by
  intro m
  exact ((hP m).add (hQ m)).congr fun r _ => Polynomial.coeff_add _ _ _

private theorem coefficientsContinuousOn.sub {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsContinuousOn P U) (hQ : coefficientsContinuousOn Q U) :
    coefficientsContinuousOn (fun r => P r - Q r) U := by
  intro m
  exact ((hP m).sub (hQ m)).congr fun r _ => Polynomial.coeff_sub _ _ _

private theorem coefficientsContinuousOn.mul {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsContinuousOn P U) (hQ : coefficientsContinuousOn Q U) :
    coefficientsContinuousOn (fun r => P r * Q r) U := by
  intro m
  simp only [Polynomial.coeff_mul]
  exact continuousOn_finsetSum _ fun k _ => (hP k.1).mul (hQ k.2)

private theorem coefficientsContinuousOn.pow {P : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsContinuousOn P U) (k : ℕ) :
    coefficientsContinuousOn (fun r => (P r)^k) U := by
  induction k with
  | zero => simpa only [pow_zero] using coefficientsContinuousOn.const 1 U
  | succ k ih => simpa only [pow_succ] using ih.mul hP

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

private theorem faceAngularCoeffs (D : Diamond e b z) (s : Species) :
    coefficientsContinuousOn (fun r => angularSquarePoly D r s) (Ioo 0 D.rim) := by
  let U := Ioo (0 : ℝ) D.rim
  have hφr : ContinuousOn (φr D) U := fun r hr =>
    (faceRadial_derivatives D hr).1.continuousAt.continuousWithinAt
  have hφu : ContinuousOn (φu D) U := fun r hr =>
    (faceRadial_derivatives D hr).2.1.continuousAt.continuousWithinAt
  have hk : ContinuousOn (fun r => D.k (0,r)) U := fun r hr =>
    (faceRadial_derivatives D hr).2.2.1.continuousAt.continuousWithinAt
  have hV : ContinuousOn (fun r => D.V (0,r)) U := fun r hr =>
    (faceRadial_derivatives D hr).2.2.2.continuousAt.continuousWithinAt
  have hX := coefficientsContinuousOn.const Polynomial.X U
  have hA := coefficientsContinuousOn.const angularFactorPoly U
  have hdet : coefficientsContinuousOn (fun r => polarDetPoly D r) U := by
    unfold polarDetPoly
    apply coefficientsContinuousOn.add
    · exact (coefficientsContinuousOn.C (by fun_prop)).mul hA
    · apply coefficientsContinuousOn.pow
      apply coefficientsContinuousOn.sub
      · apply coefficientsContinuousOn.add
        · exact ((coefficientsContinuousOn.const _ U).mul hX).mul
            (((hX.add (coefficientsContinuousOn.const _ U)).mul
              (coefficientsContinuousOn.C (by fun_prop))).sub
              (coefficientsContinuousOn.C (by fun_prop)))
        · exact hX.mul (coefficientsContinuousOn.C (by fun_prop))
      · exact hX.mul (coefficientsContinuousOn.C (by fun_prop))
  cases s
  · exact (hA.pow 4).mul (hdet.pow 4)
  · exact hA
  · exact ((coefficientsContinuousOn.const _ U).mul hA).mul ((hA.pow 4).mul (hdet.pow 4))

private theorem faceAngularDegree (D : Diamond e b z) (r : ℝ) (s : Species) :
    (angularSquarePoly D r s).natDegree ≤ 26 := by
  cases s <;> simp only [angularSquarePoly, polarDetPoly, angularFactorPoly] <;>
    compute_degree <;> norm_num

private theorem faceAngularPoly_eq_sum (D : Diamond e b z) (r : ℝ) (s : Species)
    (f : Function3) (y : Space3) :
    applyAngularPoly (angularSquarePoly D r s) f y =
      ∑ k ∈ Finset.range 27, (angularSquarePoly D r s).coeff k * ((angularLaplace^[k]) f) y := by
  exact Polynomial.sum_over_range' _
    (f := fun k a => a * ((angularLaplace^[k]) f) y) (fun _ => zero_mul _) _
    (Nat.lt_succ_of_le (faceAngularDegree D r s))

private theorem jointPartial_eq_fderiv {f : Function4} (hf : Differentiable ℝ f)
    (i : Axis) (p : Four) :
    partialD (fun y => f (p.1,y)) i p.2 = fderiv ℝ f p (0,axis i) := by
  have hA : HasFDerivAt (fun y : Space3 => (p.1,y))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hB := (hf p).hasFDerivAt.comp p.2 hA
  exact congrArg (fun T : Space3 →L[ℝ] ℝ => T (axis i)) hB.fderiv

private theorem jointPartial_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (fun p : Four => partialD (fun y => f (p.1,y)) i p.2) := by
  simp_rw [jointPartial_eq_fderiv (hf.differentiable (by simp)) i]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem jointAngularLaplace_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Four => angularLaplace (fun y => f (p.1,y)) p.2) := by
  have hpp (i j : Axis) := jointPartial_smooth (jointPartial_smooth hf i) j
  have hcoord (i : Axis) : ContDiff ℝ ∞ (fun p : Four => p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  unfold angularLaplace grad2
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hcoord i).mul (hcoord j)).mul (hpp i j)).sub
      (ContDiff.sum fun i _ => hpp i i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => (hcoord i).mul (jointPartial_smooth hf i)))

private theorem jointAngularIterate_smooth {f : Function4} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : Four => ((angularLaplace^[k]) (fun y => f (p.1,y))) p.2) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact jointAngularLaplace_smooth
      (f := fun p : Four => ((angularLaplace^[k]) (fun y => f (p.1,y))) p.2) ih

private theorem jointAngularPoly_continuousOn (D : Diamond e b z) (s : Species)
    {f : Function4} (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (fun p : Four => applyAngularPoly
      (angularSquarePoly D (Function.invFunOn D.affine (Icc 0 D.rim) p.1) s)
      (fun y => f (p.1,y)) p.2) (Ioo 0 D.B ×ˢ (univ : Set Space3)) := by
  simp_rw [faceAngularPoly_eq_sum]
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hi := (faceAffineInverse_continuousOn D).mono Ioo_subset_Icc_self
  have hm : MapsTo (Function.invFunOn D.affine (Icc 0 D.rim)) (Ioo 0 D.B) (Ioo 0 D.rim) :=
    fun _ ht => faceAffineInverse_mem D ht
  have hc := ((faceAngularCoeffs D s k).comp hi hm).comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (Ioo 0 D.B ×ˢ (univ : Set Space3)) (Ioo 0 D.B) from fun _ h => h.1)
  exact hc.mul (jointAngularIterate_smooth hf k).continuous.continuousOn

/-- The actual interior annular support supplies the uniform domination
needed to integrate canonical angular Parseval over affine time. -/
theorem angularFluxParseval_supportedPotential (D : Diamond e b z)
    {I : Set ℝ} {O O' : Disk} {a a' : Species → Function4} (hI : closure I ⊆ Ioo 0 D.B)
    (ha : supportedPotential I O a) (ha' : supportedPotential I O' a') :
    AngularFluxParseval modes D a a' := by
  let K := closure I
  have hK : IsCompact K := (isCompact_Icc : IsCompact (Icc (0 : ℝ) D.B)).of_isClosed_subset
    isClosed_closure (hI.trans Ioo_subset_Icc_self)
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have hcompact : IsCompact (K ×ˢ (univ : Set Angle)) := hK.prod isCompact_univ
  have hbound {F : Four → ℝ} (hF : ContinuousOn F (Ioo 0 D.B ×ˢ (univ : Set Space3))) :
      ∃ M : ℝ, ∀ t ∈ K, ∀ n : Angle, ‖F (t,n.val)‖ ≤ M := by
    have hmap : Continuous (fun p : ℝ × Angle => (p.1,p.2.val)) :=
      continuous_fst.prodMk continuous_snd.subtype_val
    have hm : MapsTo (fun p : ℝ × Angle => (p.1,p.2.val))
        (K ×ˢ (univ : Set Angle)) (Ioo 0 D.B ×ˢ (univ : Set Space3)) :=
      fun _ h => ⟨hI h.1, mem_univ _⟩
    obtain ⟨M,hM⟩ := hcompact.bddAbove_image (hF.norm.comp hmap.continuousOn hm)
    exact ⟨M, fun t ht n => hM (mem_image_of_mem _ (show (t,n) ∈ K ×ˢ univ from
      ⟨ht,mem_univ _⟩))⟩
  let P (t : ℝ) := angularSquarePoly D (Function.invFunOn D.affine (Icc 0 D.rim) t)
  let dt (f : Function4) : Function4 := fun p => deriv (fun u => f (u,p.2)) p.1
  let op (s : Species) (g : Function4) : Function4 := fun p =>
    applyAngularPoly (P p.1 s) (fun y => g (p.1,y)) p.2
  have hOne (s : Species) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ K, ∀ n : Angle,
      ‖a s (t,n.val)‖ ≤ M ∧ ‖dt (a s) (t,n.val)‖ ≤ M ∧
      ‖op s (a' s) (t,n.val)‖ ≤ M ∧ ‖op s (dt (a' s)) (t,n.val)‖ ≤ M := by
    have hf := contDiff_infty.mpr (ha s).1
    have hg := contDiff_infty.mpr (ha' s).1
    obtain ⟨M₁,hM₁⟩ := hbound hf.continuous.continuousOn
    obtain ⟨M₂,hM₂⟩ := hbound (faceTimeDeriv_smooth hf).continuous.continuousOn
    obtain ⟨M₃,hM₃⟩ := hbound (jointAngularPoly_continuousOn D s hg)
    obtain ⟨M₄,hM₄⟩ := hbound (jointAngularPoly_continuousOn D s (faceTimeDeriv_smooth hg))
    exact ⟨max 0 (max (max M₁ M₂) (max M₃ M₄)), le_max_left _ _, fun t ht n =>
      ⟨(hM₁ t ht n).trans (by simp), (hM₂ t ht n).trans (by simp),
        (hM₃ t ht n).trans (by simp), (hM₄ t ht n).trans (by simp)⟩⟩
  choose M hM hRep using hOne
  let B := max (M .odd) (max (M .polar) (M .scalar))
  have hB (s : Species) : M s ≤ B := by
    cases s <;> simp [B]
  have hB₀ : 0 ≤ B := (hM .odd).trans (hB .odd)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let C := 6 * (‖(ContinuousMap.toLp 2 solid ℝ : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid)‖ * B) ^ 2
  apply angularFluxParseval_of_bounded_partial_sums D ha ha'
    (weightedPatchFlux_intervalIntegrable D hI ha ha') C
  intro S t _
  by_cases ht : t ∈ K
  · apply weightedPatchFlux_partial_sum_le D ha ha' t B hB₀ _ S
    intro s n
    have h := hRep s t ht n
    exact ⟨h.1.trans (hB s), h.2.1.trans (hB s), h.2.2.1.trans (hB s), h.2.2.2.trans (hB s)⟩
  · have he (j : ModeIndex) : weightedPatchFlux modes D a a' j t = 0 :=
      weightedPatchFlux_eq_zero_off D ha ha' j (fun h => ht (subset_closure h))
    simp only [he, Finset.sum_const_zero, norm_zero]
    positivity

/-- The curved fixed-mark commutation conclusion on the actual harmonic
basis, with the physical energy admission left explicit. -/
theorem patchCommutation_of_supported_angular_energy
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
    (w : Field x) (V : Inverse modes D positive C) (S : History → Tangent)
    (hEnergy : ∀ (I : Set ℝ) (O : Disk) (a : Species → Function4), IsOpen I →
      closure I ⊆ Ioo 0 D.B → supportedPotential I O a →
      energyDomain positive D.B (angularRead modes D a)) : PatchCommutation w V S := by
  apply patchCommutation_of_angular_parseval w V S hEnergy
  · intro I O a _ hcl ha j t ht
    exact ⟨(potentialMode_hasDerivAt ha j t).differentiableAt,
      angularMultiplier_differentiableAt D j (hcl (subset_closure ht))⟩
  · intro I O O' a a' _ hcl ha ha'
    exact angularFluxParseval_supportedPotential D hcl ha ha'

end QG.Scalar.Laboratory
