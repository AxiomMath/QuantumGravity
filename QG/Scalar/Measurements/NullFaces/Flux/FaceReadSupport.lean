import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyRadial
import QG.Scalar.Measurements.NullFaces.Flux.FaceFlux
import Mathlib.Tactic.ComputeDegree

/-! Smooth compactly supported representatives of the actual angular reads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Barriers
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

private def coefficientsSmoothOn (P : ℝ → Polynomial ℝ) (U : Set ℝ) : Prop :=
  ∀ m : ℕ, ContDiffOn ℝ ∞ (fun r => (P r).coeff m) U

private theorem coefficientsSmoothOn.C {f : ℝ → ℝ} {U : Set ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    coefficientsSmoothOn (fun r => Polynomial.C (f r)) U := by
  intro m
  cases m with
  | zero => simpa only [Polynomial.coeff_C_zero] using hf
  | succ m => simpa only [Polynomial.coeff_C_succ] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => (0 : ℝ)) U)

private theorem coefficientsSmoothOn.const (p : Polynomial ℝ) (U : Set ℝ) :
    coefficientsSmoothOn (fun _ => p) U :=
  fun _ => contDiffOn_const

private theorem coefficientsSmoothOn.add {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsSmoothOn P U) (hQ : coefficientsSmoothOn Q U) :
    coefficientsSmoothOn (fun r => P r + Q r) U := by
  intro m
  exact ((hP m).add (hQ m)).congr fun r _ => Polynomial.coeff_add _ _ _

private theorem coefficientsSmoothOn.sub {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsSmoothOn P U) (hQ : coefficientsSmoothOn Q U) :
    coefficientsSmoothOn (fun r => P r - Q r) U := by
  intro m
  exact ((hP m).sub (hQ m)).congr fun r _ => Polynomial.coeff_sub _ _ _

private theorem coefficientsSmoothOn.mul {P Q : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsSmoothOn P U) (hQ : coefficientsSmoothOn Q U) :
    coefficientsSmoothOn (fun r => P r * Q r) U := by
  intro m
  simp only [Polynomial.coeff_mul]
  exact ContDiffOn.sum fun k _ => (hP k.1).mul (hQ k.2)

private theorem coefficientsSmoothOn.pow {P : ℝ → Polynomial ℝ} {U : Set ℝ}
    (hP : coefficientsSmoothOn P U) (k : ℕ) :
    coefficientsSmoothOn (fun r => (P r)^k) U := by
  induction k with
  | zero => simpa only [pow_zero] using coefficientsSmoothOn.const 1 U
  | succ k ih => simpa only [pow_succ] using ih.mul hP

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

private def readPoly (D : Diamond e b z) (r : ℝ) (s : Species) : Polynomial ℝ :=
  match s with
  | .odd => 1
  | .scalar | .polar => angularFactorPoly^2 * (polarDetPoly D r)^2

private theorem readPoly_coefficients (D : Diamond e b z) (s : Species) :
    coefficientsSmoothOn (fun r => readPoly D r s) (Ioo 0 D.rim) := by
  let U := Ioo (0 : ℝ) D.rim
  obtain ⟨hφr,hφu,hk,hV⟩ := faceRadialData_smooth D
  have hX := coefficientsSmoothOn.const Polynomial.X U
  have hA := coefficientsSmoothOn.const angularFactorPoly U
  have hdet : coefficientsSmoothOn (fun r => polarDetPoly D r) U := by
    unfold polarDetPoly
    apply coefficientsSmoothOn.add
    · exact (coefficientsSmoothOn.C (by fun_prop)).mul hA
    · apply coefficientsSmoothOn.pow
      apply coefficientsSmoothOn.sub
      · apply coefficientsSmoothOn.add
        · exact ((coefficientsSmoothOn.const _ U).mul hX).mul
            (((hX.add (coefficientsSmoothOn.const _ U)).mul
              (coefficientsSmoothOn.C (by fun_prop))).sub
              (coefficientsSmoothOn.C (by fun_prop)))
        · exact hX.mul (coefficientsSmoothOn.C (by fun_prop))
      · exact hX.mul (coefficientsSmoothOn.C (by fun_prop))
  cases s
  · exact (hA.pow 2).mul (hdet.pow 2)
  · exact coefficientsSmoothOn.const 1 U
  · exact (hA.pow 2).mul (hdet.pow 2)

private theorem readPoly_degree (D : Diamond e b z) (r : ℝ) (s : Species) :
    (readPoly D r s).natDegree ≤ 12 := by
  cases s
  all_goals simp only [readPoly, polarDetPoly, angularFactorPoly]
  all_goals compute_degree
  all_goals norm_num

private theorem angularPoly_eq_sum (P : Polynomial ℝ) (N : ℕ) (hN : P.natDegree < N)
    (f : Function3) (y : Space3) :
    applyAngularPoly P f y =
      ∑ k ∈ Finset.range N, P.coeff k * ((angularLaplace^[k]) f) y :=
  Polynomial.sum_over_range' _ (f := fun k a => a * ((angularLaplace^[k]) f) y)
    (fun _ => zero_mul _) _ hN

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

private theorem jointAngularPoly_smoothOn {P : ℝ → Polynomial ℝ} {U : Set ℝ} {N : ℕ}
    (hP : coefficientsSmoothOn P U) (hN : ∀ t, (P t).natDegree < N)
    {f : Function4} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun p : Four => applyAngularPoly (P p.1)
      (fun y => f (p.1,y)) p.2) (U ×ˢ (univ : Set Space3)) := by
  simp_rw [angularPoly_eq_sum _ N (hN _)]
  refine ContDiffOn.sum fun k _ => ?_
  have hc := (hP k).comp contDiff_fst.contDiffOn
    (show MapsTo Prod.fst (U ×ˢ (univ : Set Space3)) U from fun _ h => h.1)
  exact hc.mul (jointAngularIterate_smooth hf k).contDiffOn

private def readPotential (D : Diamond e b z) (a : Species → Function4)
    (s : Species) (p : Four) : ℝ :=
  applyAngularPoly (readPoly D (Function.invFunOn D.affine (Icc 0 D.rim) p.1) s)
    (fun y => a s (p.1,y)) p.2

private theorem jointAngularPoly_tsupport (P : ℝ → Polynomial ℝ) (f : Function4) :
    tsupport (fun p : Four => applyAngularPoly (P p.1) (fun y => f (p.1,y)) p.2) ⊆
      tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_contra h
  have hmap : Continuous (fun y : Space3 => (p.1,y)) := continuous_const.prodMk continuous_id
  have he : (fun y : Space3 => f (p.1,y)) =ᶠ[𝓝 p.2] 0 := by
    have hnhds : (tsupport f)ᶜ ∈ 𝓝 p :=
      (isClosed_tsupport f).isOpen_compl.mem_nhds h
    filter_upwards [hmap.continuousAt hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hp (applyAngularPoly_zero_of_eventually_zero _ he)

theorem readPotential_supported (D : Diamond e b z) {I : Set ℝ} {O : Disk}
    {a : Species → Function4} (hI : closure I ⊆ Ioo 0 D.B) (ha : supportedPotential I O a) :
    supportedPotential I O (readPotential D a) := by
  intro s
  have hsub : tsupport (readPotential D a s) ⊆ tsupport (a s) :=
    jointAngularPoly_tsupport
      (fun t => readPoly D (Function.invFunOn D.affine (Icc 0 D.rim) t) s) (a s)
  have hs : ContDiff ℝ ∞ (readPotential D a s) := by
    have hi := faceAffineInverse_smooth D
    have hm : MapsTo (Function.invFunOn D.affine (Icc 0 D.rim)) (Ioo 0 D.B) (Ioo 0 D.rim) :=
      fun _ ht => faceAffineInverse_mem D ht
    have hc : coefficientsSmoothOn
        (fun t => readPoly D (Function.invFunOn D.affine (Icc 0 D.rim) t) s) (Ioo 0 D.B) :=
      fun k => (readPoly_coefficients D s k).comp hi hm
    have hlocal := jointAngularPoly_smoothOn hc
      (fun t => Nat.lt_succ_of_le (readPoly_degree D _ s)) (contDiff_infty.mpr (ha s).1)
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport (a s)
    · apply hlocal.contDiffAt
      exact (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hI (subset_closure ((ha s).2.2 hp).1), mem_univ _⟩
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (a s)).isOpen_compl.mem_nhds hp] with q hq
      exact image_eq_zero_of_notMem_tsupport (fun h => hq (hsub h))
  exact ⟨contDiff_infty.mp hs, (ha s).2.1.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (ha s).2.2⟩

private def readScale (c : Constants) (j : ModeIndex) : ℝ :=
  if j.degree < 2 then 0 else
    match j.type with
    | .scalar => 1
    | .odd => Real.sqrt (angular j * (angular j - 2))
    | .polar => polarA c (angular j)

private theorem faceAngularRead_eq (D : Diamond e b z) {I : Set ℝ} {O : Disk}
    {a : Species → Function4} (ha : supportedPotential I O a) (j : ModeIndex) :
    angularRead modes D a j = fun t => readScale c j * potentialMode modes (readPotential D a) j t := by
  funext t
  rw [angularRead_eq_mul]
  by_cases hj : j.degree < 2
  · simp [readScale, angularMultiplier, hj]
  let n := angular j
  let r := Function.invFunOn D.affine (Icc 0 D.rim) t
  have hjr : (2 : ℝ) ≤ j.degree := by exact_mod_cast Nat.le_of_not_gt hj
  have hn : 0 ≤ n * (n - 2) := by
    have h : 2 ≤ n := by
      dsimp [n, angular]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ j.degree by positivity) (sub_nonneg.mpr hjr)]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr h)
  have hs : ContDiff ℝ ∞ (fun y => a j.type (t,y)) :=
    (contDiff_infty.mpr (ha j.type).1).comp (contDiff_const.prodMk contDiff_id)
  change potentialMode modes a j t * angularMultiplier D j t =
    readScale c j * solidCoefficient (applyAngularPoly (readPoly D r j.type)
      (fun y => a j.type (t,y))) ⟨j.degree,j.component⟩
  rw [applyAngularPoly_coefficient _ hs]
  change _ = readScale c j * ((readPoly D r j.type).eval n * potentialMode modes a j t)
  cases ht : j.type <;>
    simp only [readScale, angularMultiplier, hj, ite_false, ht, readPoly, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, angularFactorPoly, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_C, polarDetPoly_eval D r n hn] <;> ring


private def timeDifferentiate (a : Species → Function4) (s : Species) (p : Four) : ℝ :=
  fderiv ℝ (a s) p (1,0)

private theorem faceTimeDeriv_eq_fderiv {f : Function4} (hf : Differentiable ℝ f)
    (t : ℝ) (y : Space3) :
    deriv (fun u => f (u,y)) t = fderiv ℝ f (t,y) (1,0) := by
  have hA : HasFDerivAt (fun u : ℝ => (u,y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space3)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
  have hB := (hf (t,y)).hasFDerivAt.comp t hA
  have he := congrArg (fun l : ℝ →L[ℝ] ℝ => l 1) hB.fderiv
  simpa only [fderiv_apply_one_eq_deriv, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he

private theorem timeDifferentiate_supported {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) : supportedPotential I O (timeDifferentiate a) := by
  intro s
  have h := (contDiff_infty_iff_fderiv.mp (contDiff_infty.mpr (ha s).1)).2
  exact ⟨contDiff_infty.mp (h.clm_apply contDiff_const), (ha s).2.1.fderiv_apply ℝ (1,0),
    (tsupport_fderiv_apply_subset ℝ (1,0)).trans (ha s).2.2⟩

private theorem potentialMode_deriv {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) :
    deriv (potentialMode modes a j) = potentialMode modes (timeDifferentiate a) j := by
  funext t
  rw [(potentialMode_hasDerivAt ha j t).deriv]
  simp_rw [faceTimeDeriv_eq_fderiv ((ha j.type).1 1 |>.differentiable (by decide))]
  rfl

private theorem potentialMode_smooth {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) (n : ℕ) :
    ContDiff ℝ n (potentialMode modes a j) := by
  induction n generalizing a with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      (show Continuous (potentialMode modes a j) from
        continuous_iff_continuousAt.mpr fun t => (potentialMode_hasDerivAt ha j t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, potentialMode_deriv ha]
    exact ⟨fun t => (potentialMode_hasDerivAt ha j t).differentiableAt, by simp,
      ih (timeDifferentiate_supported ha)⟩

private theorem iteratedDeriv_potentialMode {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) (n : ℕ) :
    iteratedDeriv n (potentialMode modes a j) = potentialMode modes ((timeDifferentiate^[n]) a) j := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', potentialMode_deriv ha, ih (timeDifferentiate_supported ha),
      Function.iterate_succ_apply]

private theorem timeIterate_supported {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (n : ℕ) :
    supportedPotential I O ((timeDifferentiate^[n]) a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact timeDifferentiate_supported ih

private theorem potentialMode_eq_zero_of_off {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (j : ModeIndex) {t : ℝ} (ht : t ∉ I) :
    potentialMode modes a j t = 0 := by
  have h (y : Space3) : a j.type (t,y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht ((ha j.type).2.2 h).1)
  simp [potentialMode, readScalar, h]

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem solidCoefficient_norm_le {f : Function3} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n : Angle, ‖f n.val‖ ≤ M) (i : SolidHarmonicIndex) :
    ‖solidCoefficient f i‖ ≤
      ‖(ContinuousMap.toLp 2 solid ℝ : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid)‖ * M := by
  let A : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  let F : C(Angle, ℝ) := ⟨fun n => f n.val, hf.comp continuous_subtype_val⟩
  let B := solidHarmonicHilbertBasis
  have he : B.repr (A F) i = solidCoefficient f i := by
    rw [HilbertBasis.repr_apply_apply, real_inner_comm]
    change ⟪A F, solidHarmonicHilbertBasis i⟫_ℝ = _
    rw [solidHarmonicHilbertBasis_apply]
    exact solid_inner_toLp _ _
  rw [← he]
  calc
    ‖B.repr (A F) i‖ ≤ ‖B.repr (A F)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ = ‖A F‖ := B.repr.norm_map _
    _ ≤ ‖A‖ * M := (A.le_opNorm F).trans
      (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hM).mpr hbound) (norm_nonneg _))

private theorem potentialMode_decay {I : Set ℝ} {O : Disk} {a : Species → Function4}
    (ha : supportedPotential I O a) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j t, ‖potentialMode modes a j t‖ ≤ M / ((j.degree : ℝ) + 1)^k := by
  let P : Polynomial ℝ := (1 + Polynomial.X)^k
  let op (s : Species) (p : Four) := applyAngularPoly P (fun y => a s (p.1,y)) p.2
  have hop (s : Species) : ContDiff ℝ ∞ (op s) := by
    apply contDiffOn_univ.mp
    rw [← univ_prod_univ]
    exact jointAngularPoly_smoothOn (coefficientsSmoothOn.const P univ)
      (N := P.natDegree + 1) (fun _ => Nat.lt_succ_self _) (contDiff_infty.mpr (ha s).1)
  have hcomp (s : Species) : HasCompactSupport (op s) :=
    (ha s).2.1.of_isClosed_subset (isClosed_tsupport _) (jointAngularPoly_tsupport (fun _ => P) (a s))
  have hbound (s : Species) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖op s p‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hop s).continuous.norm.bddAbove_range_of_hasCompactSupport
      ((hcomp s).comp_left norm_zero)
    exact ⟨max C 0, le_max_right _ _, fun p => (hC (mem_range_self p)).trans (le_max_left _ _)⟩
  choose C hC hbound using hbound
  let L := C .scalar + C .odd + C .polar
  have hL : 0 ≤ L := add_nonneg (add_nonneg (hC _) (hC _)) (hC _)
  have hLC (s : Species) : C s ≤ L := by
    cases s <;> dsimp [L] <;> linarith [hC .scalar, hC .odd, hC .polar]
  let A : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  refine ⟨‖A‖ * L, mul_nonneg (norm_nonneg A) hL, fun j t => ?_⟩
  let i : SolidHarmonicIndex := ⟨j.degree,j.component⟩
  have hs : ContDiff ℝ ∞ (fun y => a j.type (t,y)) :=
    (contDiff_infty.mpr (ha j.type).1).comp (contDiff_const.prodMk contDiff_id)
  have hh := solidCoefficient_norm_le (i := i)
    ((applyAngularPoly_smooth P hs).continuous) hL (fun n => (hbound j.type (t,n.val)).trans (hLC _))
  rw [applyAngularPoly_coefficient P hs] at hh
  change ‖P.eval (angular j) * potentialMode modes a j t‖ ≤ ‖A‖ * L at hh
  have hn : 1 ≤ (j.degree : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have heigen : (j.degree : ℝ)+1 ≤ 1 + angular j := by
    simp only [angular]
    nlinarith [sq_nonneg (j.degree : ℝ)]
  have hP : ((j.degree : ℝ) + 1)^k ≤ P.eval (angular j) := by
    simp only [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    exact pow_le_pow_left₀ (by linarith) heigen k
  rw [norm_mul, Real.norm_of_nonneg ((pow_nonneg (by linarith) _).trans hP)] at hh
  apply (le_div_iff₀ (pow_pos (by linarith) k)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans hh

private theorem readScale_bound (c : Constants) (j : ModeIndex) :
    ‖readScale c j‖ ≤ (1 + Real.sqrt c.gamma⁻¹) * ((j.degree : ℝ) + 1)^2 := by
  let n := angular j
  let w := ((j.degree : ℝ)+1)^2
  have hn : 0 ≤ n := by dsimp [n,angular]; positivity
  have hnw : n ≤ w := by dsimp [n,angular,w]; nlinarith [show (0 : ℝ) ≤ j.degree by positivity]
  have hww : 1 ≤ w := by dsimp [w]; nlinarith [show (0 : ℝ) ≤ j.degree by positivity]
  have hodd : Real.sqrt (n*(n-2)) ≤ w := by
    have h := Real.sqrt_le_sqrt (show n*(n-2) ≤ n^2 by nlinarith)
    exact (by simpa only [Real.sqrt_sq hn] using h : Real.sqrt (n*(n-2)) ≤ n).trans hnw
  unfold readScale
  split_ifs with hj
  · rw [norm_zero]; positivity
  cases j.type
  · change ‖(1 : ℝ)‖ ≤ (1 + Real.sqrt c.gamma⁻¹) * w
    rw [norm_one]
    exact hww.trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.sqrt_nonneg c.gamma⁻¹]))
  · change ‖Real.sqrt (n*(n-2))‖ ≤ (1 + Real.sqrt c.gamma⁻¹) * w
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hodd.trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.sqrt_nonneg c.gamma⁻¹]))
  · change ‖Real.sqrt (n*(n-2)/c.gamma)‖ ≤ (1 + Real.sqrt c.gamma⁻¹) * w
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv,
      Real.sqrt_mul' _ (inv_nonneg.mpr (QG.Geometry.gamma_pos c).le)]
    exact (mul_le_mul_of_nonneg_right hodd (Real.sqrt_nonneg _)).trans (by
      rw [add_mul, one_mul, mul_comm (Real.sqrt c.gamma⁻¹) w]
      exact le_add_of_nonneg_left (by positivity))

/-- Each actual read is smooth, stays supported in the affine patch, and
all radial derivatives decay uniformly faster than any inverse degree power. -/
theorem faceAngularRead_radialBounds (D : Diamond e b z) {I : Set ℝ} {O : Disk}
    {a : Species → Function4} (hI : closure I ⊆ Ioo 0 D.B) (ha : supportedPotential I O a) :
    let F := angularRead modes D a
    (∀ j (n : ℕ), ContDiff ℝ n (F j)) ∧
    (∀ j n t, t ∉ I → iteratedDeriv n (F j) t = 0) ∧
    (∀ n k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j t,
      ‖iteratedDeriv n (F j) t‖ ≤ M / ((j.degree : ℝ) + 1)^k) := by
  let a' := readPotential D a
  have ha' : supportedPotential I O a' := readPotential_supported D hI ha
  have hF (j : ModeIndex) (n : ℕ) :
      iteratedDeriv n (angularRead modes D a j) =
        fun t => readScale c j * potentialMode modes ((timeDifferentiate^[n]) a') j t := by
    rw [faceAngularRead_eq D ha]
    funext t
    change iteratedDeriv n (fun u => readScale c j * potentialMode modes a' j u) t = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_potentialMode ha']
  refine ⟨?_, ?_, ?_⟩
  · intro j n
    rw [faceAngularRead_eq D ha]
    exact contDiff_const.mul (potentialMode_smooth ha' j n)
  · intro j n t ht
    simp only [hF j n, potentialMode_eq_zero_of_off (timeIterate_supported ha' n) j ht, mul_zero]
  · intro n k
    obtain ⟨M,hM,h⟩ := potentialMode_decay (timeIterate_supported ha' n) (k+2)
    let C := 1 + Real.sqrt c.gamma⁻¹
    refine ⟨C*M, by positivity, fun j t => ?_⟩
    rw [hF j n, norm_mul]
    have hpos : 0 < (j.degree : ℝ)+1 := by positivity
    calc
      _ ≤ (C * ((j.degree : ℝ)+1)^2) * (M / ((j.degree : ℝ)+1)^(k+2)) :=
        mul_le_mul (readScale_bound c j) (h j t) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp

end QG.Scalar.Laboratory
