import QG.Scalar.Scattering.Collision.Generators.OrdinaryJetBound
import QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth
import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Polynomial bounds for Cartesian first jets of ordinary trees away from leg and transfer zeros. -/

noncomputable section
open Set MvPolynomial
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel
open private ClearedTreeVariable clearedTreePolynomial assignClearedTree eval_clearedTreePolynomial
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryJetBound
open private contDiffAt_matrix_iff contDiffAt_minkowski from QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth

section JetBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def LateTreeBound (admissible : ℝ → X → Prop) (f : ℝ → X → ℂ) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, admissible δ z →
    ContDiffAt ℝ 1 (f δ) z ∧ ‖f δ z‖ ≤ C/δ^b ∧ ‖fderiv ℝ (f δ) z‖ ≤ C/δ^b

private theorem lateTree_enlarge {δ C : ℝ} {a b : ℕ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (hab : a ≤ b) : C/δ^a ≤ C/δ^b :=
  div_le_div_of_nonneg_left hC (pow_pos hδ.1 _) (pow_le_pow_of_le_one hδ.1.le hδ.2 hab)

private theorem lateTree_constant {S : ℝ → X → Prop} {u : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ δ ∈ Ioc (0 : ℝ) 1, ‖u δ‖ ≤ C) :
    LateTreeBound S (fun δ _ => u δ) := by
  refine ⟨0, C, hC, fun δ hδ z _ => ⟨contDiffAt_const, ?_, ?_⟩⟩
  · simpa only [pow_zero, div_one] using hu δ hδ
  · simpa only [pow_zero, div_one, fderiv_fun_const, Pi.zero_apply, norm_zero] using hC

private theorem lateTree_add {S : ℝ → X → Prop} {f g : ℝ → X → ℂ}
    (hf : LateTreeBound S f) (hg : LateTreeBound S g) :
    LateTreeBound S (fun δ z => f δ z + g δ z) := by
  obtain ⟨a, A, hA, hf⟩ := hf
  obtain ⟨b, B, hB, hg⟩ := hg
  refine ⟨max a b, A+B, add_nonneg hA hB, fun δ hδ z hz => ?_⟩
  obtain ⟨hsf, hvf, hdf⟩ := hf δ hδ z hz
  obtain ⟨hsg, hvg, hdg⟩ := hg δ hδ z hz
  have h₁ := lateTree_enlarge hδ hA (le_max_left a b)
  have h₂ := lateTree_enlarge hδ hB (le_max_right a b)
  refine ⟨hsf.add hsg, ?_, ?_⟩
  · rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add (hvf.trans h₁) (hvg.trans h₂))
  · rw [fderiv_fun_add (hsf.differentiableAt (by norm_num)) (hsg.differentiableAt (by norm_num)), add_div]
    exact (norm_add_le _ _).trans (add_le_add (hdf.trans h₁) (hdg.trans h₂))

private theorem lateTree_mul {S : ℝ → X → Prop} {f g : ℝ → X → ℂ}
    (hf : LateTreeBound S f) (hg : LateTreeBound S g) :
    LateTreeBound S (fun δ z => f δ z * g δ z) := by
  obtain ⟨a, A, hA, hf⟩ := hf
  obtain ⟨b, B, hB, hg⟩ := hg
  refine ⟨a+b, A*B+A*B, by positivity, fun δ hδ z hz => ?_⟩
  obtain ⟨hsf, hvf, hdf⟩ := hf δ hδ z hz
  obtain ⟨hsg, hvg, hdg⟩ := hg δ hδ z hz
  have hp : A/δ^a * (B/δ^b) = A*B/δ^(a+b) := by rw [div_mul_div_comm, pow_add]
  have hAB : 0 ≤ A*B/δ^(a+b) := by positivity [hδ.1]
  refine ⟨hsf.mul hsg, ?_, ?_⟩
  · rw [norm_mul, add_div]
    exact ((mul_le_mul hvf hvg (norm_nonneg _) (by positivity [hδ.1])).trans_eq hp).trans
      (le_add_of_nonneg_right hAB)
  · rw [fderiv_fun_mul (hsf.differentiableAt (by norm_num)) (hsg.differentiableAt (by norm_num)), add_div]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    apply add_le_add
    · exact (mul_le_mul hvf hdg (norm_nonneg _) (by positivity [hδ.1])).trans_eq hp
    · rw [mul_comm]
      exact (mul_le_mul hdf hvg (norm_nonneg _) (by positivity [hδ.1])).trans_eq hp

private theorem lateTree_polynomial {ι : Type*} {S : ℝ → X → Prop}
    (v : ι → ℝ → X → ℂ) (hv : ∀ i, LateTreeBound S (v i)) (P : MvPolynomial ι ℂ) :
    LateTreeBound S (fun δ z => eval (fun i => v i δ z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using
      lateTree_constant (S := S) (u := fun _ => a) (norm_nonneg a) (fun _ _ => le_rfl)
  | add p q hp hq =>
    simpa only [map_add] using lateTree_add hp hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using lateTree_mul hp (hv i)

end JetBounds

section AnalyticBounds

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem lateTree_comp_bound {f : Y → Z} {g : X → Y} {x : X} {C : ℝ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (hC : ‖fderiv ℝ f (g x)‖ ≤ C) (hg₁ : ‖fderiv ℝ g x‖ ≤ 1) :
    ‖fderiv ℝ (fun z => f (g z)) x‖ ≤ C := by
  change ‖fderiv ℝ (f ∘ g) x‖ ≤ C
  rw [(hf.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hg₁).trans hC)

private theorem lateTree_compact_jet {S U : Set X} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    {f : X → Y} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ S, ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    ((hf.continuousOn.prodMk (hf.continuousOn_fderiv_of_isOpen hU (by norm_num))).mono hSU)
  refine ⟨max 0 B, le_max_left _ _, fun x hx => ?_⟩
  have hb := (hB x hx).trans (le_max_right 0 B)
  exact ⟨(norm_fst_le (f x, fderiv ℝ f x)).trans hb, (norm_snd_le (f x, fderiv ℝ f x)).trans hb⟩

private theorem lateTree_homogeneous_jet {f : Space3 → ℂ}
    (hs : ∀ p ≠ 0, ContDiffAt ℝ 1 f p)
    (hh : ∀ a > (0 : ℝ), ∀ p, f (a • p) = f p) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p, δ ≤ ‖p‖ →
      ‖f p‖ ≤ C/δ ∧ ‖fderiv ℝ f p‖ ≤ C/δ := by
  have hSU : Metric.sphere (0 : Space3) 1 ⊆ {p | p ≠ 0} := by
    intro p hp
    have hn : ‖p‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_sphere (0 : Space3) 1)
    isOpen_ne hSU (fun p hp => (hs p hp).contDiffWithinAt)
  refine ⟨C, hC, fun δ hδ p hp => ?_⟩
  have hn : 0 < ‖p‖ := hδ.1.trans_le hp
  let a := ‖p‖⁻¹
  have ha : 0 < a := inv_pos.mpr hn
  have hnorm : ‖a • p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ hn.ne'
  have hb := h (a • p) (by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm)
  have hfun : (fun x => f (a • x)) = f := funext (hh a ha)
  have he : fderiv ℝ f p = a • fderiv ℝ f (a • p) := calc
    _ = fderiv ℝ (fun x => f (a • x)) p := congrArg (fun g => fderiv ℝ g p) hfun.symm
    _ = _ := fderiv_comp_smul a
  refine ⟨?_, ?_⟩
  · rw [← hh a ha p]
    exact hb.1.trans ((le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right hC hδ.2))
  · rw [he, norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hb.2 ha.le).trans
      ((by rw [mul_comm, ← div_eq_mul_inv] : a*C = C/‖p‖).le.trans
        (div_le_div_of_nonneg_left hC hδ.1 hp))

end AnalyticBounds

private abbrev TreePoint (r s : ℕ) := Shell r × Shell s

private structure LateTreeDomain {r s : ℕ} (δ : ℝ) (z : TreePoint r s) : Prop where
  incomingBound : ‖z.1‖ ≤ 1
  outgoingBound : ‖z.2‖ ≤ 1
  incomingFloor : ∀ a, δ ≤ ‖z.1 a‖
  outgoingFloor : ∀ a, δ ≤ ‖z.2 a‖
  transferFloor : ∀ A ∈ internal (PairIndex r s), δ ≤ |squareMass (signedLegs z.1 z.2) A|

private def lateTreeLeg {r s : ℕ} (a : PairIndex r s) (z : TreePoint r s) : Space3 :=
  Sum.elim z.1 z.2 a

private def lateTreeSigned {r s : ℕ} (z : TreePoint r s) : PairIndex r s → Four :=
  signedLegs z.1 z.2

private theorem lateTree_leg_smooth {r s : ℕ} (a : PairIndex r s) :
    ContDiff ℝ 1 (lateTreeLeg a) := by
  cases a with
  | inl a =>
    exact contDiff_pi.mp (contDiff_fst (E := Shell r) (F := Shell s)) a
  | inr a =>
    exact contDiff_pi.mp (contDiff_snd (E := Shell r) (F := Shell s)) a

private theorem lateTree_leg_norm_sub {r s : ℕ} (a : PairIndex r s) (x y : TreePoint r s) :
    ‖lateTreeLeg a x - lateTreeLeg a y‖ ≤ ‖x-y‖ := by
  cases a with
  | inl a => exact (norm_le_pi_norm (x.1-y.1) a).trans (norm_fst_le (x-y))
  | inr a => exact (norm_le_pi_norm (x.2-y.2) a).trans (norm_snd_le (x-y))

private theorem lateTree_leg_lipschitz {r s : ℕ} (a : PairIndex r s) :
    LipschitzWith 1 (lateTreeLeg a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using lateTree_leg_norm_sub a x y

private theorem lateTree_leg_floor {r s : ℕ} {δ : ℝ} {z : TreePoint r s}
    (hz : LateTreeDomain δ z) (a : PairIndex r s) : δ ≤ ‖lateTreeLeg a z‖ := by
  cases a with
  | inl a => exact hz.incomingFloor a
  | inr a => exact hz.outgoingFloor a

private theorem lateTree_signed_smooth {r s : ℕ} {δ : ℝ} {z : TreePoint r s}
    (hδ : 0 < δ) (hz : LateTreeDomain δ z) : ContDiffAt ℝ 1 lateTreeSigned z :=
  (smooth_signedLegs z
    (fun a => norm_pos_iff.mp (hδ.trans_le (hz.incomingFloor a)))
    (fun a => norm_pos_iff.mp (hδ.trans_le (hz.outgoingFloor a)))).of_le (by simp)

private theorem lateTree_signed_unit {r s : ℕ} {δ : ℝ} {z : TreePoint r s}
    (hz : LateTreeDomain δ z) : ‖lateTreeSigned z‖ ≤ 1 := by
  have hnull (p : Space3) : ‖nullVec p‖ = ‖p‖ := by
    rw [nullVec, Prod.norm_def, Real.norm_of_nonneg (norm_nonneg p), max_self]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  rintro (a | a)
  · change ‖nullVec (z.1 a)‖ ≤ 1
    rw [hnull]
    exact (norm_le_pi_norm z.1 a).trans hz.incomingBound
  · change ‖-nullVec (z.2 a)‖ ≤ 1
    rw [norm_neg, hnull]
    exact (norm_le_pi_norm z.2 a).trans hz.outgoingBound

private theorem lateTree_signed_lipschitz (r s : ℕ) :
    LipschitzWith 1 (lateTreeSigned (r:=r) (s:=s)) := by
  have hnull (p q : Space3) : ‖nullVec p - nullVec q‖ ≤ ‖p-q‖ := by
    rw [nullVec, nullVec, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (abs_norm_sub_norm_le _ _) le_rfl
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (a | a)
  · change ‖nullVec (x.1 a) - nullVec (y.1 a)‖ ≤ ‖x-y‖
    exact (hnull _ _).trans (lateTree_leg_norm_sub (.inl a) x y)
  · change ‖-nullVec (x.2 a) - -nullVec (y.2 a)‖ ≤ ‖x-y‖
    rw [show -nullVec (x.2 a) - -nullVec (y.2 a) = -(nullVec (x.2 a)-nullVec (y.2 a)) by abel,
      norm_neg]
    exact (hnull _ _).trans (lateTree_leg_norm_sub (.inr a) x y)

private theorem lateTree_signed_fderiv {r s : ℕ} (z : TreePoint r s) :
    ‖fderiv ℝ lateTreeSigned z‖ ≤ 1 := by
  simpa only [NNReal.coe_one] using
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lateTree_signed_lipschitz r s)

private theorem lateTree_momentum_smooth {ι : Type} [Fintype ι] (A : Finset ι) (i : Index) :
    ContDiff ℝ 1 (fun k : ι → Four => derivativeMultiplier k A i) := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  have hsum : ContDiffAt ℝ ∞ (fun q : ι → Four => ∑ a ∈ A, q a) k :=
    ContDiffAt.sum (fun a _ => contDiffAt_pi.mp contDiffAt_id a)
  have hm : ContDiffAt ℝ ∞ (fun q => minkowski (∑ a ∈ A, q a) (unit4 i)) k :=
    contDiffAt_minkowski hsum contDiffAt_const
  have h := Complex.ofRealCLM.contDiff.contDiffAt.fun_comp k hm
  exact (contDiffAt_const.mul h).of_le (by simp)

private theorem lateTree_momentum_bound {r s : ℕ} (A : Finset (PairIndex r s)) (i : Index) :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s))
      (fun _ z => derivativeMultiplier (lateTreeSigned z) A i) := by
  let f (k : PairIndex r s → Four) := derivativeMultiplier k A i
  have hf : ContDiff ℝ 1 f := lateTree_momentum_smooth A i
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : PairIndex r s → Four) 1)
    isOpen_univ (subset_univ _) hf.contDiffOn
  refine ⟨0, C, hC, fun δ hδ z hz => ?_⟩
  have hk := lateTree_signed_smooth hδ.1 hz
  have hval := h (lateTreeSigned z)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using lateTree_signed_unit hz)
  change ContDiffAt ℝ 1 (fun z => f (lateTreeSigned z)) z ∧
    ‖f (lateTreeSigned z)‖ ≤ C/δ^0 ∧ ‖fderiv ℝ (fun z => f (lateTreeSigned z)) z‖ ≤ C/δ^0
  rw [pow_zero, div_one]
  exact ⟨hf.contDiffAt.fun_comp z hk, hval.1,
    lateTree_comp_bound (f:=f) (g:=lateTreeSigned) (hf.differentiable (by norm_num) _) (hk.differentiableAt (by norm_num))
      hval.2 (lateTree_signed_fderiv z)⟩

private theorem lateTree_mode_bound {r s : ℕ} (a : PairIndex r s) {f : Space3 → ℂ}
    (hs : ∀ p ≠ 0, ContDiffAt ℝ 1 f p)
    (hh : ∀ t > (0 : ℝ), ∀ p, f (t • p) = f p) :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s)) (fun _ z => f (lateTreeLeg a z)) := by
  obtain ⟨C, hC, h⟩ := lateTree_homogeneous_jet hs hh
  refine ⟨1, C, hC, fun δ hδ z hz => ?_⟩
  have hfloor := lateTree_leg_floor hz a
  have hf := hs _ (norm_pos_iff.mp (hδ.1.trans_le hfloor))
  have hg := (lateTree_leg_smooth a).contDiffAt (x:=z)
  have hLip : ‖fderiv ℝ (lateTreeLeg a) z‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using
      norm_fderiv_le_of_lipschitz ℝ (x₀:=z) (lateTree_leg_lipschitz a)
  simpa only [pow_one] using
    And.intro (hf.fun_comp z hg) (And.intro (h δ hδ _ hfloor).1
      (lateTree_comp_bound (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
        (h δ hδ _ hfloor).2 hLip))

private theorem lateTree_inv_bound {r s : ℕ} (A : Finset (PairIndex r s))
    (hA : A ∈ internal (PairIndex r s)) :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s))
      (fun _ z => (((squareMass (lateTreeSigned z) A)⁻¹ : ℝ) : ℂ)) := by
  let f (k : PairIndex r s → Four) := squareMass k A
  let g (z : TreePoint r s) := f (lateTreeSigned z)
  have hf : ContDiff ℝ 1 f := (smooth_squareMass A).of_le (by simp)
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : PairIndex r s → Four) 1)
    isOpen_univ (subset_univ _) hf.contDiffOn
  refine ⟨2, max C 1, zero_le_one.trans (le_max_right _ _), fun δ hδ z hz => ?_⟩
  have hk := lateTree_signed_smooth hδ.1 hz
  have hgs : ContDiffAt ℝ 1 g z := hf.contDiffAt.comp z hk
  have hgd := hgs.differentiableAt (by norm_num)
  have hgC : ‖fderiv ℝ g z‖ ≤ C :=
    lateTree_comp_bound (hf.differentiable (by norm_num) _) (hk.differentiableAt (by norm_num))
      (h _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using lateTree_signed_unit hz)).2
      (lateTree_signed_fderiv z)
  have hfloor : δ ≤ |g z| := hz.transferFloor A hA
  have hpos := hδ.1.trans_le hfloor
  have hne : g z ≠ 0 := abs_pos.mp hpos
  let u (x : TreePoint r s) := (g x)⁻¹
  have hus : ContDiffAt ℝ 1 u z := hgs.inv hne
  have hInv : ‖fderiv ℝ (fun x : ℝ => x⁻¹) (g z)‖ ≤ (δ^2)⁻¹ := by
    rw [fderiv_inv, ContinuousLinearMap.norm_toSpanSingleton, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow]
    exact inv_anti₀ (pow_pos hδ.1 _) (pow_le_pow_left₀ hδ.1.le hfloor _)
  have hu : ‖fderiv ℝ u z‖ ≤ C/δ^2 := by
    change ‖fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ g) z‖ ≤ _
    rw [((hasFDerivAt_inv hne).comp z hgd.hasFDerivAt).fderiv, div_eq_inv_mul]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_mul (by rwa [← fderiv_inv]) hgC (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
  change ContDiffAt ℝ 1 (Complex.ofRealCLM ∘ u) z ∧
    ‖(u z : ℂ)‖ ≤ _ ∧ ‖fderiv ℝ (Complex.ofRealCLM ∘ u) z‖ ≤ _
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp z hus, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, show u z = (g z)⁻¹ from rfl, abs_inv]
    calc
      _ ≤ 1/δ^1 := by simpa only [one_div, pow_one] using inv_anti₀ hδ.1 hfloor
      _ ≤ 1/δ^2 := lateTree_enlarge hδ zero_le_one (by decide)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right C 1) (sq_nonneg δ)
  · rw [(Complex.ofRealCLM.hasFDerivAt.comp z (hus.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact hu.trans (div_le_div_of_nonneg_right (le_max_left C 1) (sq_nonneg δ))

private def lateTreeMode {r s : ℕ} (i : Spins r) (j : Spins s) (z : TreePoint r s)
    (a : PairIndex r s) : Mode :=
  basisMode (lateTreeLeg a z) (Sum.elim i j a)

private theorem lateTree_scale_bound {r s : ℕ} :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s)) (fun δ _ => (δ : ℂ)) :=
  lateTree_constant zero_le_one fun δ hδ => by
    rw [Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
    exact hδ.2

private theorem lateTree_assignment_bound {r s : ℕ} (i : Spins r) (j : Spins s)
    (ξ : ClearedTreeVariable (PairIndex r s)) :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s))
      (fun δ z => assignClearedTree (lateTreeSigned z) (lateTreeMode i j z) δ ξ) := by
  cases ξ with
  | scale => exact lateTree_scale_bound
  | momentum A b => exact lateTree_momentum_bound A b
  | propagator A =>
    by_cases hA : A ∈ internal (PairIndex r s)
    · simpa only [assignClearedTree, ite_eq_left hA, Complex.ofReal_mul] using
        lateTree_mul lateTree_scale_bound (lateTree_inv_bound A hA)
    · simpa only [assignClearedTree, ite_eq_right hA] using
        lateTree_constant (S := LateTreeDomain (r:=r) (s:=s)) (u := fun _ => 0)
          (C := 0) le_rfl (fun _ _ => by simp)
  | tensor a b d =>
    refine lateTree_mul lateTree_scale_bound (lateTree_mode_bound a
      (f:=fun k => (basisMode k (Sum.elim i j a)).1 b d) ?_ ?_)
    · intro k hk
      exact (contDiffAt_matrix_iff.mp (smooth_basisMode hk (Sum.elim i j a)).fst b d).of_le (by simp)
    · intro t ht k
      rw [basisMode_dilate t ht]
  | scalar a =>
    refine lateTree_mul lateTree_scale_bound (lateTree_mode_bound a
      (f:=fun k => (basisMode k (Sum.elim i j a)).2) ?_ ?_)
    · intro k hk
      exact (smooth_basisMode hk (Sum.elim i j a)).snd.of_le (by simp)
    · intro t ht k
      rw [basisMode_dilate t ht]

private theorem lateTree_entry_bound (c : Constants) {r s : ℕ} (i : Spins r) (j : Spins s) :
    LateTreeBound (LateTreeDomain (r:=r) (s:=s)) (fun _ z => treeEntry c z.1 z.2 i j) := by
  let N := (Fintype.card (PairIndex r s) - 3 + 1) * Fintype.card (PairIndex r s)
  let v (ξ : ClearedTreeVariable (PairIndex r s)) (δ : ℝ) (z : TreePoint r s) :=
    assignClearedTree (lateTreeSigned z) (lateTreeMode i j z) δ ξ
  have hu : LateTreeBound (LateTreeDomain (r:=r) (s:=s)) (fun δ _ => ((δ : ℂ)^N)⁻¹) := by
    refine ⟨N, 1, zero_le_one, fun δ hδ z _ => ⟨contDiffAt_const, ?_, ?_⟩⟩
    · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.1.le, one_div]
    · rw [fderiv_const_apply, norm_zero]
      exact div_nonneg zero_le_one (pow_nonneg hδ.1.le _)
  obtain ⟨b, C, hC, h⟩ := lateTree_mul hu
    (lateTree_polynomial v (lateTree_assignment_bound i j) (clearedTreePolynomial (PairIndex r s) c))
  refine ⟨b, C, hC, fun δ hδ z hz => ?_⟩
  have he : (fun y => ((δ : ℂ)^N)⁻¹ *
      eval (fun ξ => v ξ δ y) (clearedTreePolynomial (PairIndex r s) c)) =
      fun y => treeEntry c y.1 y.2 i j := by
    funext y
    change ((δ : ℂ)^N)⁻¹ *
      eval (assignClearedTree (lateTreeSigned y) (lateTreeMode i j y) δ)
        (clearedTreePolynomial (PairIndex r s) c) = _
    rw [eval_clearedTreePolynomial,
      inv_mul_cancel_left₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hδ.1.ne'))]
    unfold treeEntry lateTreeSigned
    congr 1
    funext a
    cases a <;> rfl
  simpa only [he, congrFun he z] using h δ hδ z hz

/-- One polynomial in the reciprocal floor controls the value and the Cartesian
first derivative of every spin entry at a fixed pair of arities. -/
theorem late_tree_jet (c : Constants) (r s : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (p : Shell r) (q : Shell s),
      ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → (∀ a, δ ≤ ‖p a‖) → (∀ a, δ ≤ ‖q a‖) →
      (∀ A ∈ internal (PairIndex r s), δ ≤ |squareMass (signedLegs p q) A|) →
      ∀ i j, let f := fun z : Shell r × Shell s => treeEntry c z.1 z.2 i j
        ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  classical
  have h (ij : Spins r × Spins s) := lateTree_entry_bound c ij.1 ij.2
  simp only [LateTreeBound] at h
  choose b C hC h using h
  let N := ∑ ij, b ij
  let K := ∑ ij, C ij
  have hK : 0 ≤ K := Finset.sum_nonneg fun ij _ => hC ij
  refine ⟨N, K, hK, fun δ hδ p q hp hq hpf hqf hd i j => ?_⟩
  obtain ⟨hs, hv, hf⟩ := h (i,j) δ hδ (p,q) ⟨hp,hq,hpf,hqf,hd⟩
  have hb : b (i,j) ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hCK : C (i,j) ≤ K := Finset.single_le_sum (fun ij _ => hC ij) (Finset.mem_univ _)
  have hle : C (i,j)/δ^(b (i,j)) ≤ K/δ^N :=
    (lateTree_enlarge hδ (hC (i,j)) hb).trans
      (div_le_div_of_nonneg_right hCK (pow_nonneg hδ.1.le _))
  exact ⟨hs, hv.trans hle, hf.trans hle⟩

end QG.Scalar.Scattering
