import QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Cartesian first jets for the physical ordinary collision block. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private LateTreeBound lateTree_add lateTree_mul lateTree_constant lateTree_enlarge
  lateTree_comp_bound lateTree_compact_jet TreePoint LateTreeDomain lateTreeSigned
  lateTree_signed_smooth lateTree_signed_fderiv lateTree_signed_unit
  lateTree_signed_lipschitz from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

section RealBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def LateOrdinaryRealBound (S : ℝ → X → Prop) (f : X → ℝ) : Prop :=
  ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, S δ z →
    ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ C/δ^b ∧ ‖fderiv ℝ f z‖ ≤ C/δ^b

private theorem lateOrdinary_ofReal_fderiv_norm {f : X → ℝ} {z : X}
    (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun y => (f y : ℂ)) z‖ = ‖fderiv ℝ f z‖ := by
  have h : fderiv ℝ (fun y => (f y : ℂ)) z =
      Complex.ofRealCLM.comp (fderiv ℝ f z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [h]
  exact Complex.ofRealLI.norm_toContinuousLinearMap_comp

private theorem lateOrdinary_ofReal_bound {S : ℝ → X → Prop} {f : X → ℝ} :
    LateTreeBound S (fun _ y => (f y : ℂ)) ↔ LateOrdinaryRealBound S f := by
  constructor
  · rintro ⟨b, C, hC, h⟩
    refine ⟨b, C, hC, fun δ hδ z hz => ?_⟩
    obtain ⟨hs, hv, hd⟩ := h δ hδ z hz
    have hSmooth : ContDiffAt ℝ 1 f z := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.contDiff.contDiffAt.fun_comp z hs
    exact ⟨hSmooth, by simpa only [Complex.norm_real] using hv,
      (lateOrdinary_ofReal_fderiv_norm (hSmooth.differentiableAt (by norm_num))).symm.le.trans hd⟩
  · rintro ⟨b, C, hC, h⟩
    refine ⟨b, C, hC, fun δ hδ z hz => ?_⟩
    obtain ⟨hs, hv, hd⟩ := h δ hδ z hz
    exact ⟨Complex.ofRealCLM.contDiff.contDiffAt.fun_comp z hs,
      by simpa only [Complex.norm_real] using hv,
      (lateOrdinary_ofReal_fderiv_norm (hs.differentiableAt (by norm_num))).le.trans hd⟩

private theorem lateOrdinary_real_const {S : ℝ → X → Prop} (a : ℝ) :
    LateOrdinaryRealBound S (fun _ => a) := lateOrdinary_ofReal_bound.mp
  (lateTree_constant (S:=S) (u:=fun _ => (a : ℂ)) (norm_nonneg _) fun _ _ => le_rfl)

private theorem lateOrdinary_real_add {S : ℝ → X → Prop} {f g : X → ℝ}
    (hf : LateOrdinaryRealBound S f) (hg : LateOrdinaryRealBound S g) :
    LateOrdinaryRealBound S (fun z => f z + g z) := by
  apply lateOrdinary_ofReal_bound.mp
  simpa only [Complex.ofReal_add] using
    lateTree_add (lateOrdinary_ofReal_bound.mpr hf) (lateOrdinary_ofReal_bound.mpr hg)

private theorem lateOrdinary_real_mul {S : ℝ → X → Prop} {f g : X → ℝ}
    (hf : LateOrdinaryRealBound S f) (hg : LateOrdinaryRealBound S g) :
    LateOrdinaryRealBound S (fun z => f z * g z) := by
  apply lateOrdinary_ofReal_bound.mp
  simpa only [Complex.ofReal_mul] using
    lateTree_mul (lateOrdinary_ofReal_bound.mpr hf) (lateOrdinary_ofReal_bound.mpr hg)

private theorem lateOrdinary_real_prod {ι : Type*} {S : ℝ → X → Prop} {f : ι → X → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, LateOrdinaryRealBound S (f i)) :
    LateOrdinaryRealBound S (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using lateOrdinary_real_const (S:=S) 1
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using lateOrdinary_real_mul (h a (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem lateOrdinary_real_congr {S : ℝ → X → Prop} {f g : X → ℝ}
    (hf : LateOrdinaryRealBound S f)
    (hfg : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, S δ z → f =ᶠ[𝓝 z] g) :
    LateOrdinaryRealBound S g := by
  obtain ⟨b, C, hC, hf⟩ := hf
  refine ⟨b, C, hC, fun δ hδ z hz => ?_⟩
  obtain ⟨hs, hv, hd⟩ := hf δ hδ z hz
  have he := hfg δ hδ z hz
  exact ⟨hs.congr_of_eventuallyEq he.symm, he.eq_of_nhds ▸ hv, (he.fderiv_eq (𝕜 := ℝ)) ▸ hd⟩

private theorem lateOrdinary_comp_norm {f : ℝ → ℝ} {g : X → ℝ} {z : X} {A B : ℝ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z)
    (hA : ‖fderiv ℝ f (g z)‖ ≤ A) (hB : ‖fderiv ℝ g z‖ ≤ B) :
    ‖fderiv ℝ (fun x => f (g x)) z‖ ≤ A*B := by
  change ‖fderiv ℝ (f ∘ g) z‖ ≤ A*B
  rw [(hf.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

private theorem lateOrdinary_inv {S : ℝ → X → Prop} {f : X → ℝ} (hf : LateOrdinaryRealBound S f)
    (hfloor : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, S δ z → δ ≤ |f z|) :
    LateOrdinaryRealBound S (fun z => (f z)⁻¹) := by
  obtain ⟨b, C, hC, hf⟩ := hf
  refine ⟨b+2, max 1 C, zero_le_one.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hs, _, hd⟩ := hf δ hδ z hz
  have h₁ := hfloor δ hδ z hz
  have hne : f z ≠ 0 := abs_pos.mp (hδ.1.trans_le h₁)
  have hInv : ‖fderiv ℝ (fun t : ℝ => t⁻¹) (f z)‖ ≤ 1/δ^2 := by
    rw [fderiv_inv, ContinuousLinearMap.norm_toSpanSingleton, norm_neg, Real.norm_eq_abs, abs_inv, abs_pow,
      one_div]
    exact inv_anti₀ (pow_pos hδ.1 _) (pow_le_pow_left₀ hδ.1.le h₁ _)
  refine ⟨hs.inv hne, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_inv]
    calc
      _ ≤ 1/δ^1 := by simpa only [one_div, pow_one] using inv_anti₀ hδ.1 h₁
      _ ≤ 1/δ^(b+2) := lateTree_enlarge hδ zero_le_one (by omega)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left 1 C) (pow_nonneg hδ.1.le _)
  · calc
      _ ≤ 1/δ^2 * (C/δ^b) := lateOrdinary_comp_norm (hasFDerivAt_inv hne).differentiableAt
        (hs.differentiableAt (by norm_num)) hInv hd
      _ = C/δ^(b+2) := by rw [mul_comm, div_mul_div_comm, mul_one, pow_add]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right 1 C) (pow_nonneg hδ.1.le _)

private theorem lateOrdinary_log {S : ℝ → X → Prop} {f : X → ℝ} (hf : LateOrdinaryRealBound S f)
    (hfloor : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, S δ z → δ ≤ f z ∧ f z ≤ 1) :
    LateOrdinaryRealBound S (fun z => Real.log (f z)) := by
  obtain ⟨b, C, hC, hf⟩ := hf
  refine ⟨b+1, max 1 C, zero_le_one.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hs, _, hd⟩ := hf δ hδ z hz
  obtain ⟨h₁, h₂⟩ := hfloor δ hδ z hz
  have hpos := hδ.1.trans_le h₁
  refine ⟨hs.log hpos.ne', ?_, ?_⟩
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le h₂)]
    calc
      _ ≤ (f z)⁻¹ := by linarith
      _ ≤ 1/δ^1 := by simpa only [one_div, pow_one] using inv_anti₀ hδ.1 h₁
      _ ≤ 1/δ^(b+1) := lateTree_enlarge hδ zero_le_one (by omega)
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left 1 C) (pow_nonneg hδ.1.le _)
  · rw [fderiv.log (hs.differentiableAt (by norm_num)) hpos.ne', norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      _ ≤ (1/δ) * (C/δ^b) :=
        mul_le_mul (by simpa only [one_div] using inv_anti₀ hδ.1 h₁) hd (norm_nonneg _) (by positivity [hδ.1])
      _ = C/δ^(b+1) := by rw [mul_comm, div_mul_div_comm, mul_one, pow_add, pow_one]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right 1 C) (pow_nonneg hδ.1.le _)

end RealBounds

private def lateOrdinaryFloor (c : Constants) (δ : ℝ) : ℝ := min 1 c.vertex * δ^3

private theorem lateOrdinary_floor_pos (c : Constants) {δ : ℝ} (hδ : 0 < δ) :
    0 < lateOrdinaryFloor c δ :=
  mul_pos (lt_min zero_lt_one (vertex_pos c)) (pow_pos hδ _)

private theorem lateOrdinary_floor_le (c : Constants) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    lateOrdinaryFloor c δ ≤ δ := by
  calc
    _ ≤ δ^3 := mul_le_of_le_one_left (pow_nonneg hδ.1.le _) (min_le_left _ _)
    _ ≤ δ^1 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide)
    _ = δ := pow_one δ

private def lateOrdinarySquare {r s : ℕ} (B : Finset (PairIndex r s)) (z : TreePoint r s) : ℝ :=
  squareMass (lateTreeSigned z) B

private def lateOrdinaryIncoming (r s : ℕ) : Finset (PairIndex r s) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

private def lateOrdinaryMass {r s : ℕ} (z : TreePoint r s) : ℝ :=
  Real.sqrt (-lateOrdinarySquare (lateOrdinaryIncoming r s) z)

private theorem lateOrdinary_mass_eq {r s : ℕ} (z : TreePoint r s) :
    lateOrdinaryMass z = invariantMass (total z.1) := by
  simp only [lateOrdinaryMass, lateOrdinarySquare, lateOrdinaryIncoming, lateTreeSigned,
    invariantMass, squareMass, Finset.sum_map, Function.Embedding.coeFn_mk, signedLegs, Sum.elim_inl,
    Function.comp_apply, total]

private def LateOrdinaryDomain (c : Constants) {r s : ℕ} (δ : ℝ) (z : TreePoint r s) : Prop :=
  LateTreeDomain (lateOrdinaryFloor c δ) z ∧ δ ≤ lateOrdinaryMass z ∧ lateOrdinaryMass z ≤ 1

private theorem lateOrdinary_square_continuous {r s : ℕ} (B : Finset (PairIndex r s)) :
    Continuous (lateOrdinarySquare B) :=
  (smooth_squareMass B).continuous.comp (lateTree_signed_lipschitz r s).continuous

private theorem lateOrdinary_mass_continuous {r s : ℕ} :
    Continuous (lateOrdinaryMass (r:=r) (s:=s)) :=
  Real.continuous_sqrt.comp (lateOrdinary_square_continuous (lateOrdinaryIncoming r s)).neg

private theorem lateOrdinary_square_jet (c : Constants) {r s : ℕ} (B : Finset (PairIndex r s)) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ z, LateOrdinaryDomain c δ z →
      ContDiffAt ℝ 1 (lateOrdinarySquare B) z ∧
        ‖lateOrdinarySquare B z‖ ≤ C ∧ ‖fderiv ℝ (lateOrdinarySquare B) z‖ ≤ C := by
  let f (k : PairIndex r s → Four) := squareMass k B
  have hf : ContDiff ℝ 1 f := (smooth_squareMass B).of_le (by simp)
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_closedBall (0 : PairIndex r s → Four) 1)
    isOpen_univ (subset_univ _) hf.contDiffOn
  refine ⟨C, hC, fun δ hδ z hz => ?_⟩
  have hk := lateTree_signed_smooth (lateOrdinary_floor_pos c hδ.1) hz.1
  have hval := h (lateTreeSigned z)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using lateTree_signed_unit hz.1)
  exact ⟨hf.contDiffAt.fun_comp z hk, hval.1,
    lateTree_comp_bound (f:=f) (g:=lateTreeSigned) (hf.differentiable (by norm_num) _)
      (hk.differentiableAt (by norm_num)) hval.2 (lateTree_signed_fderiv z)⟩

private theorem lateOrdinary_transfer_bound (c : Constants) {r s : ℕ} (B : Finset (PairIndex r s))
    (hB : B ∈ internal (PairIndex r s)) :
    LateOrdinaryRealBound (LateOrdinaryDomain c) (fun z => |lateOrdinarySquare B z|) := by
  obtain ⟨C, hC, h⟩ := lateOrdinary_square_jet c B
  refine ⟨0, C, hC, fun δ hδ z hz => ?_⟩
  obtain ⟨hs, hv, hd⟩ := h δ hδ z hz
  obtain ⟨_, _, _, _, hT⟩ := hz.1
  have hne : lateOrdinarySquare B z ≠ 0 :=
    abs_pos.mp ((lateOrdinary_floor_pos c hδ.1).trans_le (hT B hB))
  have hn : ContDiffAt ℝ 1 (norm : ℝ → ℝ) (lateOrdinarySquare B z) :=
    contDiffAt_id.norm ℝ hne
  have hn₁ : ‖fderiv ℝ (norm : ℝ → ℝ) (lateOrdinarySquare B z)‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ
      (x₀ := lateOrdinarySquare B z) (lipschitzWith_one_norm (E := ℝ))
  change ContDiffAt ℝ 1 (fun y => ‖lateOrdinarySquare B y‖) z ∧
    ‖‖lateOrdinarySquare B z‖‖ ≤ C/δ^0 ∧
    ‖fderiv ℝ (fun y => ‖lateOrdinarySquare B y‖) z‖ ≤ C/δ^0
  rw [pow_zero, div_one]
  have hder := lateOrdinary_comp_norm (hn.differentiableAt (by norm_num))
    (hs.differentiableAt (by norm_num)) hn₁ hd
  have hnorm : ‖‖lateOrdinarySquare B z‖‖ ≤ C := by
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  exact ⟨hn.fun_comp z hs, hnorm, by simpa only [one_mul] using hder⟩

private theorem lateOrdinary_mass_bound (c : Constants) (r s : ℕ) :
    LateOrdinaryRealBound (LateOrdinaryDomain c) (lateOrdinaryMass (r:=r) (s:=s)) := by
  let f (z : TreePoint r s) := -lateOrdinarySquare (lateOrdinaryIncoming r s) z
  obtain ⟨C, hC, h⟩ := lateOrdinary_square_jet c (lateOrdinaryIncoming r s)
  refine ⟨1, max 1 C, zero_le_one.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hs, _, hd⟩ := h δ hδ z hz
  have hm : 0 < lateOrdinaryMass z := hδ.1.trans_le hz.2.1
  have hf := hs.neg
  have hfpos : 0 < f z := Real.sqrt_pos.mp hm
  have hfd : ‖fderiv ℝ f z‖ ≤ C := by
    change ‖fderiv ℝ (fun z => -lateOrdinarySquare (lateOrdinaryIncoming r s) z) z‖ ≤ C
    rw [fderiv_fun_neg, norm_neg]
    exact hd
  change ContDiffAt ℝ 1 (fun y => Real.sqrt (f y)) z ∧
    ‖lateOrdinaryMass z‖ ≤ _ ∧ ‖fderiv ℝ (fun y => Real.sqrt (f y)) z‖ ≤ _
  refine ⟨hf.sqrt hfpos.ne', ?_, ?_⟩
  · rw [Real.norm_of_nonneg hm.le, pow_one]
    exact hz.2.2.trans ((le_div_iff₀ hδ.1).mpr
      (by simpa only [one_mul] using hδ.2.trans (le_max_left 1 C)))
  · rw [fderiv_sqrt (hf.differentiableAt (by norm_num)) hfpos.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), pow_one]
    change (1/(2*lateOrdinaryMass z)) * ‖fderiv ℝ f z‖ ≤ _
    calc
      _ ≤ (1/δ) * C := mul_le_mul
        (div_le_div_of_nonneg_left zero_le_one hδ.1 (by linarith [hz.2.1])) hfd (norm_nonneg _) (by positivity [hδ.1])
      _ = C/δ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right 1 C) hδ.1.le

private theorem lateOrdinary_chi_fderiv_bound (A : CollisionData) :
    ∃ D ≥ (0 : ℝ), ∀ x, ‖fderiv ℝ A.χ x‖ ≤ D := by
  obtain ⟨D, hD, h⟩ := lateTree_compact_jet (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    isOpen_univ (subset_univ _) (A.smooth 1).contDiffOn
  refine ⟨D, hD, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · exact (h x hx).2
  by_cases hl : x < 1
  · have he : A.χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact A.step.2.1 y hy.le
    rwa [he.fderiv_eq (𝕜:=ℝ), fderiv_const_apply, norm_zero]
  · have hr : 2 < x := lt_of_not_ge fun hu => hx ⟨le_of_not_gt hl, hu⟩
    have he : A.χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact A.step.2.2 y hy.le
    rwa [he.fderiv_eq (𝕜:=ℝ), fderiv_const_apply, norm_zero]

private theorem lateOrdinary_chi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : CollisionData) {S : ℝ → X → Prop} {f : X → ℝ} (hf : LateOrdinaryRealBound S f) :
    LateOrdinaryRealBound S (fun z => A.χ (f z)) := by
  obtain ⟨D, hD, hχ⟩ := lateOrdinary_chi_fderiv_bound A
  obtain ⟨b, C, hC, hf⟩ := hf
  refine ⟨b, max 1 (D*C), zero_le_one.trans (le_max_left _ _), fun δ hδ z hz => ?_⟩
  obtain ⟨hs, _, hd⟩ := hf δ hδ z hz
  have hχs := (A.smooth 1).contDiffAt (x:=f z)
  have hχv := step_bounds A (f z)
  refine ⟨hχs.fun_comp z hs, ?_, ?_⟩
  · rw [Real.norm_of_nonneg hχv.1]
    exact hχv.2.trans ((le_div_iff₀ (pow_pos hδ.1 _)).mpr
      (by simpa only [one_mul] using (pow_le_one₀ hδ.1.le hδ.2).trans (le_max_left 1 (D*C))))
  · calc
      _ ≤ D*(C/δ^b) := lateOrdinary_comp_norm (hχs.differentiableAt (by norm_num))
        (hs.differentiableAt (by norm_num)) (hχ (f z)) hd
      _ = D*C/δ^b := by rw [mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right 1 (D*C)) (pow_nonneg hδ.1.le _)

private theorem lateOrdinary_window_bound (A : CollisionData) (c : Constants) (r s : ℕ) :
    LateOrdinaryRealBound (LateOrdinaryDomain c)
      (fun z : TreePoint r s => ordinaryWindow A c z.1 z.2) := by
  let m := lateOrdinaryMass (r:=r) (s:=s)
  let R := A.R (r+s)
  let L (z : TreePoint r s) := 1 + Real.log (1 / (c.vertex * m z))
  have hm : LateOrdinaryRealBound (LateOrdinaryDomain c) m := lateOrdinary_mass_bound c r s
  have hlog := lateOrdinary_log hm (fun _ _ _ hz => hz.2)
  have hL : LateOrdinaryRealBound (LateOrdinaryDomain c) L := by
    refine lateOrdinary_real_congr
      (lateOrdinary_real_add (lateOrdinary_real_const (1 - Real.log c.vertex))
        (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) hlog)) ?_
    intro δ hδ z hz
    have hnear : ∀ᶠ y in 𝓝 z, 0 < m y :=
      lateOrdinary_mass_continuous.continuousAt.eventually (Ioi_mem_nhds (hδ.1.trans_le hz.2.1))
    filter_upwards [hnear] with y hy
    change (1 - Real.log c.vertex) + -1 * Real.log (m y) = 1 + Real.log (1/(c.vertex*m y))
    rw [one_div, Real.log_inv, Real.log_mul (vertex_pos c).ne' hy.ne']
    ring
  have hInv := lateOrdinary_inv hm fun δ hδ z hz => by
    rw [abs_of_nonneg (hδ.1.trans_le hz.2.1).le]
    exact hz.2.1
  have hInvSq : LateOrdinaryRealBound (LateOrdinaryDomain c) (fun z => (m z ^ 2)⁻¹) := by
    have he : (fun z => (m z ^ 2)⁻¹) = fun z => (m z)⁻¹ * (m z)⁻¹ := by
      funext z
      rw [← inv_pow, pow_two]
    rw [he]
    exact lateOrdinary_real_mul hInv hInv
  have hζ : LateOrdinaryRealBound (LateOrdinaryDomain c) (fun z => A.zeta (c.vertex*m z/R)) := by
    have h := lateOrdinary_real_add (lateOrdinary_real_const 1)
      (lateOrdinary_real_mul (lateOrdinary_real_const (-1)) (lateOrdinary_chi A
        (lateOrdinary_real_mul (lateOrdinary_real_const (2*c.vertex/R)) hm)))
    have he : (fun z => 1 + -1 * A.χ ((2*c.vertex/R)*m z)) =
        fun z => A.zeta (c.vertex*m z/R) := by
      funext z
      rw [CollisionData.zeta, neg_one_mul, sub_eq_add_neg]
      congr 3
      ring
    exact he ▸ h
  have hχ (B : Finset (PairIndex r s)) (hB : B ∈ internal (PairIndex r s)) :
      LateOrdinaryRealBound (LateOrdinaryDomain c)
        (fun z => A.χ (L z * |lateOrdinarySquare B z| / (m z)^2)) := by
    simpa only [div_eq_mul_inv] using lateOrdinary_chi A
      (lateOrdinary_real_mul (lateOrdinary_real_mul hL (lateOrdinary_transfer_bound c B hB)) hInvSq)
  simpa only [ordinaryWindow, lateOrdinarySquare, lateTreeSigned, L, m, R, lateOrdinary_mass_eq] using
    lateOrdinary_real_mul hζ (lateOrdinary_real_prod (internal (PairIndex r s)) hχ)

private theorem lateOrdinary_tree_bound (c : Constants) {r s : ℕ} (i : Spins r) (j : Spins s) :
    LateTreeBound (LateOrdinaryDomain c) (fun _ z => treeEntry c z.1 z.2 i j) := by
  obtain ⟨b, C, hC, h⟩ := late_tree_jet c r s
  let K := C/(min 1 c.vertex)^b
  have hκ : 0 < min 1 c.vertex := lt_min zero_lt_one (vertex_pos c)
  refine ⟨3*b, K, div_nonneg hC (pow_nonneg hκ.le _), fun δ hδ z hz => ?_⟩
  obtain ⟨hp, hq, hpf, hqf, ht⟩ := hz.1
  have hε : lateOrdinaryFloor c δ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lateOrdinary_floor_pos c hδ.1, (lateOrdinary_floor_le c hδ).trans hδ.2⟩
  have hp' : C/(lateOrdinaryFloor c δ)^b = K/δ^(3*b) := by
    simp only [lateOrdinaryFloor, K, mul_pow, ← pow_mul, div_div]
  simpa only [hp'] using h _ hε z.1 z.2 hp hq hpf hqf ht i j

private theorem lateOrdinary_block_bound (A : CollisionData) (c : Constants) {r s : ℕ}
    (i : Spins r) (j : Spins s) :
    LateTreeBound (LateOrdinaryDomain c) (fun _ z => ordinaryBlock A c z.1 z.2 i j) := by
  let D : ℂ := Real.sqrt (s.factorial * r.factorial : ℝ)
  have hD : LateTreeBound (LateOrdinaryDomain c (r:=r) (s:=s)) (fun _ _ => D⁻¹) :=
    lateTree_constant (S:=LateOrdinaryDomain c) (u:=fun _ => D⁻¹) (norm_nonneg _) (fun _ _ => le_rfl)
  simpa only [ordinaryBlock, div_eq_mul_inv, D] using
    lateTree_mul (lateTree_mul (lateOrdinary_ofReal_bound.mpr (lateOrdinary_window_bound A c r s))
      (lateOrdinary_tree_bound c i j)) hD

private theorem lateOrdinary_window_cubicFloor (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (z : TreePoint r s)
    (hw : ordinaryWindow A c z.1 z.2 ≠ 0) (B : Finset (PairIndex r s)) (hB : B ∈ internal _) :
    c.vertex * lateOrdinaryMass z ^ 3 < |lateOrdinarySquare B z| := by
  let m := invariantMass (total z.1)
  let L := 1 + Real.log (1/(c.vertex*m))
  have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs z.1 z.2 hw
  have hz : 0 < c.vertex*m := mul_pos (vertex_pos c) hm
  have hlog : L ≤ 1/(c.vertex*m) := by
    dsimp only [L]
    linarith only [Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)]
  have ht := ordinaryWindow_transfer_pos A c z.1 z.2 hw B hB
  rw [lateOrdinary_mass_eq]
  calc
    _ = m^2 / (1/(c.vertex*m)) := by rw [one_div, div_inv_eq_mul]; ring
    _ ≤ m^2/L := div_le_div_of_nonneg_left (sq_nonneg _) ht.1 hlog
    _ < _ := ht.2.2

private theorem lateOrdinary_block_zero_near (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (i : Spins r) (j : Spins s) (z : TreePoint r s)
    {B : Finset (PairIndex r s)} (hB : B ∈ internal _)
    (ht : |lateOrdinarySquare B z| < c.vertex * lateOrdinaryMass z ^ 3) :
    (fun y => ordinaryBlock A c y.1 y.2 i j) =ᶠ[𝓝 z] (fun _ => 0) := by
  have hOpen : IsOpen {y : TreePoint r s |
      |lateOrdinarySquare B y| < c.vertex * lateOrdinaryMass y ^ 3} :=
    isOpen_lt (continuous_abs.comp (lateOrdinary_square_continuous B))
      (continuous_const.mul (lateOrdinary_mass_continuous.pow 3))
  filter_upwards [hOpen.mem_nhds ht] with y hy
  have hw : ordinaryWindow A c y.1 y.2 = 0 := by
    by_contra hn
    exact (not_lt_of_gt (lateOrdinary_window_cubicFloor A c hr hs y hn B hB)) hy
  simp only [ordinaryBlock, hw, Complex.ofReal_zero, zero_mul, zero_div]

/-- At unit laboratory energy and common positive mass, the physical ordinary
block has a Cartesian first jet controlled by a polynomial in the reciprocal floor. -/
theorem late_ordinary_jet (A : CollisionData) (c : Constants) (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (p : Shell r) (q : Shell s),
      total p ∈ futureCone → total p = total q → (total p).1 ≤ 1 →
      δ ≤ invariantMass (total p) → (∀ a, δ ≤ ‖p a‖) → (∀ a, δ ≤ ‖q a‖) →
      ∀ i j, let f := fun z : Shell r × Shell s => ordinaryBlock A c z.1 z.2 i j
        ContDiffAt ℝ 1 f (p,q) ∧ ‖f (p,q)‖ ≤ C/δ^b ∧ ‖fderiv ℝ f (p,q)‖ ≤ C/δ^b := by
  classical
  have h (ij : Spins r × Spins s) := lateOrdinary_block_bound A c ij.1 ij.2
  simp only [LateTreeBound] at h
  choose b C hC h using h
  let N := ∑ ij, b ij
  let K := ∑ ij, C ij
  have hK : 0 ≤ K := Finset.sum_nonneg fun ij _ => hC ij
  refine ⟨N, K, hK, fun δ hδ p q hP hPQ hE hmass hp hq i j => ?_⟩
  let z : TreePoint r s := (p,q)
  have hm : δ ≤ lateOrdinaryMass z := (lateOrdinary_mass_eq z).symm ▸ hmass
  have hm₁ : lateOrdinaryMass z ≤ 1 :=
    (lateOrdinary_mass_eq z).le.trans ((mass_le_lab_energy (total p) hP).trans hE)
  by_cases ht : ∀ B ∈ internal (PairIndex r s), lateOrdinaryFloor c δ ≤ |lateOrdinarySquare B z|
  · have hE' : (total q).1 ≤ 1 := by rwa [← hPQ]
    have hp₁ : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
      (shell_leg_norm_le_total p a).trans hE
    have hq₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
      (shell_leg_norm_le_total q a).trans hE'
    have hfloor := lateOrdinary_floor_le c hδ
    have hz : LateOrdinaryDomain c δ z := by
      refine ⟨?_, hm, hm₁⟩
      constructor
      · exact hp₁
      · exact hq₁
      · exact fun a => hfloor.trans (hp a)
      · exact fun a => hfloor.trans (hq a)
      · exact ht
    obtain ⟨hS, hv, hd⟩ := h (i,j) δ hδ z hz
    have hb : b (i,j) ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hCK : C (i,j) ≤ K := Finset.single_le_sum (fun ij _ => hC ij) (Finset.mem_univ _)
    have hle : C (i,j)/δ^(b (i,j)) ≤ K/δ^N :=
      (lateTree_enlarge hδ (hC (i,j)) hb).trans
        (div_le_div_of_nonneg_right hCK (pow_nonneg hδ.1.le _))
    exact ⟨hS, hv.trans hle, hd.trans hle⟩
  · have hsmall : ∃ B ∈ internal (PairIndex r s), |lateOrdinarySquare B z| < lateOrdinaryFloor c δ := by
      by_contra! hn
      exact ht hn
    obtain ⟨B, hB, hBsmall⟩ := hsmall
    have hfloor : lateOrdinaryFloor c δ ≤ c.vertex * lateOrdinaryMass z ^ 3 :=
      mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hδ.1.le hm 3)
        (pow_nonneg hδ.1.le _) (vertex_pos c).le
    have he := lateOrdinary_block_zero_near A c hr hs i j z hB (hBsmall.trans_le hfloor)
    have hKδ : 0 ≤ K/δ^N := div_nonneg hK (pow_nonneg hδ.1.le _)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_, ?_⟩
    · change ‖ordinaryBlock A c z.1 z.2 i j‖ ≤ _
      simpa only [he.eq_of_nhds, norm_zero] using hKδ
    · change ‖fderiv ℝ (fun y : TreePoint r s => ordinaryBlock A c y.1 y.2 i j) z‖ ≤ _
      rw [he.fderiv_eq (𝕜:=ℝ), fderiv_const_apply, norm_zero]
      exact hKδ

end QG.Scalar.Scattering
