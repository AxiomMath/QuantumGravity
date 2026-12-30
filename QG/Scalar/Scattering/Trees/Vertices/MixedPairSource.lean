import QG.Scalar.Scattering.Trees.Vertices.CoeffChristoffel
import QG.Scalar.Scattering.Trees.Vertices.CoeffGrad
import QG.Scalar.Scattering.Trees.Vertices.CoeffMatrix
import QG.Scalar.Scattering.LateTime.Groups.PairSource
import QG.Scalar.Scattering.Trees.Vertices.PartialPhase
import QG.Scalar.Scattering.Trees.Vertices.Homogeneous
import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.Trees.Vertices.JetTree

/-! The scalar–tensor pair source and its small mixed-transfer estimate. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private def flipScalarMode : Mode →L[ℂ] Mode :=
  (ContinuousLinearMap.fst ℂ CTensor ℂ).prod (-ContinuousLinearMap.snd ℂ CTensor ℂ)

private theorem flipScalarMode_apply (v : Mode) : flipScalarMode v = (v.1, -v.2) := rfl

private theorem euler_fst_flip (c : Constants) (v : PlaneField) :
    (euler c (fun X => flipScalarMode (v X))).1 = (euler c v).1 := by
  have hg : tensorMetric c (fun X => flipScalarMode (v X)) = tensorMetric c v := rfl
  have ht : gradProduct (fun X => flipScalarMode (v X)) 0 = gradProduct v 0 := by
    apply Matrix.ext
    intro i j
    simp [gradProduct, flipScalarMode_apply, complexD, fderiv_fun_neg]
  simp only [euler, hg, ht, Prod.smul_fst]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The metric component of the mixed scalar–tensor Euler coefficient vanishes
by parity in all scalar input modes. -/
theorem coefficient_mixed_pair_metric_zero (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b) (ha : (u a).2 ≠ 0) (hb : (u b).2 = 0)
    (hpure : ∀ i, (u i).1 = 0 ∨ (u i).2 = 0) :
    coefficient {a, b} (fun t => (euler c (partialTree c k u 0 t)).1) = 0 := by
  let d (i : ι) : ℝ := if (u i).2 = 0 then 1 else -1
  have hd (i : ι) : d i ≠ 0 := by unfold d; split_ifs <;> norm_num
  have hflip (i : ι) : d i • u i = flipScalarMode (u i) := by
    rcases hpure i with hm | hs
    · by_cases hs : (u i).2 = 0
      · ext <;> simp [d, flipScalarMode_apply, hm, hs]
      · ext <;> simp [d, flipScalarMode_apply, hm, hs]
    · ext <;> simp [d, flipScalarMode_apply, hs]
  have hfield (t : ι → ℝ) : partialTree c k (fun i => d i • u i) 0 t =
      fun X => flipScalarMode (partialTree c k u 0 t X) := by
    funext X
    simp only [partialTree, hflip, map_sum, insertWave]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.prod_singleton, Finset.sum_singleton]
    rw [← flipScalarMode.map_smul]
    exact ((flipScalarMode.restrictScalars ℝ).map_smul (t i) _).symm
  let f := fun t => (euler c (partialTree c k u 0 t)).1
  have hfun : (fun t => f (fun i => d i * t i)) = f := by
    funext t
    change (euler c (partialTree c k u 0 (fun i => d i * t i))).1 = _
    rw [← partialTree_diagonal c k u d hd, hfield, euler_fst_flip]
  have hprod : (∏ i ∈ ({a, b} : Finset ι), d i) = -1 := by
    rw [Finset.prod_pair hab]
    simp [d, ha, hb]
  have he := coefficient_diagonal {a, b} f d hd
  rw [hfun, hprod, neg_one_smul] at he
  have hzero : (2 : ℝ) • coefficient {a, b} f = 0 := by
    rw [two_smul]
    exact (congrArg (fun T => T + coefficient {a, b} f) he).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- A spatial tensor contracted against two spatial momenta. -/
def mixedPairContraction (T : Mat3) (p q : Space3) : ℝ :=
  ∑ j, (∑ i, p i * T i j) * q j

theorem mixedPairContraction_transfer (T : Mat3) (p q : Space3)
    (hs : ∀ i j, T i j = T j i) (hq : ∀ j, ∑ i, q i * T i j = 0) :
    mixedPairContraction T p p = mixedPairContraction T (p + q) (p + q) := by
  have hleft (j : Axis) : (∑ i, (p + q) i * T i j) = ∑ i, p i * T i j := by
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib, hq, add_zero]
  have hright : (∑ j, (∑ i, p i * T i j) * q j) = 0 := by
    calc
      (∑ j, (∑ i, p i * T i j) * q j) = ∑ j, ∑ i, p i * (q j * T j i) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hs i j]; ring
      _ = 0 := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hq, mul_zero, Finset.sum_const_zero]
  simp_rw [mixedPairContraction, hleft]
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hright, add_zero]

theorem mixedPairContraction_norm_le (T : Mat3) (p q : Space3) :
    ‖mixedPairContraction T p q‖ ≤ (∑ i, ∑ j, ‖T i j‖) * (‖p‖ * ‖q‖) := by
  calc
    ‖mixedPairContraction T p q‖ = ‖∑ j, ∑ i, p i * T i j * q j‖ := by
      simp only [mixedPairContraction, Finset.sum_mul]
    _ ≤ ∑ j, ∑ i, ‖p i * T i j * q j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j, ∑ i, ‖T i j‖ * (‖p‖ * ‖q‖) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_mul, mul_comm ‖p i‖, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_mul (PiLp.norm_apply_le p i) (PiLp.norm_apply_le q j) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖T i j‖) * (‖p‖ * ‖q‖) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]

theorem mixedPairContraction_transfer_bound (T : Mat3) (p q : Four)
    (hs : ∀ i j, T i j = T j i) (hq : ∀ j, ∑ i, q.2 i * T i j = 0) :
    ‖mixedPairContraction T p.2 p.2‖ ≤ (∑ i, ∑ j, ‖T i j‖) * ‖p + q‖ ^ 2 := by
  rw [mixedPairContraction_transfer T p.2 q.2 hs hq]
  apply (mixedPairContraction_norm_le _ _ _).trans
  rw [pow_two]
  have hp : ‖p.2 + q.2‖ ≤ ‖p + q‖ := by
    change ‖(p + q).2‖ ≤ ‖p + q‖
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact mul_le_mul_of_nonneg_left (mul_le_mul hp hp (norm_nonneg _) (norm_nonneg _)) (by positivity)


private theorem coefficient_base_euler_jet (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) :
    coefficient A (euler c ∘ partialTree c k u 0) =
      jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) (jetSeed u) A := by
  let v := partialTree c k u 0
  have hc (B : Finset ι) : coefficient B (fun t => v t 0) = jetSeed u B :=
    coefficient_partialTree_jet c k u 0 B
  have hs (X : Four) := smooth_partialTree_space c k u 0 X
  have hp (L : Mode →L[ℝ] ℂ) (hL : ∀ (z : ℂ) (w : Mode), L (z • w) = z * L w) :
      HasPlaneCoefficients k (fun t X => L (v t X)) (fun B => L (jetSeed u B)) := by
    refine ⟨fun X => L.contDiff.contDiffAt.comp _ (hs X), fun B X => ?_⟩
    have hvX : ContDiffAt ℝ ∞ (fun t => v t X) 0 :=
      (hs X).comp (f := fun t : ι → ℝ => (t, X)) 0 (contDiffAt_id.prodMk contDiffAt_const)
    calc
      _ = L (coefficient B (fun t => v t X)) :=
        coefficient_clm (f := fun t => v t X) L B hvX
      _ = _ := by
        change L (coefficient B (fun t => partialTree c k u 0 t X)) = _
        rw [partialTree_phase, hL, hc]
        rfl
  have hm (i j : Index) :
      HasPlaneCoefficients k (fun t X => tensorMetric c (v t) X i j)
        (fun B => jetMetric (c.vertex : ℂ) (jetSeed u) B i j) := by
    let L : Mode →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ CTensor ℂ)
    have h := (HasPlaneCoefficients.const k (eta i j)).add ((hp L (fun _ _ => rfl)).scale (c.vertex : ℂ))
    convert h using 1
    · funext t X
      simp only [tensorMetric, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul]
    · funext B
      simp only [jetMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, L,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap',
        Matrix.entryLinearMap_apply]
      split <;> rfl
  have hg (X : Four) : ContDiffAt ℝ ∞ (Function.uncurry fun t => tensorMetric c (v t)) (0, X) :=
    contDiffAt_const.add ((hs X).fst.const_smul c.vertex)
  have h0 (X : Four) : tensorMetric c (v 0) X = eta := by
    simp [v, tensorMetric, partialTree_zero]
  simpa only [jetEulerAt, one_smul, one_mul, volumeFactorJet] using!
    coefficient_euler_of_plane c (hs 0) (partialTree_zero c k u 0 0) hg h0 hm
      (hp (ContinuousLinearMap.snd ℝ CTensor ℂ) (fun _ _ => rfl)) A

omit [Fintype ι] in
private theorem jetMul_empty (f g : Finset ι → ℂ) : jetMul f g ∅ = f ∅ * g ∅ := by
  simp [jetMul]

omit [Fintype ι] in
private theorem jetMul_singleton (f g : Finset ι → ℂ) (a : ι) :
    jetMul f g {a} = f ∅ * g {a} + f {a} * g ∅ := by
  have hps : ({a} : Finset ι).powerset = {∅, {a}} := by
    ext A
    simp [Finset.subset_singleton_iff]
  rw [jetMul, hps, Finset.sum_pair (by simp)]
  simp

omit [Fintype ι] in
private theorem jetMul_pair (f g : Finset ι → ℂ) {a b : ι} (hab : a ≠ b) :
    jetMul f g {a, b} = f ∅ * g {a, b} + f {a} * g {b} + f {b} * g {a} +
      f {a, b} * g ∅ := by
  have hne : ({a, b} : Finset ι) ≠ {b} := by
    intro h
    have ha : a ∈ ({b} : Finset ι) := h ▸ Finset.mem_insert_self _ _
    exact hab (by simpa using ha)
  have hps : ({a, b} : Finset ι).powerset = {∅, {a}, {b}, {a, b}} := by
    ext S
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton] <;>
      constructor
    all_goals
      first
      | exact fun h => by
          rcases h with rfl | rfl | rfl | rfl <;> simp
      | intro h
        have he : S = ({a, b} : Finset ι) ∨ S = {a} ∨ S = {b} ∨ S = ∅ := by
          first
          | left
            exact Finset.Subset.antisymm h (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
          | right; left
            exact Finset.Subset.antisymm
              (fun x hx => by
                rcases Finset.mem_insert.mp (h hx) with rfl | hx'
                · exact Finset.mem_singleton_self _
                · exact (hb ((Finset.mem_singleton.mp hx') ▸ hx)).elim)
              (Finset.singleton_subset_iff.mpr ha)
          | right; right; left
            exact Finset.Subset.antisymm
              (fun x hx => by
                rcases Finset.mem_insert.mp (h hx) with rfl | hx'
                · exact (ha hx).elim
                · exact hx')
              (Finset.singleton_subset_iff.mpr hb)
          | right; right; right
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hx'
            · exact ha hx
            · exact hb ((Finset.mem_singleton.mp hx') ▸ hx)
        tauto
  have hne' : ({a, b} : Finset ι) ≠ {a} := by
    intro h
    have hb : b ∈ ({a} : Finset ι) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact hab ((Finset.mem_singleton.mp hb).symm)
  have hne₀ : (∅ : Finset ι) ≠ {a, b} := (Finset.insert_ne_empty _ _).symm
  have he : ({a, b} : Finset ι).erase b = {a} := by simp [Finset.erase_insert_of_ne hab]
  rw [jetMul, hps, Finset.sum_insert (by simp [hne₀]), Finset.sum_insert (by simp [hab, hne'.symm]),
    Finset.sum_pair hne.symm]
  simp [Finset.sdiff_singleton_eq_erase, hab, he, add_assoc]


private theorem seed_singleton (u : ι → Mode) (a : ι) : jetSeed u {a} = u a := by
  simp [jetSeed]

private theorem seed_empty (u : ι → Mode) : jetSeed u ∅ = 0 := by
  simp [jetSeed]

private theorem seed_pair (u : ι → Mode) {a b : ι} (hab : a ≠ b) : jetSeed u {a, b} = 0 := by
  have h (i : ι) : ({a, b} : Finset ι) ≠ {i} := by
    intro h'
    have he := congrArg Finset.card h'
    simp [Finset.card_pair hab] at he
  simp [jetSeed, h]

private def padded (T : Mat3) : CTensor := (spatialPolarization T).1

@[simp] private theorem padded_zero_left (T : Mat3) (i : Index) : padded T 0 i = 0 := rfl
@[simp] private theorem padded_zero_right (T : Mat3) (i : Index) : padded T i 0 = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
@[simp] private theorem padded_succ (T : Mat3) (i j : Axis) :
    padded T i.succ j.succ = T i j := rfl

private theorem eta_padded_eta (v : ℂ) (T : Mat3) :
    (metricEta : CTensor) * (v • padded T) * metricEta = v • padded T := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [metricEta, Matrix.diagonal_mul, Matrix.mul_diagonal]
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [metricEta, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · simp [metricEta, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem minkowski_unit_zero (p : Four) : minkowski p (unit4 0) = -p.1 := by
  simp [minkowski, unit4]

private theorem minkowski_unit_succ (p : Four) (i : Axis) :
    minkowski p (unit4 i.succ) = p.2 i := by
  simp [minkowski, unit4, axis, PiLp.inner_apply, PiLp.single_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem multiplier_empty (k : ι → Four) (i : Index) : derivativeMultiplier k ∅ i = 0 := by
  simp [derivativeMultiplier, minkowski]

omit [Fintype ι] [DecidableEq ι] in
private theorem multiplier_zero (k : ι → Four) (a : ι) :
    derivativeMultiplier k {a} 0 = Complex.I * (-((k a).1 : ℂ)) := by
  simp [derivativeMultiplier, minkowski_unit_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem multiplier_succ (k : ι → Four) (a : ι) (i : Axis) :
    derivativeMultiplier k {a} i.succ = Complex.I * ((k a).2 i : ℂ) := by
  simp [derivativeMultiplier, minkowski_unit_succ]

private theorem sum_eta_diagonal (F : Index → Index → ℂ) :
    (∑ i, ∑ j, (metricEta : CTensor) i j * F i j) =
      -(F 0 0) + ∑ i : Axis, F i.succ i.succ := by
  simp [metricEta, Matrix.diagonal_apply, Fin.sum_univ_succ, ite_mul]


omit [Fintype ι] [DecidableEq ι] in
private theorem flat_wave_zero (k : ι → Four) (a : ι) (ha : minkowski (k a) (k a) = 0) :
    (∑ i, ∑ j, (metricEta : CTensor) i j * (derivativeMultiplier k {a} i *
      derivativeMultiplier k {a} j)) = 0 := by
  rw [sum_eta_diagonal]
  simp only [multiplier_zero, multiplier_succ]
  have h (z : ℂ) : (Complex.I * z) * (Complex.I * z) = -(z * z) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    ring
  simp only [h, neg_mul_neg, neg_neg, Finset.sum_neg_distrib]
  have hnull : -(k a).1 * (k a).1 + ∑ i, (k a).2 i * (k a).2 i = 0 := by
    simpa only [minkowski, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply,
      star_trivial] using ha
  have he : -((k a).1 : ℂ) * (k a).1 + ∑ i, ((k a).2 i : ℂ) * (k a).2 i = 0 := by
    exact_mod_cast hnull
  linear_combination -he

omit [Fintype ι] [DecidableEq ι] in
private theorem transverse_trace_connection (k : ι → Four) (b : ι) (v : ℂ) (T : Mat3)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0)
    (hq : ∀ j, ∑ i, (k b).2 i * T i j = 0) (a : Index) :
    (∑ i, ∑ j, (metricEta : CTensor) i j *
      ((2 : ℂ)⁻¹ * ∑ l, (metricEta : CTensor) a l *
        (derivativeMultiplier k {b} i * (v * padded T l j) +
          derivativeMultiplier k {b} j * (v * padded T l i) -
          derivativeMultiplier k {b} l * (v * padded T i j)))) = 0 := by
  rw [sum_eta_diagonal]
  simp only [padded_zero_right, mul_zero, add_zero, sub_zero,
    Finset.sum_const_zero, neg_zero, zero_add]
  simp_rw [← Finset.mul_sum]
  apply mul_eq_zero_of_right
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum]
  apply mul_eq_zero_of_right
  simp only [multiplier_succ]
  have htrace : (∑ i : Axis, (T i i : ℂ)) = 0 := by exact_mod_cast ht
  have htrans (j : Axis) : (∑ i : Axis, ((k b).2 i : ℂ) * (T j i : ℂ)) = 0 := by
    simp_rw [hs j]
    exact_mod_cast hq j
  have hpart : (∑ i : Axis, Complex.I * ((k b).2 i : ℂ) * (v * padded T l i.succ)) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) l
    · simp
    · calc
        _ = (Complex.I * v) * ∑ i : Axis, ((k b).2 i : ℂ) * (T j i : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [padded_succ]; ring
        _ = 0 := by rw [htrans, mul_zero]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpart, padded_succ,
    ← mul_assoc, ← Finset.mul_sum, htrace, mul_zero, add_zero, sub_zero]

private theorem contract_connection {Γ : Index → Index → Index → ℂ} (q : Index → ℂ)
    (hΓ : ∀ a, (∑ i, ∑ j, (metricEta : CTensor) i j * Γ a i j) = 0) :
    (∑ i, ∑ j, (metricEta : CTensor) i j * ∑ a, Γ a i j * q a) = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  calc
    _ = ∑ i, ∑ a, ∑ j, ((metricEta : CTensor) i j * Γ a i j) * q a := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ((metricEta : CTensor) i j * Γ a i j) * q a := Finset.sum_comm
    _ = 0 := by simp_rw [← Finset.sum_mul, hΓ, zero_mul, Finset.sum_const_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem spatial_second_contraction (k : ι → Four) (a : ι) (v : ℂ) (T : Mat3) :
    (∑ i, ∑ j, -(v * padded T i j) * (derivativeMultiplier k {a} i *
      derivativeMultiplier k {a} j)) = v * (mixedPairContraction T (k a).2 (k a).2 : ℂ) := by
  let F (i j : Index) := -(v * padded T i j) *
    (derivativeMultiplier k {a} i * derivativeMultiplier k {a} j)
  change (∑ i, ∑ j, F i j) = _
  have hr (i : Index) : (∑ j, F i j) = ∑ j : Axis, F i j.succ := by
    rw [Fin.sum_univ_succ]
    simp [F]
  have hz (j : Index) : F 0 j = 0 := by simp [F]
  rw [Fin.sum_univ_succ (fun i : Index => ∑ j, F i j)]
  simp only [hz, Finset.sum_const_zero, zero_add, hr]
  simp only [F, padded_succ, multiplier_succ]
  unfold mixedPairContraction
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j : Axis =>
    -(v * (T i j : ℂ)) * (Complex.I * ((k a).2 i : ℂ) * (Complex.I * ((k a).2 j : ℂ))))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = -(Complex.I * Complex.I) * (v * (((k a).2 i : ℂ) * (T i j : ℂ) * ((k a).2 j : ℂ))) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- The scalar coefficient for a null scalar leg and a spatial transverse,
traceless tensor leg. Other slots are arbitrary. -/
theorem coefficient_mixed_pair_scalar (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b) (T : Mat3) (ha : u a = scalarMode)
    (hb : u b = spatialPolarization T) (hn : minkowski (k a) (k a) = 0)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0)
    (hq : ∀ j, ∑ i, (k b).2 i * T i j = 0) :
    (coefficient {a, b} (euler c ∘ partialTree c k u 0)).2 =
      (c.vertex : ℂ) * (mixedPairContraction T (k a).2 (k a).2 : ℂ) := by
  rw [coefficient_base_euler_jet]
  let g := jetMetric (c.vertex : ℂ) (jetSeed u)
  let h := inverseMetricJet g
  let d := derivativeMultiplier k
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ (B : Finset ι) := (jetSeed u B).2
  let box := jetBox d h Γ φ
  let vol := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet g)
  change jetMul vol (fun B => 1 * box B) {a, b} = _
  simp only [one_mul]
  have hg_b : g {b} = (c.vertex : ℂ) • padded T := by
    simp [g, jetMetric, seed_singleton, hb, padded]
  have hh_b : h {b} = -((c.vertex : ℂ) • padded T) := by
    change inverseMetricJet g {b} = _
    rw [inverseMetricJet_nonempty g {b} (by simp)]
    have hsub : ({b} : Finset ι).ssubsets = {∅} := by
      ext A
      simp only [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne, Finset.subset_singleton_iff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hA | hA, hn⟩
        · exact hA
        · exact (hn hA).elim
      · rintro rfl
        exact ⟨Or.inl rfl, (Finset.singleton_ne_empty b).symm⟩
    rw [hsub]
    simp only [Finset.sum_singleton, Finset.sdiff_empty, inverseMetricJet_empty, hg_b, neg_mul,
      eta_padded_eta]
  have hh₀ : h ∅ = (metricEta : CTensor) := inverseMetricJet_empty g
  have hd₀ (i : Index) : d ∅ i = 0 := multiplier_empty k i
  have hΓ₀ (l i j : Index) : Γ l i j ∅ = 0 := by
    simp [Γ, jetChristoffel, jetMul, jetD, hd₀]
  have hΓb (l i j : Index) :
      Γ l i j {b} = (2 : ℂ)⁻¹ * ∑ m, (metricEta : CTensor) l m *
        (d {b} i * ((c.vertex : ℂ) * padded T m j) +
          d {b} j * ((c.vertex : ℂ) * padded T m i) -
          d {b} m * ((c.vertex : ℂ) * padded T i j)) := by
    simp [Γ, jetChristoffel, jetMul_singleton, jetD, hd₀, hh₀, hg_b, Matrix.smul_apply, smul_eq_mul]
  have hφa : φ {a} = 1 := by change (jetSeed u {a}).2 = _; rw [seed_singleton, ha]; rfl
  have hφb : φ {b} = 0 := by change (jetSeed u {b}).2 = _; rw [seed_singleton, hb]; rfl
  have hφab : φ {a, b} = 0 := by simp [φ, seed_pair u hab]
  have hbox₀ : box ∅ = 0 := by simp [box, jetBox, jetMul, jetD, hd₀]
  have hbox_b : box {b} = 0 := by
    simp [box, jetBox, jetMul_singleton, jetMul_empty, jetD, hφb, hd₀]
  have hbox_a : box {a} = 0 := by
    simpa [box, jetBox, jetMul_singleton, jetMul_empty, jetD, hΓ₀, hφa, hh₀, hd₀, d] using flat_wave_zero k a hn
  rw [jetMul_pair _ _ hab, hbox₀, hbox_a, hbox_b]
  simp only [mul_zero, add_zero, vol, volumeFactorJetWithHalf_empty, one_mul]
  have hbox_ab : box {a, b} =
      ∑ i, ∑ j, (-(↑c.vertex * padded T i j) * (d {a} i * d {a} j) -
        (metricEta : CTensor) i j * (∑ l, Γ l i j {b} * d {a} l)) := by
    conv_lhs =>
      simp [box, jetBox, jetMul_pair _ _ hab, jetMul_singleton, jetMul_empty, jetD,
        hφa, hφb, hφab, hd₀, hΓ₀, hh₀, hh_b, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hbox_ab]
  simp_rw [Finset.sum_sub_distrib]
  rw [contract_connection (d {a}) (fun l => by
    simp_rw [hΓb]
    exact transverse_trace_connection k b (c.vertex : ℂ) T hs ht hq l), sub_zero]
  exact spatial_second_contraction k a (c.vertex : ℂ) T


/-- The mixed Euler source is bounded quadratically in the full transfer
with an explicit constant determined by the tensor entries and the vertex. -/
theorem coefficient_mixed_pair_bound (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b) (T : Mat3) (ha : u a = scalarMode)
    (hb : u b = spatialPolarization T) (hn : minkowski (k a) (k a) = 0)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0)
    (hq : ∀ j, ∑ i, (k b).2 i * T i j = 0)
    (hpure : ∀ i, (u i).1 = 0 ∨ (u i).2 = 0) :
    ‖coefficient {a, b} (euler c ∘ partialTree c k u 0)‖ ≤
      (‖c.vertex‖ * ∑ i, ∑ j, ‖T i j‖) * ‖k a + k b‖ ^ 2 := by
  have hsm : (u a).2 ≠ 0 := by rw [ha]; exact one_ne_zero
  have htm : (u b).2 = 0 := by rw [hb]; rfl
  have he := coefficient_mixed_pair_metric_zero c k u hab hsm htm hpure
  have hc := (coefficient_clm (ContinuousLinearMap.fst ℝ CTensor ℂ) {a, b}
    (smooth_euler c (partialTree c k u 0) 0 (smooth_partialTree_space c k u 0 0)
      (partialTree_zero c k u 0 0))).symm
  have hm : (coefficient {a, b} (euler c ∘ partialTree c k u 0)).1 = 0 :=
    hc.trans he
  rw [Prod.norm_def, hm, norm_zero, max_eq_right (norm_nonneg _),
    coefficient_mixed_pair_scalar c k u hab T ha hb hn hs ht hq, norm_mul, Complex.norm_real,
    Complex.norm_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mixedPairContraction_transfer_bound T (k a) (k b) hs hq) (norm_nonneg _)


private theorem canonical_tensor_screen (w : Space3) (hw : w ≠ 0) (i j : Axis) :
    let T := TTproject w (symmetricBasis i j)
    (∀ a b, T a b = T b a) ∧ (∑ a, T a a) = 0 ∧ ∀ b, ∑ a, w a * T a b = 0 := by
  let E : CTensor := Matrix.single i.succ j.succ 1
  let T := TTproject w (symmetricBasis i j)
  have hentry (a b : Axis) :
      traceWith (basisMode w (tt a b)).1 E = (T a b : ℂ) := by
    rw [traceWith_tensor, show T a b = ttBasisCoeff w a b i j from ttBasis_apply w a b i j]
    have hc : ttBasisCoeff w i j a b = ttBasisCoeff w a b i j := by
      unfold ttBasisCoeff
      rw [project_symm w i a, project_symm w j b, project_symm w i b, project_symm w j a]
      ring
    simp [E, Matrix.single_apply, mul_ite, Fin.succ_inj, ite_and, hc]
  have h := screen_traceWith w hw E
  simp only [Screen, hentry] at h
  exact ⟨fun a b => by exact_mod_cast h.1 a b, by exact_mod_cast h.2.1,
    fun b => by exact_mod_cast h.2.2 b⟩

private theorem project_entry_norm (w : Space3) (hw : w ≠ 0) (i j : Axis) :
    ‖Project w i j‖ ≤ 2 := by
  have hkr : ‖kr i j‖ ≤ 1 := by unfold kr; split <;> norm_num
  have hq : ‖w i * w j / ‖w‖ ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_mul, Real.norm_eq_abs (‖w‖ ^ 2), abs_of_nonneg (sq_nonneg _)]
    apply (div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr
    rw [pow_two]
    exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le w j)
      (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ‖kr i j‖ + ‖w i * w j / ‖w‖ ^ 2‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith only [hkr, hq]

private theorem canonical_tensor_entries_bound (w : Space3) (hw : w ≠ 0) (i j : Axis) :
    (∑ a, ∑ b, ‖TTproject w (symmetricBasis i j) a b‖) ≤ 54 := by
  have hmul (a b r s : Axis) : ‖Project w a b * Project w r s‖ ≤ 4 := by
    rw [norm_mul]
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_mul (project_entry_norm w hw a b) (project_entry_norm w hw r s)
        (norm_nonneg _) (by norm_num)
  have hentry (a b : Axis) : ‖TTproject w (symmetricBasis i j) a b‖ ≤ 6 := by
    rw [ttBasis_apply, ttBasisCoeff, norm_div, show ‖(2 : ℝ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ (‖Project w a i * Project w b j‖ + ‖Project w a j * Project w b i‖) +
          ‖Project w a b * Project w i j‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [hmul a i b j, hmul a j b i, hmul a b i j]
  calc
    _ ≤ ∑ _ : Axis, ∑ _ : Axis, (6 : ℝ) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
    _ = 54 := by norm_num [Axis]

/-- Uniform mixed-pair estimate for the canonical tensor basis. The signed
tensor momentum can be either orientation of the polarization momentum. -/
theorem coefficient_mixed_basis_pair_bound (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b) (w : Space3) (hw : w ≠ 0) (i j : Axis) (r : ℝ)
    (ha : u a = scalarMode) (hb : u b = basisMode w (tt i j))
    (hn : minkowski (k a) (k a) = 0) (hr : (k b).2 = r • w)
    (hpure : ∀ l, (u l).1 = 0 ∨ (u l).2 = 0) :
    ‖coefficient {a, b} (euler c ∘ partialTree c k u 0)‖ ≤ 54 * ‖c.vertex‖ * ‖k a + k b‖ ^ 2 := by
  let T := TTproject w (symmetricBasis i j)
  have hbt : u b = spatialPolarization T := hb
  obtain ⟨hs, ht, hq⟩ := canonical_tensor_screen w hw i j
  have hqr (l : Axis) : ∑ p, (k b).2 p * T p l = 0 := by
    rw [hr]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, T, hq, mul_zero]
  apply (coefficient_mixed_pair_bound c k u hab T ha hbt hn hs ht hqr hpure).trans
  rw [mul_comm 54]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (canonical_tensor_entries_bound w hw i j) (norm_nonneg _))
    (sq_nonneg _)


/-- In the ordered rest-frame row, the two crossed scalar–tensor source
coefficients decay at least linearly in the absolute internal virtuality. -/
theorem ordered_mixed_pair_source_bound (c : Constants) (m : ℝ) (hm : 0 < m)
    (x y : Angle) (i j r s : Axis) :
    let p := opposite m x.val
    let q := opposite m y.val
    let k := signedLegs p q
    let u : PairIndex 2 2 → Mode :=
      Sum.elim (fun a => basisMode (p a) (![sc, tt i j] a))
        (fun b => basisMode (q b) (![sc, tt r s] b))
    (‖coefficient {Sum.inl 0, Sum.inr 1} (euler c ∘ partialTree c k u 0)‖ ≤
      54 * ‖c.vertex‖ * |squareMass k {Sum.inl 0, Sum.inr 1}|) ∧
    (‖coefficient {Sum.inr 0, Sum.inl 1} (euler c ∘ partialTree c k u 0)‖ ≤
      54 * ‖c.vertex‖ * |squareMass k {Sum.inr 0, Sum.inl 1}|) := by
  classical
  intro p q k u
  have hk₀ (w : Space3) : minkowski (nullVec w) (nullVec w) = 0 := by
    simp [nullVec, minkowski, pow_two]
  have hk₁ (w : Space3) : minkowski (-nullVec w) (-nullVec w) = 0 := by
    simp [nullVec, minkowski, pow_two]
  have hleg (w : Angle) (a : Fin 2) : ‖opposite m w.val a‖ = m / 2 := by
    have hw : ‖w.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    fin_cases a <;> simp [opposite, norm_smul, Real.norm_eq_abs, hw, abs_of_nonneg hm.le]
  have hp : p 1 ≠ 0 := by
    exact norm_ne_zero_iff.mp ((hleg x 1).trans_ne (half_pos hm).ne')
  have hq : q 1 ≠ 0 := by
    exact norm_ne_zero_iff.mp ((hleg y 1).trans_ne (half_pos hm).ne')
  have hpure (a : PairIndex 2 2) : (u a).1 = 0 ∨ (u a).2 = 0 := by
    rcases a with a | a <;> fin_cases a <;> simp [u, sc, tt, basisMode, scalarMode, spatialPolarization]
  have htime (a b : Fin 2) : (k (.inl a) + k (.inr b)).1 = 0 := by
    simp [k, signedLegs, nullVec, p, q, hleg]
  have hmass {a b : PairIndex 2 2} (hab : a ≠ b) (ht : (k a + k b).1 = 0) :
      |squareMass k {a, b}| = ‖k a + k b‖ ^ 2 := by
    rw [squareMass, Finset.sum_pair hab]
    simp [minkowski, ht, Prod.norm_def]
  have hab : (Sum.inl (0 : Fin 2) : PairIndex 2 2) ≠ Sum.inr 1 := Sum.inl_ne_inr
  have hba : (Sum.inr (0 : Fin 2) : PairIndex 2 2) ≠ Sum.inl 1 := Sum.inr_ne_inl
  constructor
  · rw [hmass hab (htime 0 1)]
    apply coefficient_mixed_basis_pair_bound c k u hab (q 1) hq r s (-1)
      (by rfl) (by rfl) (hk₀ (p 0)) _ hpure
    exact (neg_one_smul ℝ (q 1)).symm
  · rw [hmass hba (by rw [add_comm]; exact htime 1 0)]
    apply coefficient_mixed_basis_pair_bound c k u hba (p 1) hp i j 1
      (by rfl) (by rfl) (hk₁ (q 0)) _ hpure
    exact (one_smul ℝ (p 1)).symm

end QG.Scalar.Scattering
