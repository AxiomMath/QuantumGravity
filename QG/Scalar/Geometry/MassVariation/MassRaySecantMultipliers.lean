import QG.Scalar.Geometry.MassVariation.MassRayCoefficientRegularity
import QG.Scalar.Geometry.MassVariation.MassRayPhysicalMultipliers
import Mathlib.Analysis.Calculus.MeanValue

/-! Local variation of true Hessian multipliers on a wide positive
value range. The compact range controls constants independently of rates. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

open private fieldHessianCoefficient_vv_scale fieldHessianCoefficient_vg_scale
  fieldHessianCoefficient_gg_zero fieldHessianCoefficient_symm from QG.Scalar.Geometry.Dirichlet.PerturbPointwise

private def rateDegree : AuxiliaryJet → AuxiliaryJet → ℕ
  | .inl _, .inl _ => 2
  | .inr _, .inr _ => 0
  | _, _ => 1

private theorem fieldHessianCoefficient_scale (c : Constants) (V : ValueCoordinates)
    (D : RateCoordinates) (hV : 0 < (DensityValues.ofCoords V).metric.det)
    (q : ℝ) (i j : AuxiliaryJet) :
    fieldHessianCoefficient c (V,q • D) (i,j) =
      q ^ rateDegree i j * fieldHessianCoefficient c (V,D) (i,j) := by
  rcases i with i | i <;> rcases j with j | j
  · exact fieldHessianCoefficient_vv_scale c V D hV q i j
  · simpa only [rateDegree, pow_one] using fieldHessianCoefficient_vg_scale c V D hV q i j
  · rw [fieldHessianCoefficient_symm c V (q • D) hV, fieldHessianCoefficient_symm c V D hV]
    simpa only [rateDegree, pow_one] using fieldHessianCoefficient_vg_scale c V D hV q j i
  · rw [fieldHessianCoefficient_gg_zero c V (q • D) hV, fieldHessianCoefficient_gg_zero c V D hV]
    simp only [rateDegree, pow_zero, one_mul]

private theorem fieldHessianCoefficient_contDiffAt (c : Constants)
    (Z : ValueCoordinates × RateCoordinates) (hp : 0 < (DensityValues.ofCoords Z.1).metric.det)
    (n : ℕ) : ContDiffAt ℝ n (fieldHessianCoefficient c) Z := by
  rw [contDiffAt_pi]
  intro ij
  exact densityJetCoefficient_contDiffAt_coords c Z hp ij.1 ij.2 n

/-- Uniform continuity in the values and a mean-value estimate in the
rates give the directional coefficient estimates on the full positive
compact range. Each estimate holds independently of the rate size. -/
theorem fieldHessianCoefficient_sub_bound (c : Constants)
    {S : Set ValueCoordinates} (hS : IsCompact S)
    (hpos : ∀ V ∈ S, 0 < (DensityValues.ofCoords V).metric.det) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ V ∈ S, ∀ W ∈ S, ‖V-W‖ < δ →
      ∀ D E : RateCoordinates, ∀ i j : AuxiliaryJet,
        let r := ‖D‖ + ‖E‖
        ‖fieldHessianCoefficient c (V,D) (i,j) - fieldHessianCoefficient c (W,E) (i,j)‖ ≤
          match i,j with
          | .inl _, .inl _ => ε * r^2 + C * r * ‖D-E‖
          | .inr _, .inr _ => ε
          | _, _ => ε * r + C * ‖D-E‖ := by
  let F := fieldHessianCoefficient c
  let B := Metric.closedBall (0 : RateCoordinates) 1
  let K := S ×ˢ B
  have hK : IsCompact K := hS.prod (isCompact_closedBall _ _)
  have hsmooth (Z : ValueCoordinates × RateCoordinates) (hZ : Z ∈ K) (n : ℕ) :
      ContDiffAt ℝ n F Z := fieldHessianCoefficient_contDiffAt c Z (hpos _ hZ.1) n
  have hcont : ContinuousOn F K := fun Z hZ => (hsmooth Z hZ 0).continuousAt.continuousWithinAt
  have hder : ContinuousOn (fderiv ℝ F) K := fun Z hZ =>
    ((hsmooth Z hZ 1).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hder
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨δ,hδ,huni⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont) ε hε
  have hval (V W : ValueCoordinates) (hV : V ∈ S) (hW : W ∈ S) (hVW : ‖V-W‖ < δ)
      (D : RateCoordinates) (hD : D ∈ B) (i j : AuxiliaryJet) :
      ‖F (V,D) (i,j) - F (W,D) (i,j)‖ ≤ ε := by
    have hd : dist (V,D) (W,D) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      exact hVW
    have hh := huni (x := (V,D)) (y := (W,D)) ⟨hV,hD⟩ ⟨hW,hD⟩ hd
    rw [dist_eq_norm] at hh
    exact (norm_le_pi_norm (F (V,D) - F (W,D)) (i,j)).trans hh.le
  have hrate (W : ValueCoordinates) (hW : W ∈ S) (D E : RateCoordinates)
      (hD : D ∈ B) (hE : E ∈ B) (i j : AuxiliaryJet) :
      ‖F (W,D) (i,j) - F (W,E) (i,j)‖ ≤ C * ‖D-E‖ := by
    let L := ({W} : Set ValueCoordinates) ×ˢ B
    have hLK : L ⊆ K := Set.prod_mono (by simpa only [singleton_subset_iff] using hW) (Subset.rfl)
    have hL : Convex ℝ L := (convex_singleton W).prod (convex_closedBall _ _)
    have h := hL.norm_image_sub_le_of_norm_fderiv_le (C := C)
      (fun Z hZ => (hsmooth Z (hLK hZ) 1).differentiableAt_one)
      (fun Z hZ => (hM Z (hLK hZ)).trans (le_max_right _ _))
      (x := (W,E)) (y := (W,D)) ⟨by simp,hE⟩ ⟨by simp,hD⟩
    have h' : ‖F (W,D) - F (W,E)‖ ≤ C * ‖D-E‖ := by
      have he : ‖(W,D) - (W,E)‖ = ‖D-E‖ := by
        rw [Prod.norm_def]
        change max ‖W-W‖ ‖D-E‖ = _
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg (D-E))]
      rw [he] at h
      exact h
    exact (norm_le_pi_norm (F (W,D) - F (W,E)) (i,j)).trans h'
  refine ⟨δ,hδ,C,hC, fun V hV W hW hVW D E i j => ?_⟩
  dsimp only
  let r := ‖D‖ + ‖E‖
  have hr₀ : 0 ≤ r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgg (i j : AuxiliarySlot × Axis) :
      ‖F (V,D) (.inr i,.inr j) - F (W,E) (.inr i,.inr j)‖ ≤ ε := by
    change ‖fieldHessianCoefficient c (V,D) (.inr i,.inr j) -
      fieldHessianCoefficient c (W,E) (.inr i,.inr j)‖ ≤ ε
    rw [fieldHessianCoefficient_gg_zero c V D (hpos _ hV),
      fieldHessianCoefficient_gg_zero c W E (hpos _ hW)]
    exact hval V W hV hW hVW 0 (by simp [B]) _ _
  have hnontrivial (i j : AuxiliaryJet) (hk : 1 ≤ rateDegree i j) :
      ‖F (V,D) (i,j) - F (W,E) (i,j)‖ ≤
        ε * r ^ rateDegree i j + C * r ^ (rateDegree i j - 1) * ‖D-E‖ := by
    by_cases hr : r = 0
    · have hDE : D = 0 ∧ E = 0 := by
        have hD : ‖D‖ = 0 := by dsimp only [r] at hr; linarith [norm_nonneg D, norm_nonneg E]
        have hE : ‖E‖ = 0 := by dsimp only [r] at hr; linarith [norm_nonneg D, norm_nonneg E]
        exact ⟨norm_eq_zero.mp hD, norm_eq_zero.mp hE⟩
      have hv₀ (V : ValueCoordinates) (hV : V ∈ S) : F (V,0) (i,j) = 0 := by
        have h := fieldHessianCoefficient_scale c V (0 : RateCoordinates) (hpos _ hV) 0 i j
        simpa only [zero_smul, zero_pow (by omega : rateDegree i j ≠ 0), zero_mul] using h
      simp only [hDE.1, hDE.2, hv₀ V hV, hv₀ W hW, sub_self, norm_zero, mul_zero, hr,
        zero_pow (by omega : rateDegree i j ≠ 0), add_zero, le_refl]
    · have hr' : 0 < r := lt_of_le_of_ne hr₀ (Ne.symm hr)
      let D' := r⁻¹ • D
      let E' := r⁻¹ • E
      have hDv : D' ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀),
          inv_mul_le_one₀ hr']
        exact le_add_of_nonneg_right (norm_nonneg E)
      have hEv : E' ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀),
          inv_mul_le_one₀ hr']
        exact le_add_of_nonneg_left (norm_nonneg D)
      have hD' : r • D' = D := by simp only [D', smul_smul, mul_inv_cancel₀ hr, one_smul]
      have hE' : r • E' = E := by simp only [E', smul_smul, mul_inv_cancel₀ hr, one_smul]
      have hv := hval V W hV hW hVW D' hDv i j
      have hd := hrate W hW D' E' hDv hEv i j
      have hdiff : F (V,D) (i,j) - F (W,E) (i,j) =
          r ^ rateDegree i j * (F (V,D') (i,j) - F (W,E') (i,j)) := by
        have h1 := fieldHessianCoefficient_scale c V D' (hpos _ hV) r i j
        have h2 := fieldHessianCoefficient_scale c W E' (hpos _ hW) r i j
        rw [hD'] at h1
        rw [hE'] at h2
        change F (V,D) (i,j) = _ at h1
        change F (W,E) (i,j) = _ at h2
        rw [h1,h2,mul_sub]
      have hde : ‖D'-E'‖ = r⁻¹ * ‖D-E‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀)]
      rw [hdiff, norm_mul, Real.norm_of_nonneg (pow_nonneg hr₀ _)]
      calc
        _ ≤ r ^ rateDegree i j * (ε + C * ‖D'-E'‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add hv hd)) (pow_nonneg hr₀ _)
        _ = _ := by
          rw [hde, show rateDegree i j = rateDegree i j - 1 + 1 by omega, pow_succ]
          rw [show rateDegree i j - 1 + 1 - 1 = rateDegree i j - 1 by omega]
          field_simp
  rcases i with i | i <;> rcases j with j | j
  · simpa only [rateDegree, show (2 : ℕ) - 1 = 1 by decide, pow_one] using
      hnontrivial (.inl i) (.inl j) (by simp [rateDegree])
  · simpa only [rateDegree, Nat.sub_self, pow_one, pow_zero, mul_one] using
      hnontrivial (.inl i) (.inr j) (by simp [rateDegree])
  · simpa only [rateDegree, Nat.sub_self, pow_one, pow_zero, mul_one] using
      hnontrivial (.inr i) (.inl j) (by simp [rateDegree])
  · exact hgg i j

open private fieldHessianCoefficient_continuousAt from QG.Scalar.Geometry.Dirichlet.PerturbPointwise
open private norm_le_of_continuous_uniform norm_le_of_continuous_bound lpNorm_real_const_mul
  field_holder_three_three from QG.Scalar.Geometry.Dirichlet.PerturbSpatial

/-- Strong convergence of the values in the spatial supremum norm
and of the rates in spatial L³ controls the difference of actual
Hessians on the wide positive range. The same threshold controls
every jet entry and all fields taking values in that range. -/
theorem fieldHessianCoefficient_sub_multiplier_bound (c : Constants)
    {S : Set ValueCoordinates} (hS : IsCompact S)
    (hpos : ∀ V ∈ S, 0 < (DensityValues.ofCoords V).metric.det) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (V W : Space3 → ValueCoordinates) (D E : Space3 → RateCoordinates),
        Continuous V → Continuous W → Continuous D → Continuous E →
        (∀ x, V x ∈ S) → (∀ x, W x ∈ S) → (∀ x, ‖V x-W x‖ < δ) →
        MemLp D 3 volume → MemLp E 3 volume →
        let M := lpNorm D 3 volume + lpNorm E 3 volume
        let Q := lpNorm (D-E) 3 volume
        AuxiliaryKernelBound
          (fun i j x => fieldHessianCoefficient c (V x,D x) (i,j) -
            fieldHessianCoefficient c (W x,E x) (i,j))
          (max ε (max (ε*M + C*Q) (ε*M^2 + C*M*Q))) := by
  obtain ⟨δ,hδ,C,hC,hpoint⟩ := fieldHessianCoefficient_sub_bound c hS hpos hε
  refine ⟨δ,hδ,C,hC,fun V W D E hV hW hD hE hVS hWS hVW hDL hEL => ?_⟩
  let f (i j : AuxiliaryJet) (x : Space3) :=
    fieldHessianCoefficient c (V x,D x) (i,j) - fieldHessianCoefficient c (W x,E x) (i,j)
  let M := lpNorm D 3 volume + lpNorm E 3 volume
  let Q := lpNorm (D-E) 3 volume
  let r : Function3 := fun x => ‖D x‖ + ‖E x‖
  let q : Function3 := fun x => ‖(D-E) x‖
  have hr : MemLp r 3 volume := hDL.norm.add hEL.norm
  have hq : MemLp q 3 volume := (hDL.sub hEL).norm
  have hM : 0 ≤ M := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hQ : 0 ≤ Q := lpNorm_nonneg
  have hrn : lpNorm r 3 volume ≤ M := by
    have he : r = (fun x => ‖D x‖) + (fun x => ‖E x‖) := rfl
    rw [he]
    simpa only [M, lpNorm_norm hDL.aestronglyMeasurable,
      lpNorm_norm hEL.aestronglyMeasurable] using lpNorm_add_le hDL.norm (g := fun x => ‖E x‖) (by norm_num)
  have hqn : lpNorm q 3 volume = Q := lpNorm_norm (hDL.sub hEL).aestronglyMeasurable 3
  let _ := field_holder_three_three
  have hrr : MemLp (r*r) (3/2) volume := hr.mul hr
  have hrq : MemLp (r*q) (3/2) volume := hr.mul hq
  have hrrn : lpNorm (r*r) (3/2) volume ≤ M^2 := by
    rw [pow_two]
    exact (spatial_lpNorm_mul hr hr).trans (mul_le_mul hrn hrn lpNorm_nonneg hM)
  have hrqn : lpNorm (r*q) (3/2) volume ≤ M*Q :=
    (spatial_lpNorm_mul hr hq).trans (hqn ▸ mul_le_mul_of_nonneg_right hrn lpNorm_nonneg)
  have hcont (i j : AuxiliaryJet) : Continuous (f i j) := by
    have hc {Z : Space3 → ValueCoordinates} {Y : Space3 → RateCoordinates}
        (hZ : Continuous Z) (hY : Continuous Y) (hZS : ∀ x, Z x ∈ S) :
        Continuous (fun x => fieldHessianCoefficient c (Z x,Y x) (i,j)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (densityJetCoefficient_continuousAt_coords c (Z x,Y x) (hpos _ (hZS x)) i j).comp
          (f := fun x => (Z x,Y x)) (hZ.prodMk hY).continuousAt
    exact (hc hV hD hVS).sub (hc hW hE hWS)
  have hmix (i j : AuxiliaryJet) (hij : ∀ x, ‖f i j x‖ ≤ ε*r x + C*q x) :
      MemLp (f i j) 3 volume ∧ lpNorm (f i j) 3 volume ≤ ε*M + C*Q := by
    let R : Function3 := fun x => ε*r x
    let P : Function3 := fun x => C*q x
    have hR : MemLp R 3 volume := hr.const_mul ε
    have hP : MemLp P 3 volume := hq.const_mul C
    obtain ⟨hmem,hn⟩ := norm_le_of_continuous_bound (hcont i j) (hR.add hP) hij
    refine ⟨hmem, hn.trans ((lpNorm_add_le hR (g := P) (by norm_num)).trans ?_)⟩
    rw [show lpNorm R 3 volume = ε * lpNorm r 3 volume from lpNorm_real_const_mul hε.le,
      show lpNorm P 3 volume = C * lpNorm q 3 volume from lpNorm_real_const_mul hC, hqn]
    exact add_le_add (mul_le_mul_of_nonneg_left hrn hε.le) le_rfl
  change AuxiliaryKernelBound f (max ε (max (ε*M + C*Q) (ε*M^2 + C*M*Q)))
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · let R : Function3 := fun x => ε*(r*r) x
    let P : Function3 := fun x => (C*r x)*q x
    have hR : MemLp R (3/2) volume := hrr.const_mul ε
    have he : P = fun x => C*(r*q) x := funext fun x => by simp only [P, Pi.mul_apply, mul_assoc]
    have hP : MemLp P (3/2) volume := he ▸ hrq.const_mul C
    obtain ⟨hmem,hn⟩ := norm_le_of_continuous_bound (hcont (.inl i) (.inl j)) (hR.add hP)
      (fun x => by
        simpa only [f, R, P, Pi.add_apply, Pi.mul_apply, pow_two, r, q, Pi.sub_apply] using
          hpoint (V x) (hVS x) (W x) (hWS x) (hVW x) (D x) (E x) (.inl i) (.inl j))
    have h32 : (1 : ℝ≥0∞) ≤ 3/2 := by
      rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))]
      norm_num [ENNReal.toReal_div]
    have hb := (lpNorm_add_le hR (g := P) h32)
    refine ⟨hmem, hn.trans (hb.trans ?_)⟩
    rw [show lpNorm R (3/2) volume = ε * lpNorm (r*r) (3/2) volume from lpNorm_real_const_mul hε.le,
      he, lpNorm_real_const_mul hC]
    exact (add_le_add (mul_le_mul_of_nonneg_left hrrn hε.le)
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrqn hC)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨hmem,hb⟩ := hmix (.inl i) (.inr j) (fun x =>
      hpoint (V x) (hVS x) (W x) (hWS x) (hVW x) (D x) (E x) (.inl i) (.inr j))
    exact ⟨hmem, hb.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · obtain ⟨hmem,hb⟩ := hmix (.inr i) (.inl j) (fun x =>
      hpoint (V x) (hVS x) (W x) (hWS x) (hVW x) (D x) (E x) (.inr i) (.inl j))
    exact ⟨hmem, hb.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · obtain ⟨hmem,hb⟩ := norm_le_of_continuous_uniform (hcont (.inr i) (.inr j))
      (fun x => hpoint (V x) (hVS x) (W x) (hWS x) (hVW x) (D x) (E x) (.inr i) (.inr j))
    exact ⟨hmem, hb.trans (le_max_left _ _)⟩

end QG.Scalar.Geometry.Dirichlet
