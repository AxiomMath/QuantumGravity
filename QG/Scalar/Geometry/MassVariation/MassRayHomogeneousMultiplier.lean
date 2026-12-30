import QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
import QG.Scalar.Geometry.MassVariation.MassRaySecantMultipliers
import QG.Scalar.Geometry.MassVariation.MassRayActualHessian

/-! Smooth homogeneous finite-jet coefficients retain their Lebesgue
exponents under all ordered spatial derivatives. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

open private norm_le_lpNorm_top_of_continuous from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private field_holder_three_three from QG.Scalar.Geometry.Dirichlet.PerturbSpatial

section Homogeneous

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
variable {U S : Set V} {F : V × D → ℝ} {m : ℕ}

private def ratePowerExponent : ℕ → ℝ≥0∞
  | 0 => ∞
  | 1 => 3
  | _ + 2 => 3/2

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem homogeneous_bound (hS : IsCompact S)
    (hF : ∀ v ∈ S, ∀ d : D, ContinuousAt F (v,d))
    (hq : ∀ v ∈ S, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d)) :
    ∃ C ≥ (0 : ℝ), ∀ v ∈ S, ∀ d : D, ‖F (v,d)‖ ≤ C * ‖d‖^m := by
  obtain ⟨M, hM⟩ := (hS.prod (isCompact_closedBall (0 : D) 1)).exists_bound_of_continuousOn
    (f := F) (fun z hz => (hF z.1 hz.1 z.2).continuousWithinAt)
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb (v : V) (hv : v ∈ S) (d : D) (hd : ‖d‖ ≤ 1) : ‖F (v,d)‖ ≤ C :=
    (hM (v,d) ⟨hv, by simpa only [Metric.mem_closedBall, dist_zero_right] using hd⟩).trans (le_max_left _ _)
  refine ⟨C,hC, fun v hv d => ?_⟩
  by_cases h : d = 0
  · subst d
    have he : F (v,0) = (0 : ℝ)^m * F (v,0) := by simpa only [smul_zero] using hq v hv 0 0
    calc
      ‖F (v,0)‖ = (0 : ℝ)^m * ‖F (v,0)‖ := by
        conv_lhs => rw [he]
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) _)]
      _ ≤ _ := by simpa only [norm_zero, mul_comm C] using
        mul_le_mul_of_nonneg_left (hb v hv 0 (by simp)) (pow_nonneg (show (0 : ℝ) ≤ 0 from le_rfl) m)
  · let r := ‖d‖
    have hr : 0 < r := norm_pos_iff.mpr h
    have hd : ‖r⁻¹ • d‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_cancel₀ hr.ne').le
    have he : r • (r⁻¹ • d) = d := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [show F (v,d) = r^m * F (v,r⁻¹ • d) by simpa only [he] using hq v hv (r⁻¹ • d) r,
      norm_mul, Real.norm_of_nonneg (pow_nonneg hr.le _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb v hv _ hd) (pow_nonneg hr.le _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem homogeneous_memLp (hm : m ≤ 2) (hS : IsCompact S)
    (hF : ∀ v ∈ S, ∀ d : D, ContinuousAt F (v,d))
    (hq : ∀ v ∈ S, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d))
    {v : Space3 → V} {d : Space3 → D} (hv : Continuous v) (hd : Continuous d)
    (hvS : ∀ x, v x ∈ S) (hd₃ : MemLp d 3 volume) :
    MemLp (fun x => F (v x,d x)) (ratePowerExponent m) volume := by
  obtain ⟨C,hC,hbound⟩ := homogeneous_bound hS hF hq
  have hc : Continuous (fun x => F (v x,d x)) := continuous_iff_continuousAt.mpr fun x =>
    (hF (v x) (hvS x) (d x)).comp (f := fun x => (v x,d x)) (hv.prodMk hd).continuousAt
  let r : Function3 := fun x => ‖d x‖
  have hr : MemLp r 3 volume := hd₃.norm
  rcases m with _ | _ | _ | m
  · exact memLp_top_of_bound hc.aestronglyMeasurable C (.of_forall fun x => by
      simpa only [pow_zero, mul_one] using hbound (v x) (hvS x) (d x))
  · exact (hr.const_mul C).mono' hc.aestronglyMeasurable (.of_forall fun x => by
      simpa only [r,zero_add,pow_one] using hbound (v x) (hvS x) (d x))
  · let _ := field_holder_three_three
    exact ((hr.mul hr : MemLp (r*r) (3/2) volume).const_mul C).mono'
      hc.aestronglyMeasurable (.of_forall fun x => by
        simpa only [r,zero_add, one_add_one_eq_two, Pi.mul_apply, pow_two] using hbound (v x) (hvS x) (d x))
  · omega

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ D] in
private theorem homogeneous_fderiv (hU : IsOpen U)
    (hF : ∀ v ∈ U, ∀ d : D, DifferentiableAt ℝ F (v,d))
    (hq : ∀ v ∈ U, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d))
    (v : V) (hv : v ∈ U) (u : V) (d e : D) (q : ℝ) :
    fderiv ℝ F (v,q • d) (u,q • e) = q^m * fderiv ℝ F (v,d) (u,e) := by
  let L : V × D →L[ℝ] V × D := (ContinuousLinearMap.fst ℝ V D).prod (q • ContinuousLinearMap.snd ℝ V D)
  have hL (w : V × D) : L w = (w.1,q • w.2) := rfl
  have he : F ∘ L =ᶠ[𝓝 (v,d)] fun z => q^m * F z := by
    filter_upwards [(continuous_fst.tendsto (v,d)).eventually (hU.mem_nhds hv)] with z hz
    simp only [Function.comp_apply, hL, hq z.1 hz]
  have h₁ := (hF v hv d).hasFDerivAt.const_mul (q^m)
  have h₂ := (hF v hv (q • d)).hasFDerivAt.comp (v,d) L.hasFDerivAt
  have h₂' : HasFDerivAt (F ∘ L) ((fderiv ℝ F (v,q • d)).comp L) (v,d) := h₂
  have h := (h₂'.congr_of_eventuallyEq he.symm).unique h₁
  simpa only [ContinuousLinearMap.comp_apply, hL, smul_apply, smul_eq_mul] using
    DFunLike.congr_fun h (u,e)

/-- For a homogeneous degree-zero, degree-one or degree-two smooth
coefficient, every ordered derivative of its physical composition belongs
to L∞, L³ or L^(3/2), respectively. All value jets are in L∞ and all
rate jets are in L³, and the value range is compact inside the smooth domain. -/
private theorem homogeneous_spatialJetMemLp (hm : m ≤ 2) (hU : IsOpen U)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hF : ∀ v ∈ U, ∀ d : D, ∀ n : ℕ, ContDiffAt ℝ n F (v,d))
    (hq : ∀ v ∈ U, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d))
    {v : Space3 → V} {d : Space3 → D} (hv : SpatialJetMemLp ∞ v) (hd : SpatialJetMemLp 3 d)
    (hvS : ∀ x, v x ∈ S) : SpatialJetMemLp (ratePowerExponent m) (fun x => F (v x,d x)) := by
  constructor
  · intro n
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (hF (v x) (hSU (hvS x)) (d x) n).comp x ((hv.smooth n).prodMk (hd.smooth n)).contDiffAt
  · intro l
    induction l using List.reverseRecOn generalizing V D with
    | nil =>
      exact homogeneous_memLp hm hS (fun w hw a => (hF w (hSU hw) a 0).continuousAt)
        (fun w hw => hq w (hSU hw)) (hv.smooth 0).continuous (hd.smooth 0).continuous hvS (hd.memLp [])
    | append_singleton l i ih =>
      let W := U ×ˢ (univ : Set V)
      let R := S ×ˢ Metric.closedBall (0 : V) (lpNorm (spatialDirection i v) ∞ volume)
      let v' (x : Space3) := (v x,spatialDirection i v x)
      let d' (x : Space3) := (d x,spatialDirection i d x)
      let G (z : (V × V) × (D × D)) := fderiv ℝ F (z.1.1,z.2.1) (z.1.2,z.2.2)
      have hg (w : V × V) (hw : w ∈ W) (a : D × D) (n : ℕ) : ContDiffAt ℝ n G (w,a) := by
        have hd := (hF w.1 hw.1 a.1 (n+1)).fderiv_right (m := n) (by norm_cast)
        have h1 : ContDiff ℝ n (fun z : (V × V) × (D × D) => (z.1.1,z.2.1)) :=
          contDiff_fst.fst.prodMk contDiff_snd.fst
        have h2 : ContDiff ℝ n (fun z : (V × V) × (D × D) => (z.1.2,z.2.2)) :=
          contDiff_fst.snd.prodMk contDiff_snd.snd
        exact (hd.comp (w,a) h1.contDiffAt).clm_apply h2.contDiffAt
      have hGq (w : V × V) (hw : w ∈ W) (a : D × D) (q : ℝ) : G (w,q • a) = q^m * G (w,a) :=
        homogeneous_fderiv hU (fun w hw a => (hF w hw a 1).differentiableAt_one) hq
          w.1 hw.1 w.2 a.1 a.2 q
      have hv' : SpatialJetMemLp ∞ v' := hv.prodMk (hv.direction i)
      have hd' : SpatialJetMemLp 3 d' := hd.prodMk (hd.direction i)
      have hvR (x : Space3) : v' x ∈ R := ⟨hvS x, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_lpNorm_top_of_continuous ((hv.direction i).smooth 0).continuous ((hv.direction i).memLp []) x⟩
      have he : spatialDirection i (fun x => F (v x,d x)) = fun x => G (v' x,d' x) := by
        funext x
        have h₁ := ((hv.smooth 1).differentiable one_ne_zero x).hasFDerivAt
        have h₂ := ((hd.smooth 1).differentiable one_ne_zero x).hasFDerivAt
        have h := (hF (v x) (hSU (hvS x)) (d x) 1).differentiableAt_one.hasFDerivAt.comp x (h₁.prodMk h₂)
        change fderiv ℝ (F ∘ fun x => (v x,d x)) x (axis i) = _
        rw [h.fderiv]
        rfl
      rw [show spatialDifferentialWord (fun x => F (v x,d x)) (l ++ [i]) =
          spatialDifferentialWord (spatialDirection i (fun x => F (v x,d x))) l by
        simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil], he]
      exact ih (hU.prod isOpen_univ) (hS.prod (isCompact_closedBall _ _))
        (Set.prod_mono hSU (Set.subset_univ _)) hg hGq hv' hd' hvR

end Homogeneous

open private rateDegree fieldHessianCoefficient_scale from QG.Scalar.Geometry.MassVariation.MassRaySecantMultipliers

local instance HomogeneousMultiplier0 (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

/-- At every actual stationary entrance, every ordered spatial derivative
of the Hessian kernel is represented in its original entrywise multiplier
space, using the continuation's high-order entrance charts. -/
theorem continuation_centre_hessian_spatialJetMemLp
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (i j : AuxiliaryJet) :
    SpatialJetMemLp (coefficientExponent i j) (canonicalHessianKernel units (A.y t) (A.a t) i j) := by
  let U := {w : ValueCoordinates | 0 < (DensityValues.ofCoords w).metric.det}
  have hU : IsOpen U := isOpen_lt continuous_const valueCoord_det_continuous
  obtain ⟨R, m, hm, hmargin⟩ := continuation_centre_value_margin A t
  let S := Metric.closedBall (0 : ValueCoordinates) R ∩
    {w : ValueCoordinates | m ≤ (DensityValues.ofCoords w).metric.det}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const valueCoord_det_continuous)
  have hSU : S ⊆ U := fun _ hw => hm.trans_le hw.2
  let F (z : ValueCoordinates × RateCoordinates) := fieldHessianCoefficient units z (i,j)
  have hF (w : ValueCoordinates) (hw : w ∈ U) (d : RateCoordinates) (n : ℕ) :
      ContDiffAt ℝ n F (w,d) := densityJetCoefficient_contDiffAt_coords units (w,d) hw i j n
  let v (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let d (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
  have hvS (x : Space3) : v x ∈ S :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using (hmargin x).1, (hmargin x).2⟩
  have hn : rateDegree i j ≤ 2 := by rcases i with i | i <;> rcases j with j | j <;> norm_num [rateDegree]
  have h := homogeneous_spatialJetMemLp hn hU hS hSU hF
    (fun w hw D q => fieldHessianCoefficient_scale units w D hw q i j)
    (continuation_centre_value_spatialJetMemLp A t) (continuation_centre_rate_spatialJetMemLp A t) hvS
  have hp : ratePowerExponent (rateDegree i j) = coefficientExponent i j := by
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have he : (fun x => F (v x,d x)) = canonicalHessianKernel units (A.y t) (A.a t) i j := by
    funext x
    have hV' (w : DensityValues) : DensityValues.ofCoords w.coords = w := by cases w; rfl
    have hD' (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
    simp only [F,v,d,fieldHessianCoefficient,hV',hD',canonicalHessianKernel]
  rwa [hp,he] at h

/-- The actual coefficient operator has a Cⁿ translation orbit in the
entrywise multiplier norm, including the gradient–gradient L∞ entries. -/
theorem continuation_centre_hessian_coefficientShift_contDiff
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun s => weakHessianCoefficientShift s (continuationCentreHessianCoefficients A t)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (continuation_centre_hessian_spatialJetMemLp A t i j).contDiff_translate
    (continuationCentreHessianCoefficients A t i j) (continuationCentreHessianCoefficients_ae A t i j) n

@[reducible] local instance HomogeneousMultiplier1 : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance HomogeneousMultiplier2 : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- At each stationary centre the actual weak inverse preserves smooth
translation orbits, with its original order-zero inverse bound. -/
theorem continuation_centre_hessian_inverse_contDiff_shift
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      T.toContinuousLinearMap = weakHessianOperator (continuationCentreHessianCoefficients A t) ∧
      (∀ z, ‖T.symm z‖ ≤ C * ‖z‖) ∧
      ∀ (n : ℕ) (z : WeakAuxiliary), ContDiff ℝ n (fun s => weakAuxiliaryShift s z) →
        ContDiff ℝ n (fun s => weakAuxiliaryShift s (T.symm z)) := by
  obtain ⟨T,hT,hbound⟩ := continuationCentreHessian_inverse A t hC
  exact ⟨T,hT,hbound, fun n z hz => contDiff_iff_contDiffAt.mpr fun x =>
    weakHessianInverse_contDiffAt_shift _ T hT
      (continuation_centre_hessian_coefficientShift_contDiff A t n).contDiffAt z hz.contDiffAt⟩

end QG.Scalar.Geometry.Dirichlet
