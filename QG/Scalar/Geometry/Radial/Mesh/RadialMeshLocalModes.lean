import QG.Scalar.Geometry.Radial.Mesh.RadialMeshLogChart
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshProductBasis

/-! Normalized scalar modes on a single log annulus. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

local instance : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

variable {T a : ℝ} [Fact (0 < T)]

private theorem norm_radialMeshPoint (p : Angle × AddCircle T) :
    ‖radialMeshPoint T a p‖ = radialMeshRadius (radialMeshLift T a p.2) := by
  rw [radialMeshPoint, norm_smul, Real.norm_of_nonneg (radialMeshRadius_pos _).le,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

private def radialMeshNonzero (k : radialMeshBand a T) : ({(0 : Space3)}ᶜ : Set Space3) :=
  ⟨k.val, by
    have h : radialMeshRadius a < ‖k.val‖ := k.property.1
    have hn := (radialMeshRadius_pos a).trans h
    exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp hn)⟩

private def radialMeshCoordinates (k : radialMeshBand a T) : Angle × AddCircle T :=
  ((homeomorphUnitSphereProd Space3 (radialMeshNonzero k)).1, (radialMeshLog ‖k.val‖ : ℝ))

omit [Fact (0 < T)] in
private theorem radialMeshCoordinates_measurable :
    Measurable (radialMeshCoordinates (a := a) (T := T)) := by
  refine (measurable_fst.comp ((homeomorphUnitSphereProd Space3).measurable.comp ?_)).prodMk ?_
  · exact measurable_subtype_coe.subtype_mk
  · have hC : Continuous (fun x : ℝ => (x : AddCircle T)) := continuous_quotient_mk'
    exact hC.measurable.comp ((Real.measurable_log.comp measurable_subtype_coe.norm).div_const _)

private theorem radialMeshCoordinates_point (p : Angle × AddCircle T) :
    radialMeshCoordinates (⟨radialMeshPoint T a p, radialMeshPoint_mem T a p⟩ :
      radialMeshBand a T) = p := by
  let z : Angle × Ioi (0 : ℝ) :=
    (p.1, ⟨radialMeshRadius (radialMeshLift T a p.2), radialMeshRadius_pos _⟩)
  have hz : radialMeshNonzero (⟨radialMeshPoint T a p, radialMeshPoint_mem T a p⟩ :
      radialMeshBand a T) = (homeomorphUnitSphereProd Space3).symm z := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    rfl
  apply Prod.ext
  · dsimp only [radialMeshCoordinates]
    rw [hz, Homeomorph.apply_symm_apply]
  · change (radialMeshLog ‖radialMeshPoint T a p‖ : AddCircle T) = p.2
    rw [norm_radialMeshPoint, radialMeshLog_radius]
    exact (AddCircle.measurableEquivIoc T a).symm_apply_apply p.2

private def radialMeshWeight (T a : ℝ) [Fact (0 < T)] (p : Angle × AddCircle T) : ℝ :=
  Real.sqrt (radialMeshDensity T (radialMeshLift T a p.2))

private theorem radialMeshWeight_pos (p : Angle × AddCircle T) :
    0 < radialMeshWeight T a p := Real.sqrt_pos.mpr (radialMeshDensity_pos _)

private theorem radialMeshWeight_measurable : Measurable (radialMeshWeight T a) :=
  Real.continuous_sqrt.measurable.comp ((radialMeshDensity_measurable T).comp
    ((radialMeshLift_measurable T a).comp measurable_snd))

/-- Multiply by the square root of the density after lifting to the
logarithmic product. -/
def radialMeshPull (T a : ℝ) [Fact (0 < T)] (f : Space3 → ℂ)
    (p : Angle × AddCircle T) : ℂ :=
  radialMeshWeight T a p • f (radialMeshPoint T a p)

theorem radialMeshPull_measurable {f : Space3 → ℂ} (hf : Measurable f) :
    Measurable (radialMeshPull T a f) :=
  radialMeshWeight_measurable.smul (hf.comp (radialMeshPoint_measurable T a))

theorem radialMeshPull_eLpNorm {f : Space3 → ℂ} (hf : Measurable f) :
    eLpNorm (radialMeshPull T a f) 2 (radialMeshMeasure T) =
      eLpNorm f 2 (volume.restrict (radialMeshBand a T)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (radialMeshPull_measurable hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have h := radialMesh_lintegral (T := T) (a := a) (hf.enorm.pow_const (2 : ℕ))
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at h
  rw [h]
  congr 1
  apply lintegral_congr
  intro p
  simp_rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [radialMeshPull, norm_smul, Real.norm_of_nonneg (radialMeshWeight_pos p).le, mul_pow, radialMeshWeight,
    Real.sq_sqrt (radialMeshDensity_pos _).le, ENNReal.ofReal_mul (radialMeshDensity_pos _).le]

theorem radialMeshPull_memLp {f : Space3 → ℂ} (hfM : Measurable f)
    (hf : MemLp f 2 (volume.restrict (radialMeshBand a T))) :
    MemLp (radialMeshPull T a f) 2 (radialMeshMeasure T) := by
  rw [memLp_iff, radialMeshPull_eLpNorm hfM]
  exact hf

/-- One normalized product mode in scalar momentum coordinates. The
extension vanishes outside the chart. -/
def radialMeshLocalMode (T a : ℝ) [Fact (0 < T)] (i : RadialMeshIndex) : Space3 → ℂ :=
  Function.extend (Subtype.val : radialMeshBand a T → Space3)
    (fun k => (radialMeshWeight T a (radialMeshCoordinates k))⁻¹ •
      radialMeshProductMode i (radialMeshCoordinates k)) 0

theorem radialMeshLocalMode_measurable (i : RadialMeshIndex) :
    Measurable (radialMeshLocalMode T a i) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_radialMeshBand a T)).measurable_extend
    ((radialMeshWeight_measurable.comp radialMeshCoordinates_measurable).inv.smul
      ((radialMeshProductMode i).continuous.measurable.comp radialMeshCoordinates_measurable))
    measurable_const

theorem radialMeshLocalMode_zero (i : RadialMeshIndex) {k : Space3}
    (hk : k ∉ radialMeshBand a T) : radialMeshLocalMode T a i k = 0 := by
  apply Function.extend_apply'
  rintro ⟨x, rfl⟩
  exact hk x.property

theorem radialMeshLocalMode_point (i : RadialMeshIndex) (p : Angle × AddCircle T) :
    radialMeshLocalMode T a i (radialMeshPoint T a p) =
      (radialMeshWeight T a p)⁻¹ • radialMeshProductMode i p := by
  rw [radialMeshLocalMode, show radialMeshPoint T a p = (⟨radialMeshPoint T a p,
      radialMeshPoint_mem T a p⟩ : radialMeshBand a T).val from rfl,
    Subtype.val_injective.extend_apply, radialMeshCoordinates_point]

theorem radialMeshPull_localMode (i : RadialMeshIndex) :
    radialMeshPull T a (radialMeshLocalMode T a i) = radialMeshProductMode i := by
  funext p
  rw [radialMeshPull, radialMeshLocalMode_point, smul_smul, mul_inv_cancel₀ (radialMeshWeight_pos p).ne',
    one_smul]


omit [Fact (0 < T)] in
theorem radialMesh_eLpNorm_of_supported {f : Space3 → ℂ}
    (h : ∀ k ∉ radialMeshBand a T, f k = 0) :
    eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict (radialMeshBand a T)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_radialMeshBand a T).nullMeasurableSet]
  congr 1
  funext k
  by_cases hk : k ∈ radialMeshBand a T
  · exact (Set.indicator_of_mem hk f).symm
  · rw [Set.indicator_of_notMem hk, h k hk]

theorem radialMeshLocalMode_memLp (i : RadialMeshIndex) :
    MemLp (radialMeshLocalMode T a i) 2 volume := by
  rw [memLp_iff, radialMesh_eLpNorm_of_supported (fun _ => radialMeshLocalMode_zero i),
    ← radialMeshPull_eLpNorm (radialMeshLocalMode_measurable i), radialMeshPull_localMode]
  exact ((radialMeshProductMode i).memLp (p := 2) (μ := radialMeshMeasure T) ℂ)

/-- The coefficient in original Fourier Lebesgue measure. -/
def radialMeshCoefficient (T a : ℝ) [Fact (0 < T)] (f : Space3 → ℂ)
    (i : RadialMeshIndex) : ℂ :=
  ∫ k, conj (radialMeshLocalMode T a i k) * f k

theorem radialMeshCoefficient_pull {f : Space3 → ℂ} (hf : Measurable f) (i : RadialMeshIndex) :
    radialMeshCoefficient T a f i =
      ∫ p, conj (radialMeshProductMode i p) * radialMeshPull T a f p ∂radialMeshMeasure T := by
  let g (k : Space3) := conj (radialMeshLocalMode T a i k) * f k
  have hg : Measurable g := (Complex.continuous_conj.measurable.comp
    (radialMeshLocalMode_measurable i)).mul hf
  have hG : (radialMeshBand a T).indicator g = g := by
    funext k
    by_cases hk : k ∈ radialMeshBand a T
    · exact Set.indicator_of_mem hk g
    · rw [Set.indicator_of_notMem hk]
      simp [g, radialMeshLocalMode_zero i hk]
  change (∫ k, g k) = _
  rw [← hG, integral_indicator (measurableSet_radialMeshBand a T)]
  rw [radialMesh_integral hg.stronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  have hs : radialMeshDensity T (radialMeshLift T a p.2) = radialMeshWeight T a p ^ 2 :=
    (Real.sq_sqrt (radialMeshDensity_pos _).le).symm
  have hn : (↑(radialMeshWeight T a p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radialMeshWeight_pos p).ne'
  dsimp only [g, radialMeshPull]
  rw [radialMeshLocalMode_point, hs]
  simp only [Complex.real_smul, map_mul, Complex.ofReal_pow, Complex.ofReal_inv, map_inv₀,
    Complex.conj_ofReal]
  field_simp

/-- Scalar amplitude of a windowed, Lebesgue-normalized chart mode. -/
def radialMeshWindowMode (T a : ℝ) [Fact (0 < T)] (χ : Space3 → ℝ)
    (i : RadialMeshIndex) : Amp :=
  fun k c => if c = sc then χ k • radialMeshLocalMode T a i k else 0

theorem radialMeshCoefficient_pairAmp (χ : Space3 → ℝ) (z : Amp) (i : RadialMeshIndex) :
    radialMeshCoefficient T a (fun k => χ k • z k sc) i =
      pairAmp (radialMeshWindowMode T a χ i) z := by
  unfold radialMeshCoefficient pairAmp
  apply integral_congr_ae
  refine .of_forall fun k => ?_
  dsimp only
  rw [Finset.sum_eq_single sc]
  · simp [radialMeshWindowMode, Complex.real_smul]
    ring
  · intro c _ hc
    simp [radialMeshWindowMode, hc]
  · simp


/-- Finite local reconstruction with coefficients taken in momentum
Lebesgue measure. -/
def radialMeshLocalReconstruction (T a : ℝ) [Fact (0 < T)] (K : Finset RadialMeshIndex)
    (f : Space3 → ℂ) (k : Space3) : ℂ :=
  ∑ i ∈ K, radialMeshCoefficient T a f i • radialMeshLocalMode T a i k

private theorem radialMeshBasis_truncation {x : Lp ℂ 2 (radialMeshMeasure T)}
    (K : Finset RadialMeshIndex) (i : RadialMeshIndex) :
    (radialMeshProductBasis T).repr
      (x - ∑ j ∈ K, (radialMeshProductBasis T).repr x j • radialMeshProductBasis T j) i =
      if i ∈ K then 0 else (radialMeshProductBasis T).repr x i := by
  simp only [map_sub, map_sum, map_smul, lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply]
  by_cases hi : i ∈ K
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hi]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j hj
      have h : i ≠ j := fun he => hi (he ▸ hj)
      simp [h]

/-- Parseval on a local window in the original scalar Fourier norm,
with exactly the discarded coefficients of the chosen finite cutoff. -/
theorem radialMeshLocal_parseval_measurable {f : Space3 → ℂ} (hfM : Measurable f)
    (hf : MemLp f 2 volume) (hf0 : ∀ k ∉ radialMeshBand a T, f k = 0)
    (K : Finset RadialMeshIndex) :
    lpNorm (fun k => f k - radialMeshLocalReconstruction T a K f k) 2 volume ^ 2 =
      ∑' i, if i ∈ K then 0 else ‖radialMeshCoefficient T a f i‖ ^ 2 := by
  let R := fun k => f k - radialMeshLocalReconstruction T a K f k
  have hRM : Measurable R := hfM.sub (Finset.measurable_sum _ fun i _ => by
    change Measurable (radialMeshCoefficient T a f i • radialMeshLocalMode T a i)
    exact (radialMeshLocalMode_measurable i).const_smul _)
  have hR : MemLp R 2 volume := hf.sub (memLp_finsetSum _ fun i _ => by
    change MemLp (radialMeshCoefficient T a f i • radialMeshLocalMode T a i) 2 volume
    exact (radialMeshLocalMode_memLp i).const_smul _)
  have hR0 (k) (hk : k ∉ radialMeshBand a T) : R k = 0 := by
    simp [R, radialMeshLocalReconstruction, hf0 k hk, radialMeshLocalMode_zero _ hk]
  let hv := radialMeshPull_memLp (T := T) (a := a) hfM (hf.restrict _)
  let hw := radialMeshPull_memLp (T := T) (a := a) hRM (hR.restrict _)
  let b := radialMeshProductBasis T
  let v := hv.toLp _
  let w := hw.toLp _
  have hc (i : RadialMeshIndex) : b.repr v i = radialMeshCoefficient T a f i := by
    rw [radialMeshCoefficient_pull hfM, ← radialMeshProduct_repr hv]
  have hPull (p : Angle × AddCircle T) :
      radialMeshPull T a R p = radialMeshPull T a f p -
        ∑ i ∈ K, radialMeshCoefficient T a f i • radialMeshProductMode i p := by
    simp only [R, radialMeshLocalReconstruction, radialMeshPull, smul_sub, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_comm, ← radialMeshPull, radialMeshPull_localMode]
  have hBasis (i : RadialMeshIndex) :
      (b i : Angle × AddCircle T → ℂ) =ᵐ[radialMeshMeasure T] radialMeshProductMode i := by
    rw [show b i = _ from radialMeshProductBasis_apply i]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _
  have hBoth : w = v - ∑ i ∈ K, b.repr v i • b i := by
    apply Lp.ext
    refine hw.coeFn_toLp.trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    have hs := (Lp.coeFn_finsetSum K (fun i => b.repr v i • b i)).trans
      (eventuallyEq_sum (fun i _ => (Lp.coeFn_smul (b.repr v i) (b i)).trans
        ((hBasis i).const_smul (b.repr v i))))
    filter_upwards [hv.coeFn_toLp, hs] with p hp hsp
    rw [hPull]
    change _ = v p - (∑ i ∈ K, b.repr v i • b i : Lp ℂ 2 (radialMeshMeasure T)) p
    rw [hp, hsp]
    simp only [Finset.sum_apply, Pi.smul_apply, hc]
  have hn : lpNorm R 2 volume = ‖w‖ := by
    rw [Lp.norm_toLp, radialMeshPull_eLpNorm hRM, ← radialMesh_eLpNorm_of_supported hR0, toReal_eLpNorm]
  calc
    _ = ‖w‖ ^ 2 := by rw [← hn]
    _ = ‖b.repr w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
    _ = _ := by
      have hs := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr w)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
      rw [hs]
      apply tsum_congr
      intro i
      rw [hBoth, radialMeshBasis_truncation]
      split
      · simp
      · change ‖b.repr v i‖ ^ 2 = _
        rw [hc]


theorem radialMeshCoefficient_congr_ae {f g : Space3 → ℂ} (h : f =ᵐ[volume] g)
    (i : RadialMeshIndex) : radialMeshCoefficient T a f i = radialMeshCoefficient T a g i :=
  integral_congr_ae (h.mono fun k hk => by simp only [hk])

theorem radialMeshLocal_parseval {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (hf0 : ∀ᵐ k ∂volume, k ∉ radialMeshBand a T → f k = 0) (K : Finset RadialMeshIndex) :
    lpNorm (fun k => f k - radialMeshLocalReconstruction T a K f k) 2 volume ^ 2 =
      ∑' i, if i ∈ K then 0 else ‖radialMeshCoefficient T a f i‖ ^ 2 := by
  let h := hf.aestronglyMeasurable
  let g := (radialMeshBand a T).indicator (h.mk f)
  have hM : Measurable g :=
    h.stronglyMeasurable_mk.measurable.indicator (measurableSet_radialMeshBand a T)
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [h.ae_eq_mk, hf0] with k hk hk0
    by_cases hmem : k ∈ radialMeshBand a T
    · simpa only [g, Set.indicator_of_mem hmem] using hk
    · simpa only [g, Set.indicator_of_notMem hmem] using hk0 hmem
  have hR : radialMeshLocalReconstruction T a K f = radialMeshLocalReconstruction T a K g := by
    funext k
    simp only [radialMeshLocalReconstruction, radialMeshCoefficient_congr_ae hfg]
  rw [hR, show lpNorm (fun k => f k - radialMeshLocalReconstruction T a K g k) 2 volume =
      lpNorm (fun k => g k - radialMeshLocalReconstruction T a K g k) 2 volume from
      congrArg ENNReal.toReal (eLpNorm_congr_ae
        (hfg.mono fun k hk => by simp only [hk]))]
  rw [radialMeshLocal_parseval_measurable hM ((memLp_congr_ae hfg).mp hf)
    (fun k hk => Set.indicator_of_notMem hk _) K]
  simp only [radialMeshCoefficient_congr_ae hfg]

end QG.Scalar.Geometry
