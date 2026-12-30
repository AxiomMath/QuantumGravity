import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Haar orientation of a momentum coefficient with a supplied internal rotation action. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel
open scoped ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

/-- Lebesgue measure on the common momentum ball. -/
abbrev bindingHaarMomentumMeasure (r : ℝ) : Measure Space3 :=
  (volume : Measure Space3).restrict (Metric.ball 0 r)

abbrev BindingHaarMomentumL2 (K : Type*) [NormedAddCommGroup K] (r : ℝ) :=
  Lp K 2 (bindingHaarMomentumMeasure r)

abbrev BindingHaarFrameL2 (K : Type*) [NormedAddCommGroup K] (r : ℝ) :=
  Lp K 2 (vacancyMomentumFrameReference r)

open private vacancyMomentumFrameRotation_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift

private theorem bindingHaarFst_preserving (r : ℝ) :
    MeasurePreserving Prod.fst (vacancyMomentumFrameReference r) (bindingHaarMomentumMeasure r) :=
  measurePreserving_fst

/-- The measurable indicator on a Hilbert-valued or scalar coefficient. -/
def bindingHaarIndicator {A K : Type*} [MeasurableSpace A] [NormedAddCommGroup K]
    {μ : Measure A} {M : Set A} (hM : MeasurableSet M) (f : Lp K 2 μ) : Lp K 2 μ :=
  ((Lp.memLp f).indicator hM.nullMeasurableSet).toLp (M.indicator f)

theorem bindingHaarIndicator_ae {A K : Type*} [MeasurableSpace A] [NormedAddCommGroup K]
    {μ : Measure A} {M : Set A} (hM : MeasurableSet M) (f : Lp K 2 μ) :
    bindingHaarIndicator hM f =ᵐ[μ] M.indicator f :=
  MemLp.coeFn_toLp _

section Lift

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
variable (ρ : VacancySO3 →* (K ≃ₗᵢ[ℂ] K))
variable (hρ : ∀ x : K, Continuous fun g : VacancySO3 => ρ g x)
variable {r : ℝ}

include hρ in
private theorem bindingHaarAction_continuous : Continuous (fun a : VacancySO3 × K => ρ a.1 a.2) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hOrbit : Continuous (fun b : VacancySO3 × K => ρ b.1 a.2) :=
    (hρ a.2).comp continuous_fst
  filter_upwards [Metric.continuousAt_iff'.mp hOrbit.continuousAt (ε / 2) (half_pos hε),
    Metric.continuousAt_iff'.mp continuous_snd.continuousAt (ε / 2) (half_pos hε)]
    with b hb₁ hb₂
  calc
    dist (ρ b.1 b.2) (ρ a.1 a.2) ≤ dist (ρ b.1 b.2) (ρ b.1 a.2) +
        dist (ρ b.1 a.2) (ρ a.1 a.2) := dist_triangle _ _ _
    _ = dist b.2 a.2 + dist (ρ b.1 a.2) (ρ a.1 a.2) := by rw [(ρ b.1).dist_map]
    _ < ε / 2 + ε / 2 := add_lt_add hb₂ hb₁
    _ = ε := add_halves ε

/-- Write the fibre vector in a frame of the given proper rotation. -/
def bindingHaarWave (f : Space3 → K) (z : Space3 × VacancySO3) : K :=
  ρ z.2⁻¹ (f z.1)

private theorem bindingHaarWave_congr {f g : Space3 → K}
    (h : f =ᵐ[bindingHaarMomentumMeasure r] g) :
    bindingHaarWave ρ f =ᵐ[vacancyMomentumFrameReference r] bindingHaarWave ρ g := by
  filter_upwards [(bindingHaarFst_preserving r).quasiMeasurePreserving.ae h] with z hz
  exact congrArg (ρ z.2⁻¹) hz

include hρ in
private theorem bindingHaarWave_aestronglyMeasurable (f : BindingHaarMomentumL2 K r) :
    AEStronglyMeasurable (bindingHaarWave ρ f) (vacancyMomentumFrameReference r) := by
  have hf := ((Lp.memLp f).comp_measurePreserving (bindingHaarFst_preserving r)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun z : Space3 × VacancySO3 => z.2⁻¹)
      (vacancyMomentumFrameReference r) := measurable_snd.inv.aestronglyMeasurable
  exact (bindingHaarAction_continuous ρ hρ).comp_aestronglyMeasurable (hg.prodMk hf)

include hρ in
private theorem bindingHaarWave_eLpNorm (f : BindingHaarMomentumL2 K r) :
    eLpNorm (bindingHaarWave ρ f) 2 (vacancyMomentumFrameReference r) =
      eLpNorm f 2 (bindingHaarMomentumMeasure r) := by
  have hf := (Lp.memLp f).comp_measurePreserving (bindingHaarFst_preserving r)
  exact (eLpNorm_congr_norm_ae (bindingHaarWave_aestronglyMeasurable ρ hρ f)
    hf.aestronglyMeasurable (Eventually.of_forall fun z => (ρ z.2⁻¹).norm_map (f z.1))).trans
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (bindingHaarFst_preserving r))

include hρ in
private theorem bindingHaarWave_memLp (f : BindingHaarMomentumL2 K r) :
    MemLp (bindingHaarWave ρ f) 2 (vacancyMomentumFrameReference r) :=
  (bindingHaarWave_eLpNorm ρ hρ f).trans_lt (Lp.memLp f).eLpNorm_lt_top

/-- The Haar orientation lift is a complex linear isometry on the whole momentum-ball space. -/
def bindingHaarLift : BindingHaarMomentumL2 K r →ₗᵢ[ℂ] BindingHaarFrameL2 K r where
  toFun f := (bindingHaarWave_memLp ρ hρ f).toLp (bindingHaarWave ρ f)
  map_add' f g := by
    let hf := bindingHaarWave_memLp ρ hρ f
    let hg := bindingHaarWave_memLp ρ hρ g
    change (bindingHaarWave_memLp ρ hρ (f + g)).toLp _ = hf.toLp _ + hg.toLp _
    rw [← MemLp.toLp_add hf hg]
    apply MemLp.toLp_congr
    filter_upwards [bindingHaarWave_congr ρ (Lp.coeFn_add f g)] with z hz
    rw [hz]
    exact map_add (ρ z.2⁻¹) _ _
  map_smul' a f := by
    let hf := bindingHaarWave_memLp ρ hρ f
    change (bindingHaarWave_memLp ρ hρ (a • f)).toLp _ = a • hf.toLp _
    rw [← MemLp.toLp_const_smul a hf]
    apply MemLp.toLp_congr
    filter_upwards [bindingHaarWave_congr ρ (Lp.coeFn_smul a f)] with z hz
    rw [hz]
    exact map_smul (ρ z.2⁻¹) _ _
  norm_map' f := by
    change ‖(bindingHaarWave_memLp ρ hρ f).toLp (bindingHaarWave ρ f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, bindingHaarWave_eLpNorm ρ hρ]

/-- The almost everywhere representative on momentum Lebesgue measure times probability Haar. -/
theorem bindingHaarLift_ae (f : BindingHaarMomentumL2 K r) :
    bindingHaarLift ρ hρ f =ᵐ[vacancyMomentumFrameReference r] bindingHaarWave ρ f :=
  MemLp.coeFn_toLp (bindingHaarWave_memLp ρ hρ f)

/-- Every measurable momentum mask is preserved exactly. -/
theorem bindingHaarLift_momentumCut {M : Set Space3} (hM : MeasurableSet M)
    (f : BindingHaarMomentumL2 K r) :
    bindingHaarLift ρ hρ (bindingHaarIndicator hM f) =
      bindingHaarIndicator (measurable_fst hM) (bindingHaarLift ρ hρ f) := by
  apply Lp.ext
  filter_upwards [bindingHaarLift_ae ρ hρ (bindingHaarIndicator hM f),
    bindingHaarWave_congr ρ (bindingHaarIndicator_ae hM f),
    bindingHaarIndicator_ae (measurable_fst hM) (bindingHaarLift ρ hρ f),
    bindingHaarLift_ae ρ hρ f] with z hLiftCut hWaveCut hCut hLift
  rw [hLiftCut, hWaveCut, hCut]
  by_cases hz : z.1 ∈ M <;> simp [bindingHaarWave, hz, hLift]

private theorem bindingHaarMomentumRotation_preserving (r : ℝ) (R : VacancyRotation) :
    MeasurePreserving R.val.symm (bindingHaarMomentumMeasure r) (bindingHaarMomentumMeasure r) := by
  have hPre : R.val.symm ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
    ext p
    simp [Metric.mem_ball, dist_zero_right]
  have hBall : MeasurableSet (Metric.ball (0 : Space3) r) := Metric.isOpen_ball.measurableSet
  have h := R.val.symm.measurePreserving.restrict_preimage hBall
  rw [hPre] at h
  exact h

/-- Rotate the momentum and apply the internal unitary to the input coefficient. -/
def bindingHaarMomentumRotation (R : VacancyRotation) :
    BindingHaarMomentumL2 K r →ₗ[ℂ] BindingHaarMomentumL2 K r :=
  ((ρ (vacancySpatialRotationMatrix R)).toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ
    2 (bindingHaarMomentumMeasure r)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ R.val.symm (bindingHaarMomentumRotation_preserving r R)).toLinearMap

theorem bindingHaarMomentumRotation_ae (R : VacancyRotation) (f : BindingHaarMomentumL2 K r) :
    bindingHaarMomentumRotation ρ R f =ᵐ[bindingHaarMomentumMeasure r]
      fun p => ρ (vacancySpatialRotationMatrix R) (f (R.val.symm p)) := by
  let L := (ρ (vacancySpatialRotationMatrix R)).toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [L.coeFn_compLp
      (Lp.compMeasurePreserving R.val.symm (bindingHaarMomentumRotation_preserving r R) f),
    Lp.coeFn_compMeasurePreserving f (bindingHaarMomentumRotation_preserving r R)]
    with p hF hR
  change (L.compLp (Lp.compMeasurePreserving R.val.symm
    (bindingHaarMomentumRotation_preserving r R) f)) p = L (f (R.val.symm p))
  rw [hF, hR]
  rfl

/-- On oriented coefficients a rotation acts by inverse pullback on momentum and frame. -/
def bindingHaarFrameRotation (R : VacancyRotation) :
    BindingHaarFrameL2 K r →ₗᵢ[ℂ] BindingHaarFrameL2 K r :=
  Lp.compMeasurePreservingₗᵢ ℂ (vacancyMomentumFrameRotation R).symm
    (vacancyMomentumFrameRotation_preserving r R).symm

theorem bindingHaarFrameRotation_ae (R : VacancyRotation) (f : BindingHaarFrameL2 K r) :
    bindingHaarFrameRotation R f =ᵐ[vacancyMomentumFrameReference r]
      f ∘ (vacancyMomentumFrameRotation R).symm :=
  Lp.coeFn_compMeasurePreserving f _

/-- The Haar orientation lift intertwines the two rotation actions. -/
theorem bindingHaarLift_rotation (R : VacancyRotation) (f : BindingHaarMomentumL2 K r) :
    bindingHaarLift ρ hρ (bindingHaarMomentumRotation ρ R f) =
      bindingHaarFrameRotation R (bindingHaarLift ρ hρ f) := by
  let h := vacancySpatialRotationMatrix R
  let e := vacancyMomentumFrameRotation R
  have hRep := (vacancyMomentumFrameRotation_preserving r R).symm.quasiMeasurePreserving.ae
    (bindingHaarLift_ae ρ hρ f)
  apply Lp.ext
  filter_upwards [bindingHaarLift_ae ρ hρ (bindingHaarMomentumRotation ρ R f),
    bindingHaarWave_congr ρ (bindingHaarMomentumRotation_ae ρ R f),
    bindingHaarFrameRotation_ae R (bindingHaarLift ρ hρ f), hRep] with z hL hW hPull hRep
  change (bindingHaarLift ρ hρ f) (e.symm z) = bindingHaarWave ρ f (e.symm z) at hRep
  rw [hL, hW, hPull, Function.comp_apply, hRep]
  change ρ z.2⁻¹ (ρ h (f (R.val.symm z.1))) = ρ (h⁻¹ * z.2)⁻¹ (f (R.val.symm z.1))
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

end Lift

section Coordinates

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {r : ℝ}

/-- Project to one scalar coefficient at each momentum and frame. -/
def bindingHaarCoordinate (v : K) : BindingHaarFrameL2 K r →L[ℂ] VacancyMomentumFrameL2 r :=
  (innerSL ℂ v).compLpL 2 (vacancyMomentumFrameReference r)

theorem bindingHaarCoordinate_ae (v : K) (f : BindingHaarFrameL2 K r) :
    bindingHaarCoordinate v f =ᵐ[vacancyMomentumFrameReference r] fun z => ⟪v, f z⟫_ℂ :=
  (innerSL ℂ v).coeFn_compLpL f

theorem bindingHaarCoordinate_momentumCut (v : K) {M : Set Space3} (hM : MeasurableSet M)
    (f : BindingHaarFrameL2 K r) :
    bindingHaarCoordinate v (bindingHaarIndicator (measurable_fst hM) f) =
      vacancyMomentumFrameCut hM (bindingHaarCoordinate v f) := by
  apply Lp.ext
  filter_upwards [bindingHaarCoordinate_ae v (bindingHaarIndicator (measurable_fst hM) f),
    bindingHaarIndicator_ae (measurable_fst hM) f,
    vacancyMomentumFrameCut_ae hM (bindingHaarCoordinate v f),
    bindingHaarCoordinate_ae v f] with z hCoord hCut hScalarCut hScalar
  rw [hCoord, hCut, hScalarCut]
  by_cases hz : z.1 ∈ M <;> simp [hz, hScalar]

theorem bindingHaarCoordinate_rotation (v : K) (R : VacancyRotation) (f : BindingHaarFrameL2 K r) :
    bindingHaarCoordinate v (bindingHaarFrameRotation R f) =
      vacancyMomentumFrameCoefficientRotation R (bindingHaarCoordinate v f) := by
  let e := vacancyMomentumFrameRotation R
  have hRep := (vacancyMomentumFrameRotation_preserving r R).symm.quasiMeasurePreserving.ae
    (bindingHaarCoordinate_ae v f)
  apply Lp.ext
  filter_upwards [bindingHaarCoordinate_ae v (bindingHaarFrameRotation R f),
    bindingHaarFrameRotation_ae R f,
    vacancyMomentumFrameCoefficientRotation_ae R (bindingHaarCoordinate v f), hRep]
    with z hCoord hRot hScalarRot hRep
  change bindingHaarCoordinate v f (e.symm z) = ⟪v, f (e.symm z)⟫_ℂ at hRep
  rw [hCoord, hRot, hScalarRot, Function.comp_apply, Function.comp_apply, hRep]

private theorem bindingHaar_lp_norm_sq {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f : lp E 2) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
    (lp.norm_rpow_eq_tsum (by norm_num) f)

private theorem bindingHaar_frame_enorm_sq {E : Type*} [NormedAddCommGroup E]
    (f : BindingHaarFrameL2 E r) :
    ‖f‖ₑ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(vacancyMomentumFrameReference r) := by
  have hPow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast a 2
  rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat]
  simpa only [hPow] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := ⇑f)
      (μ := vacancyMomentumFrameReference r) (by norm_num : (0 : ℝ) < 2)).symm

private theorem bindingHaar_basis_parseval (b : HilbertBasis ι ℂ K) (x : K) :
    (∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2) = ‖x‖ₑ ^ 2 := by
  have hs : Summable fun i => ‖b.repr x i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      ((lp.memℓp (b.repr x)).summable (by norm_num))
  have h := (congrArg ENNReal.ofReal (bindingHaar_lp_norm_sq (b.repr x))).trans
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs)
  simpa only [b.repr_apply_apply, b.repr.norm_map, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    using h.symm

variable [Countable ι]

private theorem bindingHaarCoordinate_hasSum (b : HilbertBasis ι ℂ K) (f : BindingHaarFrameL2 K r) :
    HasSum (fun i => ‖bindingHaarCoordinate (b i) f‖ ^ 2) (‖f‖ ^ 2) := by
  have hm (i : ι) :
      AEMeasurable (fun z => ‖bindingHaarCoordinate (b i) f z‖ₑ ^ (2 : ℕ))
        (vacancyMomentumFrameReference r) :=
    (Lp.aestronglyMeasurable (bindingHaarCoordinate (b i) f)).enorm.pow_const _
  have h : (∑' i, ‖bindingHaarCoordinate (b i) f‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := calc
    _ = ∑' i, ∫⁻ z, ‖bindingHaarCoordinate (b i) f z‖ₑ ^ (2 : ℕ)
        ∂(vacancyMomentumFrameReference r) :=
      tsum_congr fun i => bindingHaar_frame_enorm_sq (bindingHaarCoordinate (b i) f)
    _ = ∫⁻ z, ∑' i, ‖bindingHaarCoordinate (b i) f z‖ₑ ^ (2 : ℕ)
        ∂(vacancyMomentumFrameReference r) := (lintegral_tsum hm).symm
    _ = ∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) ∂(vacancyMomentumFrameReference r) := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => bindingHaarCoordinate_ae (b i) f)] with z hz
      exact (tsum_congr fun i => by rw [hz i]).trans (bindingHaar_basis_parseval b (f z))
    _ = ‖f‖ₑ ^ 2 := (bindingHaar_frame_enorm_sq f).symm
  have hfin : (∑' i, ‖bindingHaarCoordinate (b i) f‖ₑ ^ 2) ≠ ∞ := by rw [h]; simp
  have hs := ENNReal.hasSum_toReal (f := fun i => ‖bindingHaarCoordinate (b i) f‖ₑ ^ 2) hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => by simp), h] at hs
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hs

/-- A countable Hilbert basis gives square-summable scalar frame coefficients. -/
def bindingHaarCoordinates (b : HilbertBasis ι ℂ K) :
    BindingHaarFrameL2 K r →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 r) 2 where
  toFun f := ⟨fun i => bindingHaarCoordinate (b i) f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat] using
      (bindingHaarCoordinate_hasSum b f).summable)⟩
  map_add' f g := lp.ext (funext fun i => (bindingHaarCoordinate (b i)).map_add f g)
  map_smul' a f := lp.ext (funext fun i => (bindingHaarCoordinate (b i)).map_smul a f)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((bindingHaar_lp_norm_sq _).trans (bindingHaarCoordinate_hasSum b f).tsum_eq)

variable (ρ : VacancySO3 →* (K ≃ₗᵢ[ℂ] K))
variable (hρ : ∀ x : K, Continuous fun g : VacancySO3 => ρ g x)

/-- The oriented input expressed in the scalar coefficient space used by vacancy frames. -/
def bindingHaarScalarLift (b : HilbertBasis ι ℂ K) :
    BindingHaarMomentumL2 K r →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 r) 2 :=
  (bindingHaarCoordinates b).comp (bindingHaarLift ρ hρ)

theorem bindingHaarScalarLift_ae (b : HilbertBasis ι ℂ K) (f : BindingHaarMomentumL2 K r) (i : ι) :
    bindingHaarScalarLift ρ hρ b f i =ᵐ[vacancyMomentumFrameReference r]
      fun z => ⟪b i, ρ z.2⁻¹ (f z.1)⟫_ℂ := by
  filter_upwards [bindingHaarCoordinate_ae (b i) (bindingHaarLift ρ hρ f),
    bindingHaarLift_ae ρ hρ f] with z hz hw
  rw [hw] at hz
  exact hz

theorem bindingHaarScalarLift_momentumCut (b : HilbertBasis ι ℂ K) {M : Set Space3}
    (hM : MeasurableSet M) (f : BindingHaarMomentumL2 K r) (i : ι) :
    bindingHaarScalarLift ρ hρ b (bindingHaarIndicator hM f) i =
      vacancyMomentumFrameCut hM (bindingHaarScalarLift ρ hρ b f i) := by
  change bindingHaarCoordinate (b i) (bindingHaarLift ρ hρ (bindingHaarIndicator hM f)) = _
  rw [bindingHaarLift_momentumCut]
  exact bindingHaarCoordinate_momentumCut (b i) hM _

theorem bindingHaarScalarLift_rotation (b : HilbertBasis ι ℂ K) (R : VacancyRotation)
    (f : BindingHaarMomentumL2 K r) (i : ι) :
    bindingHaarScalarLift ρ hρ b (bindingHaarMomentumRotation ρ R f) i =
      vacancyMomentumFrameCoefficientRotation R (bindingHaarScalarLift ρ hρ b f i) := by
  change bindingHaarCoordinate (b i) (bindingHaarLift ρ hρ (bindingHaarMomentumRotation ρ R f)) = _
  rw [bindingHaarLift_rotation]
  exact bindingHaarCoordinate_rotation (b i) R _

end Coordinates

end QG.Scalar.Binding
