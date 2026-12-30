import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets
import QG.Scalar.Geometry.MassVariation.MassRayCompactHessianKernel
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail

/-! The actual radial continuation supplies the compact-date physical
value and rate norms needed by the completed stationary inverse. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private scalarOnly_position_eq_zero from QG.Scalar.Geometry.Radial.Mesh.RadialStageInstall
open private flatMetricValues freeMetricValues auxValueMap values_affine
  from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private spatialDifferentialWord_add spatialDifferentialWord_pi spatialDirection_const
  spatialDifferentialWord_zero from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private compact_profile_spatial_decay profile_smooth bracket_ge_one
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private radialDecayWeight radialDecayWeight_integrable from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

/-- All fixed ordered spatial derivatives of the actual radial ADM values
are uniformly bounded pointwise in space on a compact date set. -/
theorem continuation_centre_value_spatialWord_bound_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (w : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ x,
      ‖spatialDifferentialWord (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) w x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK w.length
  let B := ‖flatMetricValues‖ + ‖auxValueMap‖ * C
  refine ⟨B,by positivity,fun t ht x => ?_⟩
  obtain ⟨hscalar,hy,_,_,_,hstat,_⟩ := A.lift t
  let a (x : Space3) (q : AuxiliarySlot) := auxiliarySlot (A.a t) q x
  have hfree (x : Space3) : freeMetricValues (A.y t) x = 0 := by
    simp only [freeMetricValues, scalarOnly_position_eq_zero hscalar, Pi.zero_apply,mul_zero]
    rfl
  have he : (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) =
      (fun _ => flatMetricValues) + auxValueMap ∘ a := by
    funext x
    have hv := values_affine hy hy (fun _ => A.a t) 0 x
    dsimp only at hv
    simpa only [zero_smul,add_zero,hfree,Pi.add_apply,Function.comp_apply] using hv
  have hs (q : AuxiliarySlot) (n : ℕ) : ContDiff ℝ n (auxiliarySlot (A.a t) q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 n
  have ha (n : ℕ) : ContDiff ℝ n a := contDiff_pi.mpr fun q => hs q n
  have h₁ : ‖spatialDifferentialWord (fun _ => flatMetricValues) w x‖ ≤ ‖flatMetricValues‖ := by
    cases w with
    | nil => exact le_rfl
    | cons i l =>
      rw [show i :: l = (i :: l).dropLast ++ [(i :: l).getLast (by simp)] from
        (List.dropLast_append_getLast (by simp)).symm]
      simp only [spatialDifferentialWord,List.foldr_append,List.foldr_cons,List.foldr_nil,spatialDirection_const]
      change ‖spatialDifferentialWord (0 : Space3 → ValueCoordinates) ((i :: l).dropLast) x‖ ≤ _
      rw [spatialDifferentialWord_zero, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have h₂ : ‖spatialDifferentialWord a w x‖ ≤ C := by
    rw [spatialDifferentialWord_pi hs]
    exact (pi_norm_le_iff_of_nonneg hC).mpr fun q => (h t ht q w le_rfl).1 x
  rw [he,spatialDifferentialWord_add (fun _ => contDiff_const)
    (fun n => auxValueMap.contDiff.comp (ha n)),spatialDifferentialWord_clm auxValueMap ha, Pi.add_apply,Function.comp_apply]
  exact (norm_add_le _ _).trans (add_le_add h₁
    ((auxValueMap.le_opNorm (spatialDifferentialWord a w x)).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))

private theorem scalarOnly_velocity_eq_zero {y : Amp} (hy : ScalarOnly y) (i j : Axis) :
    velocity y (tt i j) = 0 := by
  have hn := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hy
  funext x
  unfold velocity inverseReal
  have he : (∫ k, cis ⟪k,x⟫_ℝ * (-Complex.I * (y k (tt i j) - realMate y k (tt i j)) /
      Real.sqrt 2)) = ∫ _ : Space3, (0 : ℂ) := by
    apply integral_congr_ae
    filter_upwards [hy, hn] with k hk hnk
    simp [realMate, hk i j, hnk i j]
  rw [he]
  simp

private theorem compact_profile_word_three
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (w : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ q,
      MemLp (spatialDerivative (sliceProfile (A.y t) q) w) 3 volume ∧
        lpNorm (spatialDerivative (sliceProfile (A.y t) q) w) 3 volume ≤ C := by
  obtain ⟨B,hB,h⟩ := compact_profile_spatial_decay A hK w.length
  have hW : MemLp radialDecayWeight 3 (volume : Measure Space3) := by
    apply (integrable_norm_rpow_iff radialDecayWeight_integrable.aestronglyMeasurable (by norm_num) (by norm_num)).mp
    simp only [ENNReal.toReal_ofNat]
    rw [show (fun x => ‖radialDecayWeight x‖ ^ (3 : ℝ)) =
        (fun x => ‖radialDecayWeight x‖) ^ (3 : ℕ) from
      funext fun x => Real.rpow_natCast ‖radialDecayWeight x‖ 3]
    apply radialDecayWeight_integrable.mono' (radialDecayWeight_integrable.aestronglyMeasurable.norm.pow 3)
    apply Filter.Eventually.of_forall
    intro x
    have h₀ : 0 ≤ radialDecayWeight x := by unfold radialDecayWeight; positivity
    have h₁ : radialDecayWeight x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one x))
    rw [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg h₀]
    have h₂ : radialDecayWeight x ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2
    calc
      _ = radialDecayWeight x * radialDecayWeight x ^ 2 := by ring
      _ ≤ radialDecayWeight x * 1 := mul_le_mul_of_nonneg_left h₂ h₀
      _ = radialDecayWeight x := mul_one _
  refine ⟨B * lpNorm radialDecayWeight 3 volume,mul_nonneg hB lpNorm_nonneg,fun t ht q => ?_⟩
  let f := spatialDerivative (sliceProfile (A.y t) q) w
  have hf : Continuous f := (spatial_smooth
    (fun n => contDiff_infty.mp (profile_smooth (A.lift t).2.1 q) n) w 0).continuous
  have hbound (x : Space3) : ‖f x‖ ≤ (B • radialDecayWeight) x := by
    rw [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,radialDecayWeight,← div_eq_mul_inv]
    exact (h t ht q w rfl x).trans
      (div_le_div_of_nonneg_left hB (pow_pos (zero_lt_one.trans_le (bracket_ge_one x)) _)
        (pow_le_pow_right₀ (bracket_ge_one x) (by omega)))
  have hM : MemLp (B • radialDecayWeight) 3 volume := hW.const_smul B
  refine ⟨hM.mono' hf.aestronglyMeasurable (.of_forall hbound),?_⟩
  exact (lpNorm_mono_real hM hbound).trans_eq (by rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hB])

private def entriesToRateCoordinates : (RateIndex → ℝ) →L[ℝ] RateCoordinates :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun u => (DensityRates.ofEntry u).coords
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : (RateIndex → ℝ) →L[ℝ] RateCoordinates)

private def scalarProfileEntry (i : RateIndex) : (Option Axis → ℝ) →L[ℝ] ℝ :=
  match i with
  | .inr (.inr (.inl _)) => ContinuousLinearMap.proj none
  | .inr (.inr (.inr (.inl j))) => ContinuousLinearMap.proj (some j)
  | _ => 0

private def centreRateCoordinates : ((Option Axis → ℝ) × (AuxiliarySlot × Axis → ℝ)) →L[ℝ] RateCoordinates :=
  entriesToRateCoordinates ∘L ContinuousLinearMap.pi fun i =>
    (scalarProfileEntry i).comp (ContinuousLinearMap.fst ℝ _ _) +
      (∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • ContinuousLinearMap.proj l).comp
        (ContinuousLinearMap.snd ℝ _ _)

private theorem centreRateCoordinates_eq
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) =
      centreRateCoordinates ∘ (fun x => ((fun q => sliceProfile (A.y t) q x),
        fun l => partialD (auxiliarySlot (A.a t) l.1) l.2 x)) := by
  obtain ⟨hscalar,hy,_,_,_,hstat,_⟩ := A.lift t
  funext x
  change _ = (DensityRates.ofEntry (fun i =>
    scalarProfileEntry i (fun q => sliceProfile (A.y t) q x) +
      ((∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • ContinuousLinearMap.proj l)
        (fun l => partialD (auxiliarySlot (A.a t) l.1) l.2 x)))).coords
  congr 1
  apply DensityRates.entry_injective
  funext i
  rw [DensityRates.entry_ofEntry, baseDensityRates_eq_free_add hy
    (fun _ hf => ((hstat.regular _ hf).1 1).differentiable one_ne_zero) i,
    congrFun (rateDirection_eq_sum (A.a t) i) x]
  simp only [sum_apply,smul_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;>
    simp [freeMassRate,scalarProfileEntry,sliceProfile,scalarOnly_position_eq_zero hscalar,
      scalarOnly_velocity_eq_zero hscalar,partialD]

private theorem lpNorm_pi_three_le {ι : Type*} [Fintype ι] {f : ι → Function3}
    (hf : ∀ i, MemLp (f i) 3 volume) :
    lpNorm (fun x i => f i x) 3 volume ≤ ∑ i, lpNorm (f i) 3 volume := by
  let F (i : ι) := norm ∘ f i
  have hF (i : ι) : MemLp (F i) 3 volume := (hf i).norm
  have hSum := memLp_finsetSum' Finset.univ (fun i _ => hF i)
  refine (lpNorm_mono_real (f := fun x i => f i x) hSum fun x => ?_).trans ?_
  · have h₀ : 0 ≤ (∑ i, F i) x := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg h₀).mpr
    intro i
    simp only [Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => F j x) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  · refine (lpNorm_sum_le (s := Finset.univ) (fun i _ => hF i) (by norm_num)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => lpNorm_norm (hf i).aestronglyMeasurable _

open private lpNorm_prodMk_le from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousNorm
open private spatialDifferentialWord_prodMk from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

/-- The physical rates of the scalar radial continuation have compact-date
Lebesgue L³ bounds at every fixed ordered spatial derivative. -/
theorem continuation_centre_rate_spatialWord_bound_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (w : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      lpNorm (spatialDifferentialWord (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords) w)
        3 volume ≤ C := by
  obtain ⟨B,hB,h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK (w.length+1)
  obtain ⟨D,hD,hProfile⟩ := compact_profile_word_three A hK w
  let C := ‖centreRateCoordinates‖ * ((Fintype.card (Option Axis) : ℝ) * D +
    (Fintype.card (AuxiliarySlot × Axis) : ℝ) * B)
  refine ⟨C,by positivity,fun t ht => ?_⟩
  let f (x : Space3) (q : Option Axis) := sliceProfile (A.y t) q x
  let g (x : Space3) (l : AuxiliarySlot × Axis) := partialD (auxiliarySlot (A.a t) l.1) l.2 x
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  have hfs (q : Option Axis) (n : ℕ) : ContDiff ℝ n (sliceProfile (A.y t) q) :=
    contDiff_infty.mp (profile_smooth hy q) n
  have hgs (l : AuxiliarySlot × Axis) (n : ℕ) :
      ContDiff ℝ n (partialD (auxiliarySlot (A.a t) l.1) l.2) :=
    partialD_smooth ((hstat.regular _ (auxiliarySlot_mem (A.a t) l.1)).1 (n+1)) l.2
  have hf (n : ℕ) : ContDiff ℝ n f := contDiff_pi.mpr fun q => hfs q n
  have hg (n : ℕ) : ContDiff ℝ n g := contDiff_pi.mpr fun l => hgs l n
  have hAux (l : AuxiliarySlot × Axis) :
      let row := spatialDifferentialWord (partialD (auxiliarySlot (A.a t) l.1) l.2) w
      MemLp row 3 volume ∧ lpNorm row 3 volume ≤ B := by
    simpa only [spatialDifferentialWord_real, spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil] using
      (h t ht l.1 (w ++ [l.2]) (by simp)).2.2 (by simp) |>.2
  have hfM : MemLp (spatialDifferentialWord f w) 3 volume := by
    rw [spatialDifferentialWord_pi hfs]
    exact MemLp.of_eval fun q => (hProfile t ht q).1
  have hgM : MemLp (spatialDifferentialWord g w) 3 volume := by
    rw [spatialDifferentialWord_pi hgs]
    exact MemLp.of_eval fun l => (hAux l).1
  have hfBound : lpNorm (spatialDifferentialWord f w) 3 volume ≤ (Fintype.card (Option Axis) : ℝ) * D := by
    rw [spatialDifferentialWord_pi hfs]
    exact (lpNorm_pi_three_le (fun q => (hProfile t ht q).1)).trans
      ((Finset.sum_le_sum fun q _ => (hProfile t ht q).2).trans_eq (by simp))
  have hgBound : lpNorm (spatialDifferentialWord g w) 3 volume ≤
      (Fintype.card (AuxiliarySlot × Axis) : ℝ) * B := by
    rw [spatialDifferentialWord_pi hgs]
    exact (lpNorm_pi_three_le (fun l => (hAux l).1)).trans
      ((Finset.sum_le_sum fun l _ => (hAux l).2).trans_eq (by simp))
  let u (x : Space3) := (spatialDifferentialWord f w x,spatialDifferentialWord g w x)
  have hu : MemLp u 3 volume := MemLp.of_fst_snd ⟨hfM,hgM⟩
  have hb := lpNorm_mono_real (f := centreRateCoordinates ∘ u) (hu.norm.const_mul ‖centreRateCoordinates‖)
    (fun x => centreRateCoordinates.le_opNorm (u x))
  rw [centreRateCoordinates_eq A t,spatialDifferentialWord_clm centreRateCoordinates
    (fun n => (hf n).prodMk (hg n)),spatialDifferentialWord_prodMk hf hg]
  change lpNorm (centreRateCoordinates ∘ u) 3 volume ≤ C
  refine hb.trans ?_
  change lpNorm (‖centreRateCoordinates‖ • (norm ∘ u)) 3 volume ≤ C
  rw [lpNorm_const_smul, coe_nnnorm,Real.norm_of_nonneg (norm_nonneg centreRateCoordinates)]
  change ‖centreRateCoordinates‖ * lpNorm (fun x => ‖u x‖) 3 volume ≤ C
  rw [lpNorm_norm hu.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left ((lpNorm_prodMk_le hfM hgM).trans (add_le_add hfBound hgBound))
    (norm_nonneg _)

/-- The actual compact-date continuation has one inverse bound in the
completion of the eight auxiliary Dirichlet slots at order six. -/
theorem continuation_centre_uniform_strong_inverse_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ T₆ : (AuxiliarySlot → ScalarCompletion 6) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion 6),
      (∀ z, strongAuxiliaryForget (T₆ z) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget z)) ∧
      ‖T₆.symm.toContinuousLinearMap‖ ≤ C :=
  continuation_centre_uniform_strong_inverse_of_value_rate_bounds A hK
    (continuation_centre_value_spatialWord_bound_on_compact A hK)
    (continuation_centre_rate_spatialWord_bound_on_compact A hK)

end QG.Scalar.Geometry.Dirichlet
