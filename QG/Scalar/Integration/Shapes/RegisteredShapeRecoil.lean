import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

/-! Continuous guarded recoil reads before realization of the registered system. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Packed)
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral keyIntegral_memLp)
open QG.Scalar.Microscopic.PhysicalPackedRadialBudget (keyIntegral_norm_sum_sq_le)
open Records.RotorFubini (ae_memLp_fibreSection)
open private frameMomentum positiveMeasure guarded guarded_memLp reorderRecoil_preserving
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private keyIntegrable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {μ : Measure Mat3}
  [IsProbabilityMeasure μ]

private abbrev RecoilInput (x : Realized c) (μ : Measure Mat3) :=
  Lp x.H.E 2 (μ.prod (volume : Measure Four))

private theorem guarded_norm_le (s : IdleLaw.Setting)
    (R : Lp x.H.E 2 (μ.prod (volume : Measure Four))) :
    ‖(guarded_memLp (s := s) (Lp.memLp R)).toLp (guarded s R)‖ ≤ ‖R‖ := by
  let ν := frameMomentum μ
  let reorder (q : (Mat3 × Space3) × ℝ) : Mat3 × Four := (q.1.1,q.2,q.1.2)
  have hp : MeasurePreserving reorder (ν.prod (volume : Measure ℝ)) (μ.prod volume) :=
    reorderRecoil_preserving μ
  rw [Lp.norm_toLp, Lp.norm_def R]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top R)
  calc
    _ ≤ eLpNorm (guarded s R) 2 (ν.prod (volume : Measure ℝ)) :=
      eLpNorm_mono_measure _ (Measure.prod_mono (le_refl ν) Measure.restrict_le_self)
    _ ≤ eLpNorm (R ∘ reorder) 2 (ν.prod (volume : Measure ℝ)) := by
      have hguard : AEStronglyMeasurable (guarded s R) (ν.prod (volume : Measure ℝ)) := by
        exact ((Lp.memLp R).comp_measurePreserving hp).aestronglyMeasurable.indicator
          (measurable_fst.snd.norm measurableSet_Iic)
      apply eLpNorm_mono hguard
      intro q
      by_cases h : ‖q.1.2‖ ≤ r s.1 ^ (3/4 : ℝ) <;> simp [guarded, h, reorder]
    _ = _ := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable R) hp

private theorem ae_guardReorder (μ : Measure Mat3) [IsProbabilityMeasure μ]
    {E : Mat3 × Four → Prop} (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), E q) :
    ∀ᵐ q ∂(frameMomentum μ).prod positiveMeasure, E (q.1.1, q.2, q.1.2) := by
  have hm := (reorderRecoil_preserving μ).quasiMeasurePreserving.ae h
  have hr := Measure.prod_restrict (μ := frameMomentum μ) (ν := (volume : Measure ℝ))
    univ (Ioi (0 : ℝ))
  rw [Measure.restrict_univ] at hr
  rw [hr]
  exact ae_restrict_of_ae hm

private def recoilClass (p : Packed s) (j : Fin p.n)
    (hk : MemLp (p.key j) 2 positiveMeasure) (R : RecoilInput x μ) :
    Lp x.H.E 2 (frameMomentum μ) :=
  (keyIntegral_memLp hk (guarded_memLp (s := s) (Lp.memLp R))).toLp
    (fun q => keyIntegral (p.key j) (fun η => guarded s R (q, η)))

private theorem recoilClass_ae (p : Packed s) (j : Fin p.n)
    (hk : MemLp (p.key j) 2 positiveMeasure) (R : RecoilInput x μ) :
    ∀ᵐ q ∂frameMomentum μ, recoilClass p j hk R q =
      keyIntegral (p.key j) (fun η => guarded s R (q, η)) :=
  (keyIntegral_memLp hk (guarded_memLp (s := s) (Lp.memLp R))).coeFn_toLp

private theorem recoilClass_add (p : Packed s) (j : Fin p.n)
    (hk : MemLp (p.key j) 2 positiveMeasure) (U V : RecoilInput x μ) :
    recoilClass p j hk (U + V) = recoilClass p j hk U + recoilClass p j hk V := by
  have hU := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp U))
  have hV := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp V))
  have hAdd := Measure.ae_ae_of_ae_prod (ae_guardReorder μ (Lp.coeFn_add U V))
  apply Lp.ext
  filter_upwards [recoilClass_ae p j hk (U + V),
    recoilClass_ae p j hk U,
    recoilClass_ae p j hk V,
    Lp.coeFn_add (recoilClass p j hk U) (recoilClass p j hk V), hU, hV, hAdd] with
    gk hSum hLeft hRight hResult hu hv ha
  rw [hSum, hResult, Pi.add_apply, hLeft, hRight]
  simp only [keyIntegral]
  rw [← integral_add (keyIntegrable hk hu) (keyIntegrable hk hv)]
  apply integral_congr_ae
  filter_upwards [ha] with η hη
  have he := hη
  change (U + V) (gk.1,η,gk.2) = U (gk.1,η,gk.2) + V (gk.1,η,gk.2) at he
  by_cases hcut : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, hcut, ite_true, he, smul_add]
  · simp only [guarded, hcut, ite_false, smul_zero, add_zero]

private theorem recoilClass_smul (p : Packed s) (j : Fin p.n)
    (hk : MemLp (p.key j) 2 positiveMeasure) (α : ℂ) (U : RecoilInput x μ) :
    recoilClass p j hk (α • U) = α • recoilClass p j hk U := by
  have hSmul := Measure.ae_ae_of_ae_prod (ae_guardReorder μ (Lp.coeFn_smul α U))
  apply Lp.ext
  filter_upwards [recoilClass_ae p j hk (α • U),
    recoilClass_ae p j hk U,
    Lp.coeFn_smul α (recoilClass p j hk U), hSmul] with gk hScaled hInput hResult ha
  rw [hScaled, hResult, Pi.smul_apply, hInput]
  simp only [keyIntegral]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ha] with η hη
  change (α • U) (gk.1,η,gk.2) = α • U (gk.1,η,gk.2) at hη
  by_cases hcut : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, hcut, ite_true, hη, smul_comm (conj (p.key j η)) α]
  · simp only [guarded, hcut, ite_false, smul_zero]

/-- The original guarded key integrals define continuous linear reads.
Their summed squared norms cost at most one input squared norm. -/
theorem exists_recoil (x : Realized c) (p : Packed s) (hk : ∀ j, MemLp (p.key j) 2 volume) :
    ∃ T : Fin p.n → Lp x.H.E 2 (μ.prod (volume : Measure Four)) →L[ℂ]
      Lp x.H.E 2 (μ.prod (volume : Measure Space3)),
      (∀ R, (∑ j, ‖T j R‖ ^ 2) ≤ ‖R‖ ^ 2) ∧
      ∀ j R, ∀ᵐ q ∂μ.prod (volume : Measure Space3),
        T j R q = keyIntegral (p.key j) (fun η => guarded s R (q, η)) := by
  have hkey (j : Fin p.n) : MemLp (p.key j) 2 positiveMeasure := (hk j).restrict _
  have hBudget (R : RecoilInput x μ) :
      ∑ j, ‖recoilClass p j (hkey j) R‖ ^ 2 ≤ ‖R‖ ^ 2 :=
    (keyIntegral_norm_sum_sq_le p.key hkey (fun j k => by
      by_cases h : j = k <;> simp only [p.unit, h, ite_true, ite_false])
      (guarded_memLp (s := s) (Lp.memLp R))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (guarded_norm_le s R) 2)
  let L (j : Fin p.n) : RecoilInput x μ →ₗ[ℂ] Lp x.H.E 2 (frameMomentum μ) :=
    { toFun := recoilClass p j (hkey j)
      map_add' := recoilClass_add p j (hkey j)
      map_smul' := recoilClass_smul p j (hkey j) }
  let T (j : Fin p.n) := (L j).mkContinuous 1 fun R => by
    rw [one_mul]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖recoilClass p k (hkey k) R‖)
      (Finset.mem_univ j)).trans (hBudget R)
  exact ⟨T, hBudget, fun j R => recoilClass_ae p j (hkey j) R⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
