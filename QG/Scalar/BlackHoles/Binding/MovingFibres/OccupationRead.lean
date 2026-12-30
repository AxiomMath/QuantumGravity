import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Realize the travelling wave with the canonical Lebesgue-and-counting
occupation measure, including its zero-particle atom. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.Canonical.ReserveFibre QG.Boson
open scoped Classical ENNReal

namespace QG.Scalar.Binding.OccupationRead

open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

local instance : MeasurableSingletonClass QG.ScalarModel.Component where
  measurableSet_singleton
    | .inl ij => by
      simpa only [Set.image_singleton] using (measurableSet_singleton ij).inl_image
    | .inr u => by
      simpa only [Set.image_singleton] using (measurableSet_singleton u).inr_image

private theorem measurable_sigmaBranch (n : ℕ) :
    Measurable (Sigma.mk (β := fun l => Shell l × Spins l) n) :=
  measurable_iff_comap_le.mpr (MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le _ n))

private def branch (i : WaveIndex) (k : Shell i.1) : Occupation := ⟨i.1, k, i.2⟩

private theorem branch_measurableEmbedding (i : WaveIndex) :
    MeasurableEmbedding (branch i) := by
  refine ⟨?_, (measurable_sigmaBranch i.1).comp (measurable_id.prodMk measurable_const), ?_⟩
  · intro k l h
    exact congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
  · intro A hA
    change MeasurableSet[⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance] (branch i '' A)
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    change MeasurableSet (Sigma.mk n ⁻¹' (branch i '' A))
    by_cases h : n = i.1
    · subst n
      have he : Sigma.mk i.1 ⁻¹' (branch i '' A) = A ×ˢ {i.2} := by
        ext ⟨k, σ⟩
        simp [branch, and_left_comm, eq_comm]
      rw [he]
      exact hA.prod (measurableSet_singleton _)
    · have he : Sigma.mk n ⁻¹' (branch i '' A) = ∅ := by
        ext v
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨k, _, hk⟩
        exact h (congrArg Sigma.fst hk).symm
      rw [he]
      exact MeasurableSet.empty

private theorem occupationMeasure_eq :
    occupationMeasure = Measure.sum (fun i : WaveIndex => Measure.map (branch i) (waveMeasure i)) := by
  apply Measure.ext
  intro A hA
  let F : Occupation → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ v, F v ∂occupationMeasure) =
    ∫⁻ v, F v ∂Measure.sum (fun i : WaveIndex => Measure.map (branch i) (waveMeasure i))
  rw [occupationMeasure, lintegral_sum_measure, lintegral_sum_measure,
    ENNReal.tsum_sigma (fun n σ => ∫⁻ v, F v ∂Measure.map (branch ⟨n,σ⟩) (waveMeasure ⟨n,σ⟩))]
  apply tsum_congr
  intro n
  rw [lintegral_map hF (measurable_sigmaBranch n)]
  have hFn : Measurable (fun z : Shell n × Spins n => F ⟨n,z⟩) :=
    hF.comp (measurable_sigmaBranch n)
  rw [lintegral_prod _ hFn.aemeasurable]
  simp_rw [lintegral_count]
  rw [lintegral_tsum fun σ => (hF.comp (branch_measurableEmbedding ⟨n, σ⟩).measurable).aemeasurable]
  exact tsum_congr fun σ => ((branch_measurableEmbedding ⟨n, σ⟩).lintegral_map F).symm

instance occupationMeasure_sFinite : SFinite occupationMeasure := by
  unfold occupationMeasure
  infer_instance

private theorem ae_occupation_iff {p : Occupation → Prop} :
    (∀ᵐ q ∂occupationMeasure, p q) ↔
      ∀ i : WaveIndex, ∀ᵐ k ∂waveMeasure i, p (branch i k) := by
  rw [occupationMeasure_eq, Measure.ae_sum_iff]
  exact forall_congr' fun i => (branch_measurableEmbedding i).ae_map_iff

variable {c : Constants} (x : Realized c)

private def raw (v : x.H.E) (q : Occupation) : ℂ := x.F.wave q.1 v q.2.1 q.2.2

private def coord (v : x.H.E) (q : Occupation) : ℂ :=
  (RowTableSpectrum.sectors x).coordinate ⟨q.1,q.2.2⟩ v q.2.1

private theorem coord_measurable (v : x.H.E) : Measurable (coord x v) := by
  rw [measurable_iff_comap_le]
  change _ ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
  refine le_iInf fun n => MeasurableSpace.comap_le_iff_le_map.mp ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_from_prod_countable_left fun σ =>
    (Lp.stronglyMeasurable ((RowTableSpectrum.sectors x).coordinate ⟨n,σ⟩ v)).measurable)

private theorem coord_ae (v : x.H.E) : coord x v =ᵐ[occupationMeasure] raw x v :=
  ae_occupation_iff.mpr fun i => (RowTableSpectrum.sectors x).coordinate_ae i v

private theorem coord_square (v : x.H.E) :
    (∫⁻ q, ‖coord x v q‖ₑ ^ (2 : ℕ) ∂occupationMeasure) = ‖v‖ₑ ^ (2 : ℕ) := by
  rw [occupationMeasure_eq, lintegral_sum_measure]
  let S := RowTableSpectrum.sectors x
  calc
    _ = ∑' i, ‖S.coordinate i v‖ₑ ^ (2 : ℕ) := by
      refine tsum_congr fun i => ?_
      rw [lintegral_map ((coord_measurable x v).enorm.pow_const _)
        (branch_measurableEmbedding i).measurable]
      exact (enorm_Lp_sq (S.coordinate i v)).symm
    _ = _ := by
      have h := S.coordinate_sum v
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
        ((ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖S.coordinate i v‖) h.summable).symm.trans
          (congrArg ENNReal.ofReal h.tsum_eq))

private theorem raw_memLp (v : x.H.E) : MemLp (raw x v) 2 occupationMeasure := by
  have h : MemLp (coord x v) 2 occupationMeasure :=
    (memLp_two_iff (coord_measurable x v).aestronglyMeasurable).mpr (by rw [coord_square]; finiteness)
  exact h.ae_eq (coord_ae x v)

/-- Isometric read of the full travelling Fock state. -/
def read : x.H.E →ₗᵢ[ℂ] Lp ℂ 2 occupationMeasure where
  toFun v := (raw_memLp x v).toLp (raw x v)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(raw_memLp x (u + v)).coeFn_toLp, (raw_memLp x u).coeFn_toLp,
      (raw_memLp x v).coeFn_toLp, Lp.coeFn_add ((raw_memLp x u).toLp _) ((raw_memLp x v).toLp _),
      (ae_occupation_iff (p := fun q => raw x (u+v) q = raw x u q + raw x v q)).mpr (fun i =>
        ((RowTableSpectrum.sectors x).wave_add i.1 u v).mono fun k hk => congrFun hk i.2)]
      with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(raw_memLp x (a • v)).coeFn_toLp, (raw_memLp x v).coeFn_toLp,
      Lp.coeFn_smul a ((raw_memLp x v).toLp _),
      (ae_occupation_iff (p := fun q => raw x (a • v) q = a • raw x v q)).mpr (fun i =>
        ((RowTableSpectrum.sectors x).wave_smul i.1 a v).mono fun k hk => congrFun hk i.2)]
      with q h₁ h₂ h₃ h₄
    change _ = ((a • (raw_memLp x v).toLp (raw x v) : Lp ℂ 2 occupationMeasure) : Occupation → ℂ) q
    rw [h₁, h₃, Pi.smul_apply, h₂, h₄]
  norm_map' v := by
    let u := (raw_memLp x v).toLp (raw x v)
    have h : ‖u‖ₑ ^ (2 : ℕ) = ‖v‖ₑ ^ (2 : ℕ) := by
      rw [enorm_Lp_sq u, ← coord_square x v]
      apply lintegral_congr_ae
      filter_upwards [(raw_memLp x v).coeFn_toLp, coord_ae x v] with q h₀ h₁
      change ‖u q‖ₑ ^ (2 : ℕ) = ‖coord x v q‖ₑ ^ (2 : ℕ)
      rw [h₀, h₁]
    change ‖u‖ = ‖v‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [ENNReal.toReal_pow, toReal_enorm] using congrArg ENNReal.toReal h)

/-- The read uses the actual wave almost everywhere in the canonical occupation law. -/
theorem read_ae (v : x.H.E) :
    read x v =ᵐ[occupationMeasure] fun q => x.F.wave q.1 v q.2.1 q.2.2 :=
  (raw_memLp x v).coeFn_toLp

end QG.Scalar.Binding.OccupationRead
