import QG.Scalar.Fields.Peierls.WaitMomentumFourier

/-! Angular Fourier reality and one spatial derivative on Lebesgue L². -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Boson.Labels QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private mateLp mateLp_ae from QG.Scalar.Geometry.Dirichlet.Fourier
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private transform_conj_neg from QG.Boson.Labels.Fourier

/-- The angular spectrum of a real direction is fixed by conjugate
reflection, as a statement about its Lebesgue L² representative. -/
theorem angularFourierL2_reality {f : Function3} (H : SpatialLpJets 2 1 f) :
    (fun k => conj (angularFourierL2 (H.value.toLp f) (-k))) =ᵐ[volume]
      ⇑(angularFourierL2 (H.value.toLp f)) := by
  have hTest (v : Test) : mateLp (angularFourierL2 (v.toLp 2 volume)) =
      angularFourierL2 (v.toLp 2 volume) := by
    apply Lp.ext
    have hn : MeasurePreserving (fun k : Space3 => -k) volume volume :=
      Measure.measurePreserving_neg volume
    filter_upwards [mateLp_ae (angularFourierL2 (v.toLp 2 volume)),
      angularFourierL2_schwartz v, hn.quasiMeasurePreserving.ae (angularFourierL2_schwartz v)]
      with k hm hv hnv
    rw [hm, show angularFourierL2 (v.toLp 2 volume) (-k) = _ from hnv, hv]
    simpa only [transformSchwartz_apply] using transform_conj_neg v k
  obtain ⟨g,hg,_⟩ := exists_l2_cutoff 1 f H.smooth H.mem
  have h₀ : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 (H.value.toLp f)) :=
    tendsto_cutoffDerivative (a := []) H.value (hg [] (by simp))
  have h := (angularFourierL2.continuous.tendsto _).comp h₀
  have he : mateLp (angularFourierL2 (H.value.toLp f)) = angularFourierL2 (H.value.toLp f) :=
    tendsto_nhds_unique ((mateLp.continuous.tendsto _).comp h)
      (h.congr fun n => (hTest (g n)).symm)
  simpa only [he] using (mateLp_ae (angularFourierL2 (H.value.toLp f))).symm

/-- A full positive angular-frequency weight follows from the three real
first derivatives of the same function. -/
theorem angularFourierL2_norm_memLp {f : Function3} (H : SpatialLpJets 2 1 f) :
    MemLp (fun k => ‖k‖ • angularFourierL2 (H.value.toLp f) k) 2 volume := by
  let P := angularFourierL2 (H.value.toLp f)
  let D (i : Axis) := angularFourierL2 ((H.diff i).value.toLp (partialD f i))
  have hP : MemLp (⇑P) 2 volume := Lp.memLp P
  have hD : MemLp (fun k => ∑ i : Axis, ‖D i k‖) 2 volume :=
    memLp_finsetSum _ fun i _ => (Lp.memLp (D i)).norm
  apply hD.mono' (continuous_norm.aestronglyMeasurable.smul hP.aestronglyMeasurable)
  filter_upwards [ae_all_iff.mpr (fun i => angularFourierL2_partialD H i)] with k hk
  have hsum : ‖k‖ ≤ ∑ i : Axis, ‖k i‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  change ‖‖k‖ • P k‖ ≤ ∑ i : Axis, ‖D i k‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg k)]
  calc
    ‖k‖ * ‖P k‖ ≤ (∑ i : Axis, ‖k i‖) * ‖P k‖ :=
      mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = ∑ i : Axis, ‖D i k‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [show D i k = _ from hk i, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real]

/-- The intermediate positive half weight required by the physical amplitude. -/
theorem angularFourierL2_sqrtNorm_memLp {f : Function3} (H : SpatialLpJets 2 1 f) :
    MemLp (fun k => Real.sqrt ‖k‖ • angularFourierL2 (H.value.toLp f) k) 2 volume := by
  let P := angularFourierL2 (H.value.toLp f)
  have hP : MemLp (⇑P) 2 volume := Lp.memLp P
  apply (hP.norm.add (angularFourierL2_norm_memLp H).norm).mono'
    ((Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.smul hP.aestronglyMeasurable)
  filter_upwards with k
  change ‖Real.sqrt ‖k‖ • P k‖ ≤ ‖P k‖ + ‖‖k‖ • P k‖
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg k)]
  have hS : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ := by
    nlinarith [Real.sq_sqrt (norm_nonneg k), sq_nonneg (Real.sqrt ‖k‖ - 1 / 2)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hS (norm_nonneg (P k))

end QG.Scalar.Fields
