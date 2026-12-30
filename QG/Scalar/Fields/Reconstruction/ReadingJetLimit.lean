import QG.Scalar.Fields.Reconstruction.MetricJetRead
import QG.Scalar.Fields.Reconstruction.FourierMenu
import QG.Scalar.Fields.Reconstruction.ReadingMollify

/-! Uniform convergence of readings from uniform convergence of their jet entries. -/

noncomputable section
open Filter Set
open scoped Topology Uniformity

namespace QG.Scalar.Fields
open ScalarModel

private theorem uniformOn_pi {ι P I : Type*} {E : I → Type*} [∀ i, UniformSpace (E i)]
    {l : Filter ι} {K : Set P} {F : ι → P → (∀ i, E i)} {f : P → (∀ i, E i)}
    (h : ∀ i, TendstoUniformlyOn (fun n p => F n p i) (fun p => f p i) l K) :
    TendstoUniformlyOn F f l K := by
  rw [tendstoUniformlyOn_iff_tendsto, Pi.uniformity, tendsto_iInf]
  intro i
  exact tendsto_comap_iff.mpr (tendstoUniformlyOn_iff_tendsto.mp (h i))

private theorem uniformOn_prod {ι P A B : Type*} [UniformSpace A] [UniformSpace B]
    {l : Filter ι} {K : Set P} {F : ι → P → A × B} {f : P → A × B}
    (hA : TendstoUniformlyOn (fun n p => (F n p).1) (fun p => (f p).1) l K)
    (hB : TendstoUniformlyOn (fun n p => (F n p).2) (fun p => (f p).2) l K) :
    TendstoUniformlyOn F f l K := by
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_prod, tendsto_inf]
  exact ⟨tendsto_comap_iff.mpr (tendstoUniformlyOn_iff_tendsto.mp hA),
    tendsto_comap_iff.mpr (tendstoUniformlyOn_iff_tendsto.mp hB)⟩

/-- Uniform convergence of jet entries gives uniform convergence of the assembled reading jets. -/
theorem readingJet_uniformOn_of_components {ι P : Type*} {l : Filter ι} {K : Set P}
    {F : ι → P → ReadingJet} {f : P → ReadingJet}
    (hmetric : ∀ i j, TendstoUniformlyOn (fun n p => (F n p).1.1 i j) (fun p => (f p).1.1 i j) l K)
    (hfirst : ∀ k i j, TendstoUniformlyOn (fun n p => (F n p).1.2.1 k i j)
      (fun p => (f p).1.2.1 k i j) l K)
    (hsecond : ∀ k s i j, TendstoUniformlyOn (fun n p => (F n p).1.2.2 k s i j)
      (fun p => (f p).1.2.2 k s i j) l K)
    (hscalar : TendstoUniformlyOn (fun n p => (F n p).2.1) (fun p => (f p).2.1) l K)
    (hgrad : ∀ i, TendstoUniformlyOn (fun n p => (F n p).2.2 i) (fun p => (f p).2.2 i) l K) :
    TendstoUniformlyOn F f l K := by
  apply uniformOn_prod
  · apply uniformOn_prod
    · exact uniformOn_pi fun i => uniformOn_pi (hmetric i)
    · apply uniformOn_prod
      · exact uniformOn_pi fun k => uniformOn_pi fun i => uniformOn_pi (hfirst k i)
      · exact uniformOn_pi fun k => uniformOn_pi fun s => uniformOn_pi fun i => uniformOn_pi (hsecond k s i)
  · exact uniformOn_prod hscalar (uniformOn_pi hgrad)

/-- A compact nonsingular limiting family gives a common positive lower bound on the
    absolute determinant of the approximating metric values, eventually in the sampling filter. -/
theorem readingJet_eventually_det_bound {ι P : Type*} [TopologicalSpace P] {l : Filter ι} {K : Set P}
    (hK : IsCompact K) {F : ι → P → ReadingJet} {f : P → ReadingJet}
    (hf : ContinuousOn f K) (hF : TendstoUniformlyOn F f l K)
    (hdet : ∀ p ∈ K, (f p).1.1.det ≠ 0) :
    ∃ δ > 0, ∀ᶠ n in l, ∀ p ∈ K, δ ≤ |(F n p).1.1.det| := by
  let D (q : ReadingJet) := |q.1.1.det|
  have hD : Continuous D := (continuous_fst.comp continuous_fst).matrix_det.abs
  obtain ⟨η, hη, hmin⟩ := hK.exists_forall_le' (hD.comp_continuousOn hf)
    (fun p hp => abs_pos.mpr (hdet p hp))
  have hconv := uniform_on_postprocess hK hf hF D (fun _ _ => hD.continuousAt)
  refine ⟨η / 2, half_pos hη, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (η / 2) (half_pos hη)] with n hn
  intro p hp
  have herr := abs_lt.mp (by simpa only [Real.dist_eq] using hn p hp)
  have hb : η ≤ D (f p) := hmin p hp
  change η / 2 ≤ D (F n p)
  linarith only [herr.2, hb]

/-- Uniform convergence of jets yields one error threshold for all canonical readings. -/
theorem readingJetValue_uniformOn {ι P : Type*} [TopologicalSpace P] {l : Filter ι} {K : Set P}
    (hK : IsCompact K) {F : ι → P → ReadingJet} {f : P → ReadingJet}
    (hf : ContinuousOn f K) (hF : TendstoUniformlyOn F f l K)
    (hdet : ∀ p ∈ K, (f p).1.1.det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ p ∈ K, ∀ r, ‖readingJetValue (F n p) r - readingJetValue (f p) r‖ < ε := by
  let _ : Finite Reading := reading_finite
  have h (r : Reading) : TendstoUniformlyOn (fun n p => readingJetValue (F n p) r)
      (fun p => readingJetValue (f p) r) l K := by
    apply uniform_on_postprocess hK hf hF (fun q => readingJetValue q r)
    rintro _ ⟨p, hp, rfl⟩
    exact readingJetValue_continuousAt r (hdet p hp)
  have herr : ∀ᶠ n in l, ∀ r : Reading, ∀ p ∈ K,
      dist (readingJetValue (f p) r) (readingJetValue (F n p) r) < ε :=
    Filter.eventually_all.mpr fun r => Metric.tendstoUniformlyOn_iff.mp (h r) ε hε
  filter_upwards [herr] with n hn
  intro p hp r
  rw [← dist_eq_norm, dist_comm]
  exact hn r p hp

/-- A readout that agrees on nonsingular sample jets converges uniformly to the
    algebraic readout of the limiting jets. -/
theorem readingJet_uniform_readout {ι P : Type*} [TopologicalSpace P] {l : Filter ι} {K : Set P}
    (hK : IsCompact K) {F : ι → P → ReadingJet} {f : P → ReadingJet}
    (hf : ContinuousOn f K) (hF : TendstoUniformlyOn F f l K)
    (hdet : ∀ p ∈ K, (f p).1.1.det ≠ 0) {R : ι → P → Reading → ℝ}
    (hR : ∀ᶠ n in l, ∀ p ∈ K, (F n p).1.1.det ≠ 0 → ∀ r, R n p r = readingJetValue (F n p) r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ p ∈ K, ∀ r, ‖R n p r - readingJetValue (f p) r‖ < ε := by
  obtain ⟨δ, hδ, hsample⟩ := readingJet_eventually_det_bound hK hf hF hdet
  filter_upwards [hsample, hR, readingJetValue_uniformOn hK hf hF hdet hε] with n hsample heq hread
  intro p hp r
  rw [heq p hp (abs_pos.mp (hδ.trans_le (hsample p hp))) r]
  exact hread p hp r

end QG.Scalar.Fields
