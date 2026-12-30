import QG.Scalar.Fields.Slices.SliceCovariantAuxiliary
import QG.Scalar.Fields.Slices.WaitGreenSource
import QG.Scalar.Fields.Slices.SourceWard
import QG.Scalar.Fields.Peierls.WaitAffineRegularity

/-! Opposite Green pairing from a local spacetime Lagrange identity. -/

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open private integral_derivative_compact sourcePair_integrand_integrable
  from QG.Scalar.Fields.Slices.SourceWard
open private parameter_det_smooth parameter_inv_smooth parameterCoordinate_smooth d4_eq_parameterCoordinate
  from QG.Scalar.Fields.Peierls.WaitAffineRegularity
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative

local instance reciprocityFourVolumeHaar : (volume : Measure Four).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)

/-- The pointwise integrand of the source pairing with the background density. -/
def reciprocityPairDensity (g : Metric4) (J u : Source) (p : Four) : ℝ :=
  (contract (J.1 p) (u.1 p) + J.2 p * u.2 p) * massElement (g p)

/-- A perturbation has zero metric and scalar germs at the given point. -/
def ZeroPerturbationGerm (u : Source) (p : Four) : Prop :=
  u.1 =ᶠ[𝓝 p] 0 ∧ u.2 =ᶠ[𝓝 p] 0

/-- The density-weighted boundary term in the first variation of the
Einstein–Hilbert–scalar Lagrangian, with the metric varied covariantly. -/
def einsteinScalarBoundaryFlux (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (a : Index) (p : Four) : ℝ :=
  massElement (g p) * (c.gamma⁻¹ *
    ((∑ i, ∑ j, (g p)⁻¹ i j * connectionVariation g u.1 p a j i) -
      ∑ i, ∑ j, (g p)⁻¹ i a * connectionVariation g u.1 p j j i) -
    u.2 p * ∑ j, (g p)⁻¹ a j * d4 φ j p)

/-- The antisymmetrized variation of the first-order action boundary term,
with sign matching `EulerPairLagrangeIdentity`. -/
def einsteinScalarLagrangeCurrent (c : Constants) (g : Metric4) (φ : Function4)
    (u v : Source) (a : Index) (p : Four) : ℝ :=
  deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
    (affineScalar φ u.2 t) v a p) 0 -
  deriv (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g v.1 t)
    (affineScalar φ v.2 t) u a p) 0

private theorem reciprocity_d4_germ {f f' : Function4} {p : Four}
    (h : f =ᶠ[𝓝 p] f') (k : Index) : d4 f k p = d4 f' k p := by
  unfold d4
  rw [h.fderiv_eq]

private theorem reciprocity_matrixD_germ {g g' : Metric4} {p : Four}
    (h : g =ᶠ[𝓝 p] g') (k : Index) :
    QG.Scalar.Geometry.Gauge.matrixD g k p = QG.Scalar.Geometry.Gauge.matrixD g' k p := by
  ext i j
  simp only [QG.Scalar.Geometry.Gauge.matrixD_apply]
  exact reciprocity_d4_germ (h.fun_comp fun M => M i j) k

private theorem einsteinScalarBoundaryFlux_background_germ {c : Constants} {g g' : Metric4}
    {φ φ' : Function4} {u : Source} {p : Four} (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ') (a : Index) :
    einsteinScalarBoundaryFlux c g φ u a p = einsteinScalarBoundaryFlux c g' φ' u a p := by
  simp only [einsteinScalarBoundaryFlux, connectionVariation, connectionNumerator,
    reciprocity_matrixD_germ hg, reciprocity_d4_germ hφ, hg.self_of_nhds]

private theorem einsteinScalarBoundaryFlux_zero {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {p : Four} (hu : ZeroPerturbationGerm u p) (a : Index) :
    einsteinScalarBoundaryFlux c g φ u a p = 0 := by
  have hD (k : Index) : QG.Scalar.Geometry.Gauge.matrixD u.1 k p = 0 := by
    rw [reciprocity_matrixD_germ hu.1 k]
    ext i j
    simp [QG.Scalar.Geometry.Gauge.matrixD_apply, d4]
  have hΓ (b i j : Index) : connectionVariation g u.1 p b i j = 0 := by
    simp only [connectionVariation, connectionNumerator, hD, hu.1.self_of_nhds]
    simp [raise]
  simp [einsteinScalarBoundaryFlux, hΓ, hu.2.self_of_nhds]

/-- The explicit Einstein–scalar current vanishes where either input has
zero germ. No background equation is needed for this locality property. -/
theorem einsteinScalarLagrangeCurrent_zero_of_germ {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four} (h : ZeroPerturbationGerm u p ∨ ZeroPerturbationGerm v p) (a : Index) :
    einsteinScalarLagrangeCurrent c g φ u v a p = 0 := by
  have hconst (u v : Source) (hu : ZeroPerturbationGerm u p) :
      (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
        (affineScalar φ u.2 t) v a p) = fun _ => einsteinScalarBoundaryFlux c g φ v a p := by
    funext t
    exact einsteinScalarBoundaryFlux_background_germ
      (hu.1.mono fun q hq => by simp [affineMetric, hq])
      (hu.2.mono fun q hq => by simp [affineScalar, hq]) a
  have hzero (u v : Source) (hv : ZeroPerturbationGerm v p) :
      (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 t)
        (affineScalar φ u.2 t) v a p) = fun _ => 0 :=
    funext fun _ => einsteinScalarBoundaryFlux_zero hv a
  rcases h with hu | hv
  · simp [einsteinScalarLagrangeCurrent, hconst u v hu, hzero v u hu]
  · simp [einsteinScalarLagrangeCurrent, hzero u v hv, hconst v u hv]


/-- The affine variation of the boundary term is jointly smooth in the real
parameter and spacetime on an open neighborhood of the zero parameter slice. -/
theorem einsteinScalarBoundaryFlux_parameter_smooth {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S)
    (a : Index) : ∃ O : Set (ℝ × Four), IsOpen O ∧ (∀ q ∈ S, ((0 : ℝ),q) ∈ O) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => einsteinScalarBoundaryFlux c (affineMetric g u.1 z.1)
        (affineScalar φ u.2 z.1) v a z.2) O := by
  let T : Set (ℝ × Four) := Prod.snd ⁻¹' S
  let G (z : ℝ × Four) := affineMetric g u.1 z.1 z.2
  let Φ (z : ℝ × Four) := affineScalar φ u.2 z.1 z.2
  let O := T ∩ (fun z => (G z).det) ⁻¹' Iio 0
  have hT : IsOpen T := hS.preimage continuous_snd
  have hmaps : MapsTo Prod.snd T S := fun _ hz => hz
  have hGT (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) T := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × Four => g z.2 i j + z.1 * u.1 z.2 i j) T
    exact ((hg i j).comp contDiff_snd.contDiffOn hmaps).add
      (contDiff_fst.contDiffOn.mul ((hu i j).comp contDiff_snd.contDiffOn hmaps))
  have hO : IsOpen O := (parameter_det_smooth hGT).continuousOn.isOpen_inter_preimage hT isOpen_Iio
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) O := (hGT i j).mono inter_subset_left
  have hΦT : ContDiffOn ℝ ∞ Φ T := (hφ.comp contDiff_snd.contDiffOn hmaps).add
    (contDiff_fst.contDiffOn.mul (huφ.comp contDiff_snd.contDiffOn hmaps))
  have hΦ : ContDiffOn ℝ ∞ Φ O := hΦT.mono inter_subset_left
  have hV (i j : Index) : ContDiffOn ℝ ∞ (fun z : ℝ × Four => v.1 z.2 i j) O :=
    ((hv i j).comp contDiff_snd.contDiffOn hmaps).mono inter_subset_left
  have hVφ : ContDiffOn ℝ ∞ (fun z : ℝ × Four => v.2 z.2) O :=
    (hvφ.comp contDiff_snd.contDiffOn hmaps).mono inter_subset_left
  have hneg (z : ℝ × Four) (hz : z ∈ O) : (G z).det < 0 := hz.2
  have hinv (i j : Index) := parameter_inv_smooth hG (fun z hz => (hneg z hz).ne) i j
  have hρ : ContDiffOn ℝ ∞ (fun z => massElement (G z)) O :=
    (parameter_det_smooth hG).neg.sqrt (fun z hz => neg_ne_zero.mpr (hneg z hz).ne)
  have hjet {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O) (i : Index) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => d4 (fun q => f (z.1,q)) i z.2) O :=
    (parameterCoordinate_smooth hO hf i).congr fun _ hz => d4_eq_parameterCoordinate hO hf hz i
  have hraise (i j : Index) : ContDiffOn ℝ ∞ (fun z => raise (G z) (v.1 z.2) i j) O := by
    simp only [raise, Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (ContDiffOn.sum fun l _ => (hinv i l).mul (hV l k)).mul (hinv k j)
  have hnum {A : ℝ × Four → Tensor} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) O)
      (b i j : Index) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Four => connectionNumerator (fun q => A (z.1,q)) z.2 b i j) O := by
    simp only [connectionNumerator, QG.Scalar.Geometry.Gauge.matrixD_apply]
    exact (((hjet (hA b j) i).add (hjet (hA b i) j))).sub (hjet (hA i j) b)
  have hΓ (b i j : Index) : ContDiffOn ℝ ∞ (fun z : ℝ × Four =>
      connectionVariation (affineMetric g u.1 z.1) v.1 z.2 b i j) O := by
    unfold connectionVariation
    exact (ContDiffOn.sum fun l _ => ((hraise b l).neg.mul (hnum hG l i j)).add
      ((hinv b l).mul (hnum hV l i j))).div_const 2
  let B (z : ℝ × Four) := einsteinScalarBoundaryFlux c (affineMetric g u.1 z.1)
    (affineScalar φ u.2 z.1) v a z.2
  have hB : ContDiffOn ℝ ∞ B O := by
    unfold B einsteinScalarBoundaryFlux
    exact hρ.mul ((contDiffOn_const.mul
      ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hinv i j).mul (hΓ a j i)).sub
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hinv i a).mul (hΓ j j i)))).sub
      (hVφ.mul (ContDiffOn.sum fun j _ => (hinv a j).mul (hjet hΦ j))))
  have hzero (q : Four) (hq : q ∈ S) : ((0 : ℝ),q) ∈ O := by
    refine ⟨hq, ?_⟩
    simpa only [mem_preimage, mem_Iio, G, affineMetric_zero] using hd q hq
  exact ⟨O, hO, hzero, hB⟩

private theorem einsteinScalarBoundaryFlux_parameterRate_smooth {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S)
    (a : Index) : ContDiffOn ℝ ∞ (fun q => deriv (fun t : ℝ =>
      einsteinScalarBoundaryFlux c (affineMetric g u.1 t) (affineScalar φ u.2 t) v a q) 0) S := by
  let B (z : ℝ × Four) := einsteinScalarBoundaryFlux c (affineMetric g u.1 z.1)
    (affineScalar φ u.2 z.1) v a z.2
  obtain ⟨O, hO, hzero, hB⟩ := einsteinScalarBoundaryFlux_parameter_smooth hS hg hd hφ hu huφ hv hvφ a
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × Four => fderiv ℝ B z (1,0)) O :=
    ((hB.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)
  have hpath : ContDiffOn ℝ ∞ (fun q : Four => ((0 : ℝ),q)) S :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  refine (hD.comp hpath hzero).congr fun q hq => ?_
  exact (parameter_slice_derivative ((hB.contDiffAt (hO.mem_nhds (hzero q hq))).differentiableAt
    (by simp))).deriv

/-- The explicit Lagrange current is jointly smooth on a regular spacetime slab. -/
theorem einsteinScalarLagrangeCurrent_smooth {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (huφ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvφ : ContDiffOn ℝ ∞ v.2 S) (a : Index) :
    ContDiffOn ℝ ∞ (einsteinScalarLagrangeCurrent c g φ u v a) S :=
  (einsteinScalarBoundaryFlux_parameterRate_smooth hS hg hd hφ hu huφ hv hvφ a).sub
    (einsteinScalarBoundaryFlux_parameterRate_smooth hS hg hd hφ hv hvφ hu huφ a)

/-- The crossed current has compact support after extension by zero. The
retarded field vanishes before `a`, the advanced field vanishes after `b`,
and the current vanishes wherever either input is zero on a neighborhood. -/
theorem crossedCurrent_compactExtension {I : Set ℝ} (hI : IsOpen I)
    {K : Set Space3} (hK : IsCompact K) {a b : ℝ} (hdates : Icc a b ⊆ I)
    {u v : Source}
    (hu : ∀ p : Four, p.1 ∈ I → p.1 < a → (u.1 p, u.2 p) = 0)
    (hv : ∀ p : Four, p.1 ∈ I → b < p.1 → (v.1 p, v.2 p) = 0)
    (hspatial : ∀ p : Four, p.1 ∈ Icc a b → p.2 ∉ K → ZeroPerturbationGerm u p)
    {j : Index → Function4}
    (hj : ∀ k, ContDiffOn ℝ 1 (j k) (Prod.fst ⁻¹' I))
    (hjzero : ∀ p : Four, p.1 ∈ I → ZeroPerturbationGerm u p ∨ ZeroPerturbationGerm v p →
      ∀ k, j k p = 0) :
    ∃ j' : Index → Function4,
      (∀ k, ContDiff ℝ 1 (j' k) ∧ HasCompactSupport (j' k)) ∧
      (∀ p : Four, p.1 ∈ I → ∀ k, j' k =ᶠ[𝓝 p] j k) ∧
      ∀ p : Four, p.1 ∉ I → ∀ k, j' k =ᶠ[𝓝 p] 0 := by
  classical
  let S : Set Four := Prod.fst ⁻¹' I
  let C : Set Four := Icc a b ×ˢ K
  have hS : IsOpen S := hI.preimage continuous_fst
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hCS : C ⊆ S := fun p hp => hdates hp.1
  let j' (k : Index) := S.indicator (j k)
  have hlocal {p : Four} (hp : p ∈ S) (k : Index) : j' k =ᶠ[𝓝 p] j k := by
    have hSnear : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hp
    exact hSnear.mono fun q hq => indicator_of_mem hq _
  have hzerogerm {w : Source} {p : Four}
      (h : ∀ᶠ q in 𝓝 p, (w.1 q, w.2 q) = 0) : ZeroPerturbationGerm w p :=
    ⟨h.mono fun q hq => congrArg Prod.fst hq, h.mono fun q hq => congrArg Prod.snd hq⟩
  have hzero (p : Four) (hp : p ∉ C) (k : Index) : j' k p = 0 := by
    by_cases hps : p ∈ S
    · rw [show j' k p = j k p from indicator_of_mem hps _]
      apply hjzero p hps _ k
      have hSnear : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hps
      by_cases hdate : p.1 ∈ Icc a b
      · have hnot : p.2 ∉ K := fun h => hp ⟨hdate, h⟩
        exact Or.inl (hspatial p hdate hnot)
      · have ht : p.1 < a ∨ b < p.1 := by
          simpa only [mem_Icc, not_and_or, not_le] using hdate
        rcases ht with ha | hb
        · have haNear : ∀ᶠ q : Four in 𝓝 p, q.1 < a :=
            (isOpen_Iio.preimage continuous_fst).mem_nhds ha
          exact Or.inl (hzerogerm (hSnear.mp (haNear.mono fun q hq hqs => hu q hqs hq)))
        · have hbNear : ∀ᶠ q : Four in 𝓝 p, b < q.1 :=
            (isOpen_Ioi.preimage continuous_fst).mem_nhds hb
          exact Or.inr (hzerogerm (hSnear.mp (hbNear.mono fun q hq hqs => hv q hqs hq)))
    · exact indicator_of_notMem hps _
  have hout (p : Four) (hp : p ∉ S) (k : Index) : j' k =ᶠ[𝓝 p] 0 := by
    have hCn : ∀ᶠ q in 𝓝 p, q ∉ C := hC.isClosed.isOpen_compl.mem_nhds fun h => hp (hCS h)
    exact hCn.mono fun q hq => hzero q hq k
  refine ⟨j', fun k => ⟨?_, HasCompactSupport.intro hC (fun p hp => hzero p hp k)⟩,
    fun _ hp k => hlocal hp k, hout⟩
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ S
  · exact ((hj k).contDiffAt (hS.mem_nhds hp)).congr_of_eventuallyEq (hlocal hp k)
  · exact contDiffAt_const.congr_of_eventuallyEq (hout p hp k)

/-- The local pointwise reciprocity identity for the actual, unmodified
Einstein–scalar Euler derivative. The current includes the volume density. -/
def EulerPairLagrangeIdentity (c : Constants) (g : Metric4) (φ : Function4)
    (I : Set ℝ) (u v : Source) (j : Index → Function4) : Prop :=
  ∀ p : Four, p.1 ∈ I →
    reciprocityPairDensity g (covariantEulerVariation c g φ v) u p -
      reciprocityPairDensity g (covariantEulerVariation c g φ u) v p = ∑ k, d4 (j k) k p

/-- A local Euler Lagrange identity implies the canonical opposite Green
pairing. The opposite signed collars remove the temporal boundary, the
compact spatial carrier removes the spatial boundary, and both source loci
lie in the open comparison slab. -/
theorem sourcePair_opposite_of_localLagrange {c : Constants} {g : Metric4} {φ : Function4}
    {I : Set ℝ} (hI : IsOpen I) {J K u v : Source}
    (hJ : CompleteSource g φ I J) (hK : CompleteSource g φ I K)
    (hg : ContinuousOn g (Prod.fst ⁻¹' I))
    (hum : ContinuousOn u.1 (Prod.fst ⁻¹' I)) (hus : ContinuousOn u.2 (Prod.fst ⁻¹' I))
    (hvm : ContinuousOn v.1 (Prod.fst ⁻¹' I)) (hvs : ContinuousOn v.2 (Prod.fst ⁻¹' I))
    (huEq : ∀ p : Four, p.1 ∈ I → HasDerivAt
      (fun t : ℝ => fieldEq c (g + t • u.1) (φ + t • u.2) p) (K.1 p, K.2 p) 0)
    (hvEq : ∀ p : Four, p.1 ∈ I → HasDerivAt
      (fun t : ℝ => fieldEq c (g + t • v.1) (φ + t • v.2) p) (J.1 p, J.2 p) 0)
    {H : Set Space3} (hH : IsCompact H) {a b : ℝ} (hdates : Icc a b ⊆ I)
    (hu : ∀ p : Four, p.1 ∈ I → p.1 < a → (u.1 p, u.2 p) = 0)
    (hv : ∀ p : Four, p.1 ∈ I → b < p.1 → (v.1 p, v.2 p) = 0)
    (hspatial : ∀ p : Four, p.1 ∈ Icc a b → p.2 ∉ H → ZeroPerturbationGerm u p)
    {j : Index → Function4} (hj : ∀ k, ContDiffOn ℝ 1 (j k) (Prod.fst ⁻¹' I))
    (hjzero : ∀ p : Four, p.1 ∈ I → ZeroPerturbationGerm u p ∨ ZeroPerturbationGerm v p →
      ∀ k, j k p = 0)
    (hLag : EulerPairLagrangeIdentity c g φ I u v j) : sourcePair g J u = sourcePair g K v := by
  obtain ⟨j', hj', hinside, houtside⟩ := crossedCurrent_compactExtension hI hH hdates hu hv hspatial hj hjzero
  have hd4 {f f' : Function4} {p : Four} (h : f =ᶠ[𝓝 p] f') (k : Index) :
      d4 f k p = d4 f' k p := by
    unfold d4
    rw [h.fderiv_eq]
  have hD (p : Four) : reciprocityPairDensity g J u p - reciprocityPairDensity g K v p =
      ∑ k, d4 (j' k) k p := by
    by_cases hp : p.1 ∈ I
    · have hUm : (covariantEulerVariation c g φ u).1 p = K.1 p := congrArg Prod.fst (huEq p hp).deriv
      have hUs : (covariantEulerVariation c g φ u).2 p = K.2 p := congrArg Prod.snd (huEq p hp).deriv
      have hVm : (covariantEulerVariation c g φ v).1 p = J.1 p := congrArg Prod.fst (hvEq p hp).deriv
      have hVs : (covariantEulerVariation c g φ v).2 p = J.2 p := congrArg Prod.snd (hvEq p hp).deriv
      have h : reciprocityPairDensity g J u p - reciprocityPairDensity g K v p = ∑ k, d4 (j k) k p := by
        simpa only [reciprocityPairDensity, hUm, hUs, hVm, hVs] using hLag p hp
      exact h.trans (Finset.sum_congr rfl fun k _ => (hd4 (hinside p hp k) k).symm)
    · have hpJ : p ∉ locus J := fun h => hp (hJ.2.2.2.1 (mem_image_of_mem Prod.fst h))
      have hpK : p ∉ locus K := fun h => hp (hK.2.2.2.1 (mem_image_of_mem Prod.fst h))
      have hzero (k : Index) : d4 (j' k) k p = 0 := by
        rw [hd4 (houtside p hp k) k]
        simp [d4]
      simp [reciprocityPairDensity, (source_off_locus hpJ).1, (source_off_locus hpJ).2,
        (source_off_locus hpK).1, (source_off_locus hpK).2, contract, hzero]
  apply sub_eq_zero.mp
  change (∫ p, reciprocityPairDensity g J u p) - (∫ p, reciprocityPairDensity g K v p) = 0
  have hJu : Integrable (reciprocityPairDensity g J u) := sourcePair_integrand_integrable hI hJ hg hum hus
  have hKv : Integrable (reciprocityPairDensity g K v) := sourcePair_integrand_integrable hI hK hg hvm hvs
  rw [← integral_sub hJu hKv]
  simp_rw [hD]
  rw [integral_finsetSum]
  · simp only [integral_derivative_compact (hj' _).1 (hj' _).2, Finset.sum_const_zero]
  · intro k _
    exact ((((hj' k).1.fderiv_right (m := 0) (by simp)).clm_apply
      contDiff_const).continuous).integrable_of_hasCompactSupport ((hj' k).2.fderiv_apply ℝ (unit4 k))

/-- Opposite canonical Green solutions obey the crossed reciprocity relation
when the explicit Einstein–scalar current gives the local Euler identity. -/
theorem green_sourcePair_opposite_of_einsteinScalarLagrangeIdentity
    {c : Constants} {g : Metric4} {φ : Function4} {I : Set ℝ} (hI : IsOpen I)
    {J K u v : Source} (hJ : CompleteSource g φ I J) (hK : CompleteSource g φ I K)
    (hg : ContDiffOn ℝ ∞ g (Prod.fst ⁻¹' I))
    (hdet : ∀ p : Four, p.1 ∈ I → (g p).det < 0)
    (hφ : ContDiffOn ℝ ∞ φ (Prod.fst ⁻¹' I))
    (hGu : Green c g φ I K u true) (hGv : Green c g φ I J v false)
    {H : Set Space3} (hH : IsCompact H) {a b : ℝ} (hdates : Icc a b ⊆ I)
    (hu : ∀ p : Four, p.1 ∈ I → p.1 < a → (u.1 p, u.2 p) = 0)
    (hv : ∀ p : Four, p.1 ∈ I → b < p.1 → (v.1 p, v.2 p) = 0)
    (hspatial : ∀ p : Four, p.1 ∈ Icc a b → p.2 ∉ H → ZeroPerturbationGerm u p)
    (hLag : EulerPairLagrangeIdentity c g φ I u v (einsteinScalarLagrangeCurrent c g φ u v)) :
    sourcePair g J u = sourcePair g K v := by
  let S : Set Four := Prod.fst ⁻¹' I
  have hS : IsOpen S := hI.preimage continuous_fst
  have hum : ContDiffOn ℝ ∞ u.1 S := contDiffOn_infty.mpr fun n => (hGu.1 n).1
  have hus : ContDiffOn ℝ ∞ u.2 S := contDiffOn_infty.mpr fun n => (hGu.1 n).2
  have hvm : ContDiffOn ℝ ∞ v.1 S := contDiffOn_infty.mpr fun n => (hGv.1 n).1
  have hvs : ContDiffOn ℝ ∞ v.2 S := contDiffOn_infty.mpr fun n => (hGv.1 n).2
  have hentries {m : Metric4} (hm : ContDiffOn ℝ ∞ m S) (i j : Index) :
      ContDiffOn ℝ ∞ (fun q => m q i j) S := fun p hp =>
    ((QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hm.contDiffAt (hS.mem_nhds hp))) i j).contDiffWithinAt
  exact sourcePair_opposite_of_localLagrange hI hJ hK hg.continuousOn hum.continuousOn hus.continuousOn
    hvm.continuousOn hvs.continuousOn (fun p hp => (hGu.2 p hp).2.1) (fun p hp => (hGv.2 p hp).2.1)
    hH hdates hu hv hspatial
    (fun a => (einsteinScalarLagrangeCurrent_smooth hS (hentries hg) hdet hφ
      (hentries hum) hus (hentries hvm) hvs a).of_le (by simp))
    (fun _ _ h a => einsteinScalarLagrangeCurrent_zero_of_germ h a) hLag

end QG.Scalar.Fields
