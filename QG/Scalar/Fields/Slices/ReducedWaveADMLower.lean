import QG.Scalar.Fields.Slices.ReducedWaveLinearLower
import QG.Scalar.Fields.Slices.ADMScalarLowerCompact

/-! The reduced Einstein–scalar coupling on an arbitrary finite ADM field index. -/

noncomputable section

open Filter Matrix Set
open scoped Matrix Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)

open private waveCoordinateDerivative waveCoordinateDerivative_state waveNormal waveSpatial
  admUnframeMap from QG.Scalar.Fields.Slices.ADMScalarLower

variable {ι : Type*}

private def reducedFrameReadout (R : Mat3) :
    (ι × ADMWaveSlot → ℝ) →ₗ[ℝ] (ι → ADMFirstOrderState) :=
  LinearMap.pi fun i => (admUnframeMap R).comp (LinearMap.pi fun k => LinearMap.proj (i,k))

private def reducedFieldReadout : (ι → ADMFirstOrderState) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => (LinearMap.snd ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.proj i))

private def reducedCoordinateReadout (N : ℝ) (V : Axis → ℝ) (k : Index) :
    (ι → ADMFirstOrderState) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => (waveCoordinateDerivative N V k).comp (LinearMap.proj i)

/-- The extra wave source obtained from the pointwise coupled raw state. The
linear readouts may represent symmetric metric entries using a smaller field index. -/
def admReducedBoxLower (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four) (N : ℝ) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ) :
    Option (Index × Index) → (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ :=
  let m := fun a b => (metric a b).comp reducedFieldReadout
  let dm := fun k a b => (metric a b).comp (reducedCoordinateReadout N V k)
  let ψ := scalar.comp reducedFieldReadout
  fun j => match j with
  | some (a,b) => reducedMetricBoxLower γ g φ p m dm ψ a b
  | none => reducedScalarBoxLower γ g φ p m ψ

/-- Place the additional reduced wave source in the normal-derivative slot. -/
def admFrameReducedLowerMap (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (R : Mat3) (N : ℝ) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) : (ι × ADMWaveSlot → ℝ) →ₗ[ℝ] (ι × ADMWaveSlot → ℝ) :=
  LinearMap.pi fun j =>
    if j.2 = some none then
      (-N) • ((admReducedBoxLower γ g φ p N V metric scalar (field j.1)).comp (reducedFrameReadout R))
    else 0

/-- The extra lower matrix for the finite symmetric ADM system. -/
def admFrameReducedLower [Fintype ι] [DecidableEq ι] (γ : ℝ) (g : Metric4) (φ : Function4)
    (p : Four) (R : Mat3) (N : ℝ) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) : Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ :=
  LinearMap.toMatrix' (admFrameReducedLowerMap γ g φ p R N V metric scalar field)

theorem admFrameReducedLower_zero_row [Fintype ι] [DecidableEq ι] (γ : ℝ) (g : Metric4)
    (φ : Function4) (p : Four) (R : Mat3) (N : ℝ) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) (i j : ι × ADMWaveSlot) (hi : i.2 ≠ some none) :
    admFrameReducedLower γ g φ p R N V metric scalar field i j = 0 := by
  rw [admFrameReducedLower, LinearMap.toMatrix'_apply]
  simp only [admFrameReducedLowerMap, LinearMap.pi_apply, ite_eq_right hi, LinearMap.zero_apply]

theorem admFrameReducedLower_mulVec [Fintype ι] [DecidableEq ι] (γ : ℝ) (g : Metric4)
    (φ : Function4) (p : Four) {R : Mat3} (hR : IsUnit R.det) (N : ℝ) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) (U : ι → ADMFirstOrderState) (j : ι × ADMWaveSlot) :
    (admFrameReducedLower γ g φ p R N V metric scalar field *ᵥ
      (fun k => admFrameState R (U k.1) k.2)) j =
    admFrameForcing N (admReducedBoxLower γ g φ p N V metric scalar (field j.1) U) j.2 := by
  have hU : reducedFrameReadout R (fun k => admFrameState R (U k.1) k.2) = U := by
    funext i
    change admUnframeState R (admFrameState R (U i)) = U i
    exact admUnframeState_frame hR (U i)
  rw [admFrameReducedLower, LinearMap.toMatrix'_mulVec]
  rcases j with ⟨i, (_ | (_ | a))⟩
  · rfl
  · change -N * admReducedBoxLower γ g φ p N V metric scalar (field i)
        (reducedFrameReadout R (fun k => admFrameState R (U k.1) k.2)) = _
    rw [hU]
    rfl
  · rfl

/-- Undo the `-N` normal forcing factor in the covariant wave reconstruction. -/
theorem admFrameReducedLower_normal_div [Fintype ι] [DecidableEq ι] (γ : ℝ) (g : Metric4)
    (φ : Function4) (p : Four) {R : Mat3} (hR : IsUnit R.det) {N : ℝ} (hN : N ≠ 0) (V : Axis → ℝ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) (U : ι → ADMFirstOrderState) (i : ι) :
    -(∑ j : ι × ADMWaveSlot, admFrameReducedLower γ g φ p R N V metric scalar field (i,some none) j *
        admFrameState R (U j.1) j.2) / N = admReducedBoxLower γ g φ p N V metric scalar (field i) U := by
  have he := admFrameReducedLower_mulVec γ g φ p hR N V metric scalar field U (i,some none)
  unfold mulVec dotProduct at he
  rw [he]
  simp only [admFrameForcing, neg_mul, neg_neg]
  exact mul_div_cancel_left₀ _ hN

theorem admReducedBoxLower_readout (γ : ℝ) (g : Metric4) (φ : Function4) (p : Four)
    (N : ℝ) (V : Axis → ℝ) (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ)
    (scalar : (ι → ℝ) →ₗ[ℝ] ℝ) (U : ι → ADMFirstOrderState) :
    let m := fun a b => (metric a b).comp reducedFieldReadout
    let dm := fun k a b => (metric a b).comp (reducedCoordinateReadout N V k)
    let ψ := scalar.comp reducedFieldReadout
    (∀ a b, m a b U = metric a b (fun i => (U i).2.2)) ∧
      (∀ k a b, dm k a b U = metric a b (fun i => waveCoordinateDerivative N V k (U i))) ∧
      ψ U = scalar (fun i => (U i).2.2) ∧
      (∀ a b, admReducedBoxLower γ g φ p N V metric scalar (some (a,b)) =
        reducedMetricBoxLower γ g φ p m dm ψ a b) ∧
      admReducedBoxLower γ g φ p N V metric scalar none = reducedScalarBoxLower γ g φ p m ψ := by
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩

private theorem d4_linearFieldReadout [Fintype ι] (l : (ι → ℝ) →ₗ[ℝ] ℝ)
    {f : ι → Function4} {p : Four} (hf : ∀ i, DifferentiableAt ℝ (f i) p) (k : Index) :
    d4 (fun q => l (fun i => f i q)) k p = l (fun i => d4 (f i) k p) := by
  let L := l.toContinuousLinearMap
  change d4 (L ∘ fun q => fun i => f i q) k p = _
  rw [d4, fderiv_comp p L.differentiableAt (differentiableAt_pi.mpr hf),
    ContinuousLinearMap.fderiv, fderiv_pi hf]
  rfl

/-- On ADM states of the fields, the metric lower matrix entry recovers the
actual reduced coupling with both the space and coordinate-time derivatives. -/
theorem admReducedBoxLower_metric_iff [Fintype ι] {γ : ℝ} {g : Metric4} {φ : Function4} {p : Four}
    {N : Function4} {V : Four → Axis → ℝ} {f : ι → Function4} (hN : N p ≠ 0)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun q => g q a b) p) (hdet : IsUnit (g p).det)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hφ : ContDiffAt ℝ 2 φ p)
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) p) (i j : Index) (J : ℝ) :
    let m : Metric4 := fun q => Matrix.of fun a b => metric a b (fun k => f k q)
    let ψ : Function4 := fun q => scalar (fun k => f k q)
    (∀ᶠ q in 𝓝 p, (m q).IsSymm) →
    ((metricScalarRicciVariation γ g m φ ψ p i j -
      (waveGaugeCovariantDerivative γ g m φ ψ p i j + waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 = J) ↔
    box g (fun q => m q i j) p = -2 * J + admReducedBoxLower γ g φ p (N p) (V p) metric scalar
      (some (i,j)) (fun k => admScalarWaveState N V (f k) p)) := by
  intro m ψ hms
  let U := fun k => admScalarWaveState N V (f k) p
  obtain ⟨hvalue, hcoord, hscalar, hmetric, _⟩ :=
    admReducedBoxLower_readout γ g φ p (N p) (V p) metric scalar U
  have hm (a b : Index) : ContDiffAt ℝ 2 (fun q => m q a b) p :=
    (metric a b).toContinuousLinearMap.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr hf)
  have hψ : DifferentiableAt ℝ ψ p := scalar.toContinuousLinearMap.differentiableAt.comp p
    (differentiableAt_pi.mpr fun k => (hf k).differentiableAt two_ne_zero)
  have hd (k a b : Index) : ((metric a b).comp (reducedCoordinateReadout (N p) (V p) k)) U =
      matrixD m k p a b := by
    rw [hcoord k a b, matrixD_apply]
    simp_rw [U, waveCoordinateDerivative_state hN]
    exact (d4_linearFieldReadout (metric a b) (fun r => (hf r).differentiableAt two_ne_zero) k).symm
  rw [show admReducedBoxLower γ g φ p (N p) (V p) metric scalar (some (i,j)) U = _ from
    congrArg (fun F : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => F U) (hmetric i j)]
  exact reducedMetricBox_iff hg hm hdet hgs hms hφ hψ hvalue hd hscalar i j J

/-- On ADM states of the fields, the scalar lower matrix entry recovers the
value coupling in the reduced scalar equation. -/
theorem admReducedBoxLower_scalar_iff {γ : ℝ} {g : Metric4} {φ : Function4} {p : Four}
    (N : Function4) (V : Four → Axis → ℝ) (f : ι → Function4)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ) (J : ℝ) :
    let m : Metric4 := fun q => Matrix.of fun a b => metric a b (fun k => f k q)
    let ψ : Function4 := fun q => scalar (fun k => f k q)
    (scalarWaveVariation g m φ ψ p + ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p = J) ↔
    box g ψ p = J + admReducedBoxLower γ g φ p (N p) (V p) metric scalar none
      (fun k => admScalarWaveState N V (f k) p) := by
  intro m ψ
  let U := fun k => admScalarWaveState N V (f k) p
  obtain ⟨hvalue, _, hscalar, _, he⟩ := admReducedBoxLower_readout γ g φ p (N p) (V p) metric scalar U
  rw [show admReducedBoxLower γ g φ p (N p) (V p) metric scalar none U = _ from
    congrArg (fun F : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => F U) he]
  exact reducedScalarBox_iff hvalue hscalar J

private theorem reducedCoordinateDerivative_smooth {N : Function4} {V : Four → Axis → ℝ}
    {U : Four → ADMFirstOrderState} (hN : ContDiff ℝ ∞ N)
    (hV : ∀ j, ContDiff ℝ ∞ (fun p => V p j)) (hU : ContDiff ℝ ∞ U) (k : Index) :
    ContDiff ℝ ∞ (fun p => waveCoordinateDerivative (N p) (V p) k (U p)) := by
  have hW (j : Axis) : ContDiff ℝ ∞ (fun p => (U p).2.1 j) :=
    (contDiff_apply ℝ ℝ j).comp hU.snd.fst
  refine Fin.cases ?_ (fun j => hW j) k
  simp only [waveCoordinateDerivative, Fin.cases_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, waveNormal, waveSpatial, LinearMap.fst_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
  exact (hN.mul hU.fst).add (ContDiff.sum fun j _ => (hV j).mul (hW j))

set_option maxRecDepth 1024 in
/-- The reduced first-jet coupling is a smooth compact coefficient on a compact
ADM extension when the extended background scalar is also compactly supported. -/
theorem ADMCompactExtension.reducedLower_smoothCompact [Fintype ι] [DecidableEq ι]
    {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}
    (A : ADMCompactExtension G N V K) (γ : ℝ) {φ : Function4}
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    (metric : Index → Index → (ι → ℝ) →ₗ[ℝ] ℝ) (scalar : (ι → ℝ) →ₗ[ℝ] ℝ)
    (field : ι → Option (Index × Index)) (i j : ι × ADMWaveSlot) :
    let C : Function4 := fun p => admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p)
      (A.shift p) metric scalar field i j
    ContDiff ℝ ∞ C ∧ HasCompactSupport C := by
  let Z : ι × ADMWaveSlot → ℝ := Pi.single j 1
  let U (p : Four) := reducedFrameReadout (A.frame p) Z
  let m (_p : Four) (a b : Index) := (metric a b).comp reducedFieldReadout
  let dm (p : Four) (k a b : Index) := (metric a b).comp (reducedCoordinateReadout (A.lapse p) (A.shift p) k)
  let ψ (_p : Four) := scalar.comp reducedFieldReadout
  let L (p : Four) := admReducedBoxLower γ A.metric φ p (A.lapse p) (A.shift p) metric scalar (field i.1) (U p)
  have hC (p : Four) : (admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
      metric scalar field i j) = if i.2 = some none then -A.lapse p * L p else 0 := by
    rw [admFrameReducedLower, LinearMap.toMatrix'_apply]
    by_cases hi : i.2 = some none
    · simp only [admFrameReducedLowerMap, LinearMap.pi_apply, hi, ↓reduceIte, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.comp_apply, L, U, Z]
    · simp only [admFrameReducedLowerMap, LinearMap.pi_apply, hi, ↓reduceIte, LinearMap.zero_apply]
  have hU (r : ι) : ContDiff ℝ ∞ (fun p => U p r) := by
    change ContDiff ℝ ∞ (fun p => admUnframeState (A.frame p) (fun k => Z (r,k)))
    refine contDiff_const.prodMk ((contDiff_pi.mpr fun a => ?_).prodMk contDiff_const)
    change ContDiff ℝ ∞ (fun p => ∑ b : Axis, (A.frame p)⁻¹ a b * Z (r,some (some b)))
    exact ContDiff.sum fun b _ => (A.frameInverse_smooth a b).mul contDiff_const
  have hv : ContDiff ℝ ∞ (fun p => fun r => (U p r).2.2) :=
    contDiff_pi.mpr fun r => (hU r).snd.snd
  have hm (a b : Index) : ContDiff ℝ ∞ (fun p => m p a b (U p)) :=
    (metric a b).toContinuousLinearMap.contDiff.comp hv
  have hdm (k a b : Index) : ContDiff ℝ ∞ (fun p => dm p k a b (U p)) :=
    (metric a b).toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun r =>
      reducedCoordinateDerivative_smooth A.lapse_smooth A.shift_smooth (hU r) k)
  have hψ : ContDiff ℝ ∞ (fun p => ψ p (U p)) := scalar.toContinuousLinearMap.contDiff.comp hv
  have hG (a b : Index) : ContDiff ℝ ∞ (fun p => (A.metric p)⁻¹ a b) :=
    contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (A.metric_smooth a b).contDiffOn)
      (fun p _ => A.metric_det_ne p) a b)
  have hLm (p : Four) (a b : Index) :
      admReducedBoxLower γ A.metric φ p (A.lapse p) (A.shift p) metric scalar (some (a,b)) (U p) =
        reducedMetricBoxLower γ A.metric φ p (m p) (dm p) (ψ p) a b (U p) :=
    congrArg (fun f : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => f (U p))
      ((admReducedBoxLower_readout γ A.metric φ p (A.lapse p) (A.shift p) metric scalar (U p)).2.2.2.1 a b)
  have hLψ (p : Four) :
      admReducedBoxLower γ A.metric φ p (A.lapse p) (A.shift p) metric scalar none (U p) =
        reducedScalarBoxLower γ A.metric φ p (m p) (ψ p) (U p) :=
    congrArg (fun f : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => f (U p))
      (admReducedBoxLower_readout γ A.metric φ p (A.lapse p) (A.shift p) metric scalar (U p)).2.2.2.2
  have hL : ContDiff ℝ ∞ L := by
    rcases hf : field i.1 with (_ | ⟨a,b⟩)
    · have he : L = fun p => reducedScalarBoxLower γ A.metric φ p (m p) (ψ p) (U p) := by
        funext p
        simp only [L, hf, hLψ]
      rw [he]
      exact reducedScalarBoxLower_smooth A.metric_smooth hG hφ hm hψ
    · have he : L = fun p => reducedMetricBoxLower γ A.metric φ p (m p) (dm p) (ψ p) a b (U p) := by
        funext p
        simp only [L, hf, hLm]
      rw [he]
      exact reducedMetricBoxLower_smooth A.metric_smooth hG hφ hm hdm hψ a b
  dsimp only
  refine ⟨?_, HasCompactSupport.intro (A.compact.union hφK) ?_⟩
  · simp only [hC]
    by_cases hi : i.2 = some none
    · simpa only [hi, ↓reduceIte] using A.lapse_smooth.neg.mul hL
    · simpa only [hi, ↓reduceIte] using (contDiff_const (c := (0 : ℝ)))
  · intro p hp
    have hpg : p ∉ A.region := fun h => hp (Or.inl h)
    have hpφ : p ∉ tsupport φ := fun h => hp (Or.inr h)
    have ho : ∀ᶠ q in 𝓝 p, q ∉ tsupport φ := (isClosed_tsupport φ).isOpen_compl.mem_nhds hpφ
    have hφ₀ : φ =ᶠ[𝓝 p] fun _ => 0 := ho.mono fun _ hq => image_eq_zero_of_notMem_tsupport hq
    have hL₀ : L p = 0 := by
      unfold L
      rcases field i.1 with (_ | ⟨a,b⟩)
      · rw [hLψ]
        exact congrArg (fun f : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => f (U p))
          (reducedScalarBoxLower_eq_zero (γ := γ) (g := A.metric) hφ₀ (m p) (ψ p))
      · rw [hLm]
        exact congrArg (fun f : (ι → ADMFirstOrderState) →ₗ[ℝ] ℝ => f (U p))
          (reducedMetricBoxLower_eq_zero (γ := γ) (A.metric_outside hpg) hφ₀ (m p) (dm p) (ψ p) a b)
    simp [hC, hL₀]

end QG.Scalar.Fields
