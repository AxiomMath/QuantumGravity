import QG.Scalar.Fields.Slices.ADMScalarLower
import QG.Scalar.Fields.Slices.ADMCompactExtension

/-! Smooth localized scalar-wave lower coefficients and forcing. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (det_assemble)

/-- The flat first-order lower matrix only copies the normal derivative into
the time equation of the undifferentiated field. -/
def admFlatLower : Matrix ADMWaveSlot ADMWaveSlot ℝ :=
  Matrix.of fun i j => i.elim ((Pi.single j (1 : ℝ) : ADMWaveSlot → ℝ) (some none)) fun _ => 0

private theorem d4_zero_of_eventually_constant {f : Function4} {p : Four} {c : ℝ}
    (hf : f =ᶠ[𝓝 p] fun _ => c) (i : Index) : d4 f i p = 0 := by
  unfold d4
  rw [hf.fderiv_eq]
  simp

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

/-- The spacetime metric reconstructed from the extended lapse, shift and inverse spatial metric. -/
def metric (A : ADMCompactExtension G N V K) (p : Four) : Tensor :=
  assemble (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p)

theorem metric_smooth (A : ADMCompactExtension G N V K) (i j : Index) :
    ContDiff ℝ ∞ (fun p => A.metric p i j) := by
  let b (p : Four) (i : Axis) := ∑ j, (A.inverseSpatial p)⁻¹ i j * A.shift p j
  have hb (i : Axis) : ContDiff ℝ ∞ (fun p => b p i) :=
    ContDiff.sum fun j _ => (A.spatial_smooth i j).mul (A.shift_smooth j)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact ((A.lapse_smooth.pow 2).neg).add
      (ContDiff.sum fun i _ => (hb i).mul (A.shift_smooth i))
  · exact hb j
  · exact hb i
  · exact A.spatial_smooth i j

theorem metric_det_ne (A : ADMCompactExtension G N V K) (p : Four) :
    (A.metric p).det ≠ 0 := by
  have h := (A.inverseSpatial_pos p).inv
  rw [metric, det_assemble _ _ _ (isHermitian_iff_isSymm.mp h.1)]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (A.lapse_pos p).ne')) h.det_pos.ne'

theorem metric_near (A : ADMCompactExtension G N V K) {p : Four} (hp : p ∈ K) :
    A.metric =ᶠ[𝓝 p] fun q => assemble (G q)⁻¹ (N q) (V q) := by
  obtain ⟨hG, hN, hV⟩ := A.near p hp
  filter_upwards [hG, hN, hV] with q hGq hNq hVq
  simp only [metric, hGq, hNq, hVq]

theorem metric_outside (A : ADMCompactExtension G N V K) {p : Four} (hp : p ∉ A.region) :
    A.metric =ᶠ[𝓝 p] fun _ => assemble 1 1 0 := by
  filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hp] with q hq
  obtain ⟨hG, hN, hV⟩ := A.outside q hq
  simp [metric, hG, hN, hV]

theorem lower_eq_flat_outside (A : ADMCompactExtension G N V K) {p : Four} (hp : p ∉ A.region) :
    admFrameLower A.metric A.frame A.lapse A.shift p = admFlatLower := by
  have hneigh : ∀ᶠ q in 𝓝 p, q ∈ A.regionᶜ := A.compact.isClosed.isOpen_compl.mem_nhds hp
  obtain ⟨_, hN, hV⟩ := A.outside p hp
  have hR := A.frame_outside hp
  have hN' (i : Index) : d4 A.lapse i p = 0 :=
    d4_zero_of_eventually_constant (hneigh.mono fun q hq => (A.outside q hq).2.1) i
  have hV' (j : Axis) (i : Index) : d4 (fun q => A.shift q j) i p = 0 :=
    d4_zero_of_eventually_constant (hneigh.mono fun q hq =>
      congrFun (A.outside q hq).2.2 j) i
  have hR' (a b : Axis) (i : Index) : d4 (fun q => A.frame q a b) i p = 0 :=
    d4_zero_of_eventually_constant (hneigh.mono fun q hq =>
      congrArg (fun T : Mat3 => T a b) (A.frame_outside hq)) i
  have hg' (a b i : Index) : d4 (fun q => A.metric q a b) i p = 0 :=
    d4_zero_of_eventually_constant ((A.metric_outside hp).mono fun q hq =>
      congrArg (fun T : Tensor => T a b) hq) i
  have hΓ (k i j : Index) : connection A.metric p k i j = 0 := by
    simp [connection, hg']
  have hDer (i : Index) (U : ADMFirstOrderState) : admFrameDerivative A.frame i p U = 0 := by
    funext k
    rcases k with _ | (_ | k) <;> simp [admFrameDerivative, hR']
  have hLow (U : ADMFirstOrderState) :
      admScalarLower A.metric A.lapse A.shift p U = (0, 0, U.1) := by
    simp [admScalarLower_apply, hΓ, hV', hN', hN, hV, admNormalD, Pi.zero_def]
  ext i j
  simp only [admFrameLower_apply, hDer, Pi.zero_apply, add_zero, mulVec_zero,
    Finset.sum_const_zero, hLow, hR]
  rcases i with _ | (_ | i) <;> simp [admFlatLower, admFrameState, admUnframeState]

/-- The lower framed coefficient is the flat constant plus a smooth compact correction. -/
theorem lowerCorrection (A : ADMCompactExtension G N V K) (i j : ADMWaveSlot) :
    let f : Function4 := fun p => admFrameLower A.metric A.frame A.lapse A.shift p i j - admFlatLower i j
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  have hs := admFrameLower_smooth A.metric_smooth A.metric_det_ne A.frame_smooth
    (fun p => (A.frame_det_pos p).ne') A.lapse_smooth (fun p => (A.lapse_pos p).ne') A.shift_smooth i j
  refine ⟨hs.sub contDiff_const, HasCompactSupport.intro A.compact fun p hp => ?_⟩
  simp [f, A.lower_eq_flat_outside hp]

/-- A smooth compact wave source has smooth compact framed forcing coordinates. -/
theorem forcing_smoothCompact (A : ADMCompactExtension G N V K)
    {F : Function4} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (i : ADMWaveSlot) :
    ContDiff ℝ ∞ (fun p => admFrameForcing (A.lapse p) (F p) i) ∧
      HasCompactSupport (fun p => admFrameForcing (A.lapse p) (F p) i) := by
  rcases i with _ | (_ | i)
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · exact ⟨A.lapse_smooth.neg.mul hF, hFc.mul_left⟩
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

end ADMCompactExtension

/-- On the compact target set, the metric from the extension agrees locally with
the canonical wait metric, including its connection jets. -/
theorem wait_admCompactExtension_metric_near {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) {K : Set Four}
    (hKS : K ⊆ interior d i ×ˢ (univ : Set Space3))
    (A : ADMCompactExtension (fun p => (waitSpatialMetric e d i p)⁻¹) (waitLapse e d i)
      (fun p j => waitShift e d i p j) K) {p : Four} (hp : p ∈ K) :
    A.metric =ᶠ[𝓝 p] Canonical.waitMetric e d i := by
  have hS : IsOpen (interior d i ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  filter_upwards [A.metric_near hp, hS.mem_nhds (hKS hp)] with q hq hqS
  have hqi := hqS.1
  have hd := (wait_ADM_positive e hd hi hqi).1.det_pos.ne'
  rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)] at hq


/-- A locally smooth scalar source has a compact global representative
which agrees with it on a neighborhood of the target region. -/
theorem exists_admCompactScalarSource {S K : Set Four} {F : Function4}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S) (hF : ContDiffOn ℝ ∞ F S) :
    ∃ F' : Function4, ContDiff ℝ ∞ F' ∧ HasCompactSupport F' ∧
      tsupport F' ⊆ S ∧ ∀ p ∈ K, F' =ᶠ[𝓝 p] F := by
  obtain ⟨χ, hχ, hC, hsub, _, hOne⟩ := exists_admNeighborhoodCutoff hS hK hKS
  let F' : Function4 := fun p => χ p * F p
  have hSupport : tsupport F' ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨F', ?_, hC.mul_right, hSupport.trans hsub, fun p hp => ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ S
    · exact hχ.contDiffAt.mul (hF.contDiffAt (hS.mem_nhds hp))
    · have hn : ∀ᶠ q in 𝓝 p, q ∈ (tsupport χ)ᶜ :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hp (hsub h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact hn.mono fun q hq => by simp [F', image_eq_zero_of_notMem_tsupport hq]
  · exact (hOne p hp).mono fun q hq => by simp [F', hq]

theorem admScalar_box_congr_metric {g g' : Metric4} {p : Four}
    (hg : g =ᶠ[𝓝 p] g') (u : Function4) : box g u p = box g' u p := by
  have he := hg.self_of_nhds
  have hd (a b i : Index) : d4 (fun q => g q a b) i p = d4 (fun q => g' q a b) i p := by
    unfold d4
    have h : (fun q => g q a b) =ᶠ[𝓝 p] (fun q => g' q a b) :=
      hg.mono fun q hq => congrArg (fun T : Tensor => T a b) hq
    rw [h.fderiv_eq]
  have hΓ (k i j : Index) : connection g p k i j = connection g' p k i j := by
    simp only [connection, he, hd]
  simp only [box, he, hΓ]

end QG.Scalar.Fields
