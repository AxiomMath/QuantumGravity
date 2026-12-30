import QG.Scalar.Fields.Slices.ADMCompactReducedEinsteinSolve
import QG.Scalar.Fields.Slices.ADMRecoverCoupledFullSlab

/-! The compact reduced Einstein–scalar solve with its framed state retained. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (assemble_symm)

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

/-- The first-order coupling for the reduced Einstein–scalar equations. -/
def reducedEinsteinScalarCoupling (A : ADMCompactExtension G N V K) (γ : ℝ) (φ : Function4)
    (i j : ReducedEinsteinScalarSlot × ADMWaveSlot) (p : Four) : ℝ :=
  admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
    reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel i j

/-- A signed compact reduced solve with the full framed evolution and the
original reduced equations available on the whole open solve slab. -/
theorem exists_framedReducedEinsteinScalar_of_zeroCollar (A : ADMCompactExtension G N V K)
    {lo a b hi : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbh : b < hi) (γ : ℝ)
    {φ : Function4} (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    {J : Metric4} {F : Function4}
    (hJ : ∀ i j, ContDiff ℝ ∞ (fun p => J p i j))
    (hJK : ∀ i j, HasCompactSupport (fun p => J p i j))
    (hJs : ∀ p, (J p).IsSymm) (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F)
    (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x, J (t,x) = 0 ∧ F (t,x) = 0) :
    ∃ z : ReducedEinsteinScalarSlot → Four → ADMWaveSlot → ℝ,
      (∀ i j, ContinuousOn (fun p => z i p j) (Icc lo hi ×ˢ univ)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => z i p j) (Ioo lo hi ×ˢ univ)) ∧
      (∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3),
        A.FramedCoupledEquation (fun i q => reducedSymmetricBoxSource (J q) (F q) i)
          (A.reducedEinsteinScalarCoupling γ φ) z p) ∧
      (∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x i, z i (t,x) = 0) ∧
      (∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3), ∀ i,
        z i p = admFrameState (A.frame p)
          (admScalarWaveState A.lapse A.shift (fun q => z i q none) p)) ∧
      ∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3),
        ReducedEinsteinScalarEquations γ A.metric (reducedSymmetricMetric fun i q => z i q none)
          φ (fun q => z none q none) p (J p) (F p) := by
  let B (i : ReducedEinsteinScalarSlot) (p : Four) := reducedSymmetricBoxSource (J p) (F p) i
  let C := A.reducedEinsteinScalarCoupling γ φ
  have hB (i : ReducedEinsteinScalarSlot) : ContDiff ℝ ∞ (B i) := by
    rcases i with _ | i
    · exact hF
    · exact (contDiff_const (c := (-2 : ℝ))).mul (hJ i.1.1 i.1.2)
  have hBK (i : ReducedEinsteinScalarSlot) : HasCompactSupport (B i) := by
    rcases i with _ | i
    · exact hFK
    · exact (hJK i.1.1 i.1.2).mul_left
  have hB₀ (t : ℝ) (ht : t ∈ if forward then Icc lo a else Icc b hi) (x : Space3)
      (i : ReducedEinsteinScalarSlot) : B i (t,x) = 0 := by
    rcases hzero t ht x with ⟨hJ₀,hF₀⟩
    cases i <;> simp [B, reducedSymmetricBoxSource, hJ₀, hF₀]
  have hC (i j : ReducedEinsteinScalarSlot × ADMWaveSlot) :
      ContDiff ℝ ∞ (C i j) ∧ HasCompactSupport (C i j) :=
    A.reducedLower_smoothCompact γ hφ hφK reducedSymmetricMetricReadout reducedScalarReadout
      reducedEinsteinScalarLabel i j
  have hrow (i : ReducedEinsteinScalarSlot) (j : ADMWaveSlot) (l : ReducedEinsteinScalarSlot × ADMWaveSlot)
      (p : Four) (hj : j ≠ some none) : C (i,j) l p = 0 :=
    admFrameReducedLower_zero_row γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
      reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel (i,j) l hj
  obtain ⟨z, hc, hs, he, hz, hbox⟩ := A.exists_framedCovariantCoupledWave_of_zeroCollar
    forward hla hab hbh B hB hBK C (fun i j => (hC i j).1) (fun i j => (hC i j).2) hrow hB₀
  let u (i : ReducedEinsteinScalarSlot) (p : Four) := z i p none
  refine ⟨z, hc, hs, he, hz, fun p hp i => (hbox p hp i).2, ?_⟩
  intro p hp
  have hO : IsOpen (Ioo lo hi ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hu (i : ReducedEinsteinScalarSlot) : ContDiffOn ℝ ∞ (u i) (Ioo lo hi ×ˢ univ) := hs i none
  have huc (i : ReducedEinsteinScalarSlot) : ContDiffAt ℝ 2 (u i) p :=
    ((hu i).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  have hg (i j : Index) : ContDiffAt ℝ 2 (fun q => A.metric q i j) p :=
    ((A.metric_smooth i j).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hgs : ∀ᶠ q in 𝓝 p, (A.metric q).IsSymm := Eventually.of_forall fun q =>
    assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (A.inverseSpatial_pos q).inv.1)
  have hφ₂ : ContDiffAt ℝ 2 φ p := (hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hN := (A.lapse_pos p).ne'
  have hR : IsUnit (A.frame p).det := isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne'
  have hcomp := reducedEinsteinScalar_components_iff (γ := γ) (V := A.shift) (F := F p)
    hN huc hg hgs (isUnit_iff_ne_zero.mpr (A.metric_det_ne p)) hφ₂ (hJs p)
  have he := hcomp.mp fun i => by
    have h := (hbox p hp i).1
    have hstate (j : ReducedEinsteinScalarSlot) := (hbox p hp j).2
    simp only [hstate] at h
    change box A.metric (u i) p = B i p - (∑ j : ReducedEinsteinScalarSlot × ADMWaveSlot,
      admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
        reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel (i,some none) j *
        admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (u j.1) p) j.2) / A.lapse p at h
    rw [sub_eq_add_neg, ← neg_div, admFrameReducedLower_normal_div γ A.metric φ p hR hN (A.shift p)
      reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel
      (fun j => admScalarWaveState A.lapse A.shift (u j) p) i] at h
    exact h
  exact ⟨he.1, he.2⟩

end ADMCompactExtension

end QG.Scalar.Fields
