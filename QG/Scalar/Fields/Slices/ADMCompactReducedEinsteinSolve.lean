import QG.Scalar.Fields.Slices.ADMRecoverCoupled
import QG.Scalar.Fields.Slices.ReducedWaveSymmetricFields
import QG.Scalar.Fields.Slices.ReducedWaveBackgroundGerm

/-! Signed compact-coefficient solves of the reduced Einstein–scalar equations. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (assemble_symm)

/-- The reduced equations with a symmetric covariant metric source and a scalar source. -/
structure ReducedEinsteinScalarEquations (γ : ℝ) (g m : Metric4) (φ ψ : Function4)
    (p : Four) (J : Tensor) (F : ℝ) : Prop where
  metric (i j : Index) : metricScalarRicciVariation γ g m φ ψ p i j -
    (waveGaugeCovariantDerivative γ g m φ ψ p i j + waveGaugeCovariantDerivative γ g m φ ψ p j i) / 2 = J i j
  scalar : scalarWaveVariation g m φ ψ p + ∑ a, scalarWaveGauge γ g m φ ψ p a * d4 φ a p = F

theorem ReducedEinsteinScalarEquations.congr_background {γ : ℝ} {g g' m : Metric4}
    {φ φ' ψ : Function4} {p : Four} {J : Tensor} {F : ℝ}
    (h : ReducedEinsteinScalarEquations γ g m φ ψ p J F)
    (hg : g =ᶠ[𝓝 p] g') (hφ : φ =ᶠ[𝓝 p] φ')
    (hg₂ : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hm₂ : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p) (hdet : IsUnit (g p).det)
    (hφ₁ : DifferentiableAt ℝ φ p) (hψ₁ : DifferentiableAt ℝ ψ p) :
    ReducedEinsteinScalarEquations γ g' m φ' ψ p J F :=
  ⟨fun i j => (reducedMetricResidual_congr_background hg hφ hg₂ hm₂ hdet hφ₁ hψ₁ i j).symm.trans
      (h.metric i j),
    (reducedScalarResidual_congr_background hg hφ).symm.trans h.scalar⟩

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

/-- Solve the reduced equations on the compact extension from zero data in
either time orientation. The metric force used by the scalar wave solver is
the componentwise `-2` multiple of the covariant reduced metric source. -/
theorem exists_reducedEinsteinScalar_of_zeroCollar (A : ADMCompactExtension G N V K)
    {lo a b hi : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbh : b < hi) (γ : ℝ)
    {φ : Function4} (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    {J : Metric4} {F : Function4}
    (hJ : ∀ i j, ContDiff ℝ ∞ (fun p => J p i j))
    (hJK : ∀ i j, HasCompactSupport (fun p => J p i j))
    (hJs : ∀ p, (J p).IsSymm) (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F)
    (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x, J (t,x) = 0 ∧ F (t,x) = 0) :
    ∃ (m : Metric4) (ψ : Function4),
      (∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) (Ioo lo hi ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ ψ (Ioo lo hi ×ˢ univ) ∧
      (∀ p, (m p).IsSymm) ∧
      (∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x, m (t,x) = 0 ∧ ψ (t,x) = 0) ∧
      ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), ReducedEinsteinScalarEquations γ A.metric m φ ψ p (J p) (F p) := by
  let B (i : ReducedEinsteinScalarSlot) (p : Four) := reducedSymmetricBoxSource (J p) (F p) i
  let C (i j : ReducedEinsteinScalarSlot × ADMWaveSlot) (p : Four) :=
    admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
      reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel i j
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
  obtain ⟨u, hu, hu₀, hbox⟩ := A.exists_covariantCoupledWave_of_zeroCollar forward hla hab hbh
    B hB hBK C (fun i j => (hC i j).1) (fun i j => (hC i j).2) hrow hB₀
  refine ⟨reducedSymmetricMetric u, u none, fun i j => hu _, hu none, reducedSymmetricMetric_symm u, ?_, ?_⟩
  · intro t ht x
    exact ⟨Matrix.ext fun i j => hu₀ t ht x (some (symmetricMetricSlot i j)), hu₀ t ht x none⟩
  intro p hp
  have hp' : p ∈ Ioo lo hi ×ˢ (univ : Set Space3) :=
    ⟨⟨hla.trans hp.1.1,hp.1.2.trans hbh⟩, mem_univ _⟩
  have hO : IsOpen (Ioo lo hi ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have huc (i : ReducedEinsteinScalarSlot) : ContDiffAt ℝ 2 (u i) p :=
    ((hu i).contDiffAt (hO.mem_nhds hp')).of_le (by simp)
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
    have h := hbox p hp i
    change box A.metric (u i) p = B i p - (∑ j : ReducedEinsteinScalarSlot × ADMWaveSlot,
      admFrameReducedLower γ A.metric φ p (A.frame p) (A.lapse p) (A.shift p)
        reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel (i,some none) j *
        admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (u j.1) p) j.2) / A.lapse p at h
    rw [sub_eq_add_neg, ← neg_div, admFrameReducedLower_normal_div γ A.metric φ p hR hN (A.shift p)
      reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel
      (fun j => admScalarWaveState A.lapse A.shift (u j) p) i] at h
    exact h
  exact ⟨he.1,he.2⟩

end ADMCompactExtension

/-- Choose localized coefficients and solve once. On the part of the compact
carrier inside the open solve slab, the solution also satisfies the reduced
equations for the original regular wait. -/
theorem wait_exists_compactReducedEinsteinScalar {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {K : Set Four} (hK : IsCompact K) (hKI : K ⊆ interior d i ×ˢ (univ : Set Space3))
    {lo a b top : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbt : b < top)
    {J : Metric4} {F : Function4} (hJ : ∀ i j, ContDiff ℝ ∞ (fun p => J p i j))
    (hJK : ∀ i j, HasCompactSupport (fun p => J p i j))
    (hJs : ∀ p, (J p).IsSymm) (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F)
    (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ x, J (t,x) = 0 ∧ F (t,x) = 0) :
    ∃ (A : ADMCompactExtension (fun p => (waitSpatialMetric e d i p)⁻¹) (waitLapse e d i)
        (fun p j => waitShift e d i p j) K) (φ' : Function4) (m : Metric4) (ψ : Function4),
      A.region ⊆ interior d i ×ˢ (univ : Set Space3) ∧
      ContDiff ℝ ∞ φ' ∧ HasCompactSupport φ' ∧ tsupport φ' ⊆ interior d i ×ˢ (univ : Set Space3) ∧
      (∀ p ∈ K, φ' =ᶠ[𝓝 p] Canonical.waitScalar e d i) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) (Ioo lo top ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ ψ (Ioo lo top ×ˢ univ) ∧
      (∀ p, (m p).IsSymm) ∧
      (∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ x, m (t,x) = 0 ∧ ψ (t,x) = 0) ∧
      (∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), ReducedEinsteinScalarEquations c.gamma A.metric m φ' ψ p (J p) (F p)) ∧
      ∀ p ∈ K, p.1 ∈ Ioo a b → ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m
        (Canonical.waitScalar e d i) ψ p (J p) (F p) := by
  obtain ⟨A,hA⟩ := wait_exists_admCompactExtension e hd hi hK hKI
  have hS : IsOpen (interior d i ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨φ',hφ',hφ'C,hφ'S,hφ'near⟩ := exists_admCompactScalarSource hS hK hKI
    (waitWaveCoefficient_smooth e hd hi .scalar)
  obtain ⟨m,ψ,hm,hψ,hms,hdatum,hlocal⟩ := A.exists_reducedEinsteinScalar_of_zeroCollar
    forward hla hab hbt c.gamma hφ' hφ'C hJ hJK hJs hF hFK hzero
  refine ⟨A,φ',m,ψ,hA,hφ',hφ'C,hφ'S,hφ'near,hm,hψ,hms,hdatum,hlocal,?_⟩
  intro p hp ht
  have hO : IsOpen (Ioo lo top ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hp' : p ∈ Ioo lo top ×ˢ (univ : Set Space3) :=
    ⟨⟨hla.trans ht.1,ht.2.trans hbt⟩, mem_univ _⟩
  have hg₂ (a b : Index) : ContDiffAt ℝ 2 (fun q => A.metric q a b) p :=
    ((A.metric_smooth a b).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hm₂ (a b : Index) : ContDiffAt ℝ 2 (fun q => m q a b) p :=
    ((hm a b).contDiffAt (hO.mem_nhds hp')).of_le (by simp)
  exact (hlocal p ⟨ht, mem_univ _⟩).congr_background
    (wait_admCompactExtension_metric_near e hd hi hKI A hp) (hφ'near p hp)
    hg₂ hm₂ (isUnit_iff_ne_zero.mpr (A.metric_det_ne p)) (hφ'.differentiable (by simp) p)
    ((hψ.contDiffAt (hO.mem_nhds hp')).differentiableAt (by simp))

end QG.Scalar.Fields
