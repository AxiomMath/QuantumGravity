import QG.Scalar.Fields.Peierls.WaitRestoredADMPath
import QG.Scalar.Fields.Peierls.WaitRestoredSmoothChart

/-! The affine ADM path of the exact restored Green difference. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets

set_option maxHeartbeats 1700000

/-- The selected restored Green difference is smooth and symmetric on the
same open signed wait used in its Legendre construction. -/
theorem wait_restoredVariation_smooth {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source} {u : ℝ → Potential 2}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) :
    let S := interior d i ×ˢ (univ : Set Space3)
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    (∀ j k, ContDiffOn ℝ ∞ (fun q => W.1 q j k) S) ∧
      ContDiffOn ℝ ∞ W.2 S ∧ ∀ q ∈ S, (W.1 q).IsSymm := by
  intro S g φ W
  let U := ret - adv
  let X := wait_flatGaugeCorrectionVector e d i u
  let V : Source := (Null.lie g X, fun q => fderiv ℝ φ q (X q))
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hReg := wait_development_regular e hd hi
  have hg (j k : Index) : ContDiffOn ℝ ∞ (fun q => g q j k) S :=
    contDiffOn_infty.mpr fun n => hReg.metric j k n
  have hφ : ContDiffOn ℝ ∞ φ S := contDiffOn_infty.mpr hReg.scalar
  have hX := wait_flatGaugeCorrectionVector_smooth e hd hi hu
  have hU₁ : ContDiffOn ℝ ∞ U.1 S :=
    contDiffOn_infty.mpr fun n => ((hr.1 n).1.sub (ha.1 n).1).mono fun _ hp => hp.1
  have hU₂ : ContDiffOn ℝ ∞ U.2 S :=
    contDiffOn_infty.mpr fun n => ((hr.1 n).2.sub (ha.1 n).2).mono fun _ hp => hp.1
  have hV₁ (j k : Index) : ContDiffOn ℝ ∞ (fun q => V.1 q j k) S := lie_entry_smooth hS hg hX j k
  have hV₂ : ContDiffOn ℝ ∞ V.2 S := (hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX
  have hUs (p : Four) (hp : p ∈ S) : (U.1 p).IsSymm := by
    change (ret.1 p - adv.1 p)ᵀ = _
    rw [Matrix.transpose_sub,(hr.2 p hp.1).1.eq,(ha.2 p hp.1).1.eq]
    rfl
  have hVs (p : Four) (hp : p ∈ S) : (V.1 p).IsSymm := by
    apply lie_isSymm
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (hReg.signature q hq).1
  refine ⟨fun j k => ?_,hU₂.add hV₂,fun q hq => ?_⟩
  · have hEntry : ContDiffOn ℝ ∞ (fun q => U.1 q j k) S := by
      intro q hq
      exact (contDiffAt_metric_iff.mp (hU₁.contDiffAt (hS.mem_nhds hq)) j k).contDiffWithinAt
    exact hEntry.add (hV₁ j k)
  · change (U.1 q + V.1 q)ᵀ = _
    rw [Matrix.transpose_add,(hUs q hq).eq,(hVs q hq).eq]
    rfl

/-- On the exact restored covariant direction, the affine ADM ray realizes
the original Legendre and Euler derivatives at each signed interior point. -/
theorem wait_restored_ADMPath {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source} {u : ℝ → Potential 2}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    let h := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun j q => waitShift e d i q j
    let H (s : ℝ) (q : Four) := h q + s • boundarySpatialVariation W.1 q
    let L (s : ℝ) (q : Four) := N q + s * boundaryLapseVariation N V W.1 q
    let X (s : ℝ) (k : Axis) (q : Four) := V k q + s * boundaryShiftVariation h V W.1 k q
    let Ψ := affineScalar φ W.2
    (∀ q : Four, q.1 ∈ interior d i →
      HasDerivAt (fun s : ℝ => fieldEq c (g + s • W.1) (φ + s • W.2) q) 0 0) →
    ∀ q : Four, q.1 ∈ interior d i →
      let D := boundaryLegendreDirection c g φ W q
      (∀ j k, HasDerivAt (fun s => tensorLegendreRate c (H s) (L s) (X s) q j k)
        (D.momentum j k) 0) ∧
      HasDerivAt (fun s => scalarLegendreRate (H s) (L s) (X s) (Ψ s) q) D.pi 0 ∧
      HasDerivAt (fun s : ℝ => fieldEq c (admMetric (H s) (L s) (X s)) (Ψ s) q) 0 0 := by
  intro g φ W h N V H L X Ψ hHom q hq D
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  obtain ⟨U,hU⟩ := wait_openADM e hd hi
  obtain ⟨hW,hψ,hSym⟩ := wait_restoredVariation_smooth e hd hi hr ha hu
  have hSub : S ⊆ U ×ˢ (univ : Set Space3) := prod_mono hU.interior_subset subset_rfl
  obtain ⟨hP,hπ,hE⟩ := restoredADMPath_local (c := c) (W := W) hS
    (fun j k => (hU.spatial_smooth j k).mono hSub) (hU.lapse_smooth.mono hSub)
    (fun j => (hU.shift_smooth j).mono hSub) (hU.scalar_smooth.mono hSub)
    hW hψ (fun p hp => ⟨(wait_ADM_positive e hd hi hp.1).1,(wait_ADM_positive e hd hi hp.1).2.1⟩)
    hSym (q := q) ⟨hq,mem_univ _⟩
  exact ⟨hP,hπ,hE 0 (hHom q hq)⟩

/-- The affine ADM ray and canonical strong chart ray have identical
configuration and multiplier slots on the signed slice. The canonical
momenta have the same first derivatives as the two geometric momenta. -/
theorem wait_restored_chartRay_slots {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {t : ℝ} (ht : t ∈ interior d i) {W : Source}
    {a w : Auxiliary 2} {v : Amp} (hv : SmoothEnergy v)
    (ha : e.lift (Canonical.segment e d i t) = realizeAux a) :
    let y := Canonical.segment e d i t
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let h := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun j q => waitShift e d i q j
    let H (s : ℝ) (q : Four) := h q + s • boundarySpatialVariation W.1 q
    let L (s : ℝ) (q : Four) := N q + s * boundaryLapseVariation N V W.1 q
    let X (s : ℝ) (k : Axis) (q : Four) := V k q + s * boundaryShiftVariation h V W.1 k q
    let Ψ := affineScalar φ W.2
    let Z (r : Space3) := boundaryLegendreDirection c g φ W (t,r)
    (∀ r, candidateRayMetricRate c v w r = (Z r).metric) →
    (∀ r, candidateRayMomentumRate c v w r = (Z r).momentum) →
    (∀ r, (Z r).phi = position v sc r) →
    (∀ r, (Z r).pi = velocity v sc r) →
    (∀ r, (realizeAux w).2.1 r = boundaryLapseVariation N V W.1 (t,r)) →
    (∀ j r, (realizeAux w).2.2 j r = boundaryShiftVariation h V W.1 j (t,r)) →
    (∀ s : ℝ, (fun r => H s (t,r)) = spatialMetric c (y + s • v) (realizeAux (a + s • w)) ∧
      (fun r => L s (t,r)) = 1 + (realizeAux (a + s • w)).2.1 ∧
      (∀ j, (fun r => X s j (t,r)) = (realizeAux (a + s • w)).2.2 j) ∧
      (fun r => Ψ s (t,r)) = (Energy.data (y + s • v)).phi) ∧
    (∀ (r : Space3) (j k : Axis), HasDerivAt (fun s : ℝ =>
      (candidateRayData y v s).momentum c (candidateRayPotentials a w s) r j k)
      ((Z r).momentum j k) 0) ∧
    (∀ r, HasDerivAt (fun s : ℝ => (Energy.data (y + s • v)).pi r) (Z r).pi 0) ∧
    (∀ r, tensorLegendreRate c (H 0) (L 0) (X 0) (t,r) =
      (Energy.data y).momentum c (Energy.potentials (realizeAux a)) r ∧
      scalarLegendreRate (H 0) (L 0) (X 0) (Ψ 0) (t,r) = (Energy.data y).pi r) := by
  intro y g φ h N V H L X Ψ Z hH hP hφ hπ hL hX
  have hBr := segment_branch e hd hi ht
  have hReg := Energy.regularPoint_of_stationary hBr.stationary hBr.smooth
  change Energy.RegularPoint c y (e.lift y) at hReg
  rw [ha] at hReg
  have hAffP (s : ℝ) (r : Space3) :=
    candidateRay_momentum_affine (hBr.smooth 2) (hv 2) hReg
      (realizeAux_contDiff_one a) (realizeAux_contDiff_one w) s r
  refine ⟨fun s => ⟨?_,?_,fun j => ?_,?_⟩, fun r j k => ?_, fun r => ?_,fun r => ?_⟩
  · funext r
    rw [← Energy.metric_data]
    change H s (t,r) = (candidateRayData y v s).metric c (candidateRayPotentials a w s) r
    rw [candidateRay_metric_affine (hBr.smooth 2) (hv 2),hH]
    change spatialMetric c y (e.lift y) r + s • (Z r).metric = _
    rw [ha, Energy.metric_data]
  · funext r
    rw [realizeAux_affine]
    change 1 + (e.lift y).2.1 r + s * boundaryLapseVariation N V W.1 (t,r) =
      1 + ((realizeAux a).2.1 r + s * (realizeAux w).2.1 r)
    rw [ha,hL]
    ring
  · funext r
    rw [realizeAux_affine]
    change (e.lift y).2.2 j r + s * boundaryShiftVariation h V W.1 j (t,r) =
      (realizeAux a).2.2 j r + s * (realizeAux w).2.2 j r
    rw [ha,hX]
  · funext r
    change φ (t,r) + s * W.2 (t,r) = (candidateRayData y v s).phi r
    rw [(candidateRay_scalar_affine (hBr.smooth 2) (hv 2) s).1]
    change position y sc r + s * W.2 (t,r) = position y sc r + s * position v sc r
    rw [← hφ r]
    rfl
  · have hf (s : ℝ) :
        (candidateRayData y v s).momentum c (candidateRayPotentials a w s) r j k =
          (Energy.data y).momentum c (Energy.potentials (realizeAux a)) r j k +
            s * (Z r).momentum j k := by
      have he := congrArg (fun M : Mat3 => M j k) (hAffP s r)
      simpa only [hP, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using he
    have hd : HasDerivAt (fun s : ℝ =>
        (Energy.data y).momentum c (Energy.potentials (realizeAux a)) r j k +
          s * (Z r).momentum j k) ((Z r).momentum j k) 0 := by
      simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const ((Z r).momentum j k)).const_add
        ((Energy.data y).momentum c (Energy.potentials (realizeAux a)) r j k))
    exact hd.congr_of_eventuallyEq (.of_forall hf)
  · have he (s : ℝ) : (Energy.data (y + s • v)).pi r =
        (Energy.data y).pi r + s * (Z r).pi := by
      change (candidateRayData y v s).pi r = _
      rw [(candidateRay_scalar_affine (hBr.smooth 2) (hv 2) s).2,hπ r]
      rfl
    simp_rw [he]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (Z r).pi).const_add ((Energy.data y).pi r))
  · have h₁ : H 0 = h := by funext p; simp [H]
    have h₂ : L 0 = N := by funext p; simp [L]
    have h₃ : X 0 = V := by funext j p; simp [X]
    rw [h₁,h₂,h₃,show Ψ 0 = φ from affineScalar_zero ..]
    have hm := wait_legendre_momenta_eq_canonical e hd hi (p := (t,r)) ht
    change tensorLegendreRate c h N V (t,r) = spatialMomentum c y (e.lift y) r ∧
      scalarLegendreRate h N V φ (t,r) = velocity y sc r at hm
    rw [ha] at hm
    rw [Energy.momentum_data]
    exact hm

end QG.Scalar.Fields
