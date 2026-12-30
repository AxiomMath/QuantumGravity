import QG.Scalar.Fields.Peierls.WaitGaugeFramedCoupling

/-! The homogeneous gauge system on a compact subset of the open wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

/-- The framed scalar wave state of each gauge component. -/
def gaugeFramedState (A : ADMCompactExtension G N V K) (u : Index → Function4)
    (k : Index) (p : Four) : ADMWaveSlot → ℝ :=
  admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (u k) p)

theorem gaugeFramedState_smooth (A : ADMCompactExtension G N V K)
    {u : Index → Function4} {S : Set Four} (hS : IsOpen S)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) S) (k : Index) (j : ADMWaveSlot) :
    ContDiffOn ℝ ∞ (fun p => A.gaugeFramedState u k p j) S := by
  have hd (i : Index) := contDiffOn_d4_of_isOpen hS (hu k) i
  rcases j with _ | (_ | j)
  · exact hu k
  · change ContDiffOn ℝ ∞ (fun p => (d4 (u k) 0 p -
        ∑ j : Axis, A.shift p j * d4 (u k) j.succ p) / A.lapse p) S
    exact ((hd 0).sub (ContDiffOn.sum fun j _ =>
      (A.shift_smooth j).contDiffOn.mul (hd j.succ))).div A.lapse_smooth.contDiffOn
      (fun p _ => (A.lapse_pos p).ne')
  · change ContDiffOn ℝ ∞ (fun p => ∑ l : Axis, A.frame p j l * d4 (u k) l.succ p) S
    exact ContDiffOn.sum fun l _ => (A.frame_smooth j l).contDiffOn.mul (hd l.succ)

private theorem d4_eventuallyEq {p : Four} {u v : Function4} (h : u =ᶠ[𝓝 p] v) (i : Index) :
    d4 u i =ᶠ[𝓝 p] d4 v i :=
  h.fderiv.fun_comp fun L => L (unit4 i)

private theorem gaugeFramedBlock_germ (A : ADMCompactExtension G N V K)
    {u v : Index → Function4} {p : Four} {k : Index} (h : u k =ᶠ[𝓝 p] v k) :
    A.gaugeFramedState u k =ᶠ[𝓝 p] A.gaugeFramedState v k := by
  filter_upwards [h, eventually_all.mpr fun i => d4_eventuallyEq h i] with q he hd
  funext j
  rcases j with _ | (_ | j)
  · exact he
  · simp only [gaugeFramedState, admFrameState, admScalarWaveState, admUnitNormalD, admNormalD, hd]
  · simp only [gaugeFramedState, admFrameState, admScalarWaveState, hd]

private theorem box_gaugeComponent_congr (g : Metric4) {u v : Function4} {p : Four}
    (h : u =ᶠ[𝓝 p] v) : box g u p = box g v p := by
  have h₁ (i : Index) := (d4_eventuallyEq h i).eq_of_nhds
  have h₂ (i j : Index) := (d4_eventuallyEq (d4_eventuallyEq h j) i).eq_of_nhds
  simp only [box, h₁, h₂]

/-- The gauge block on the compact target uses the metric of the ADM
extension and the coupling of the original gauge wave equation. -/
theorem gaugeFramedState_equation (A : ADMCompactExtension G N V K)
    {u : Index → Function4} {S : Set Four} (hS : IsOpen S)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) S) {p : Four} (hp : p ∈ S)
    {g : Metric4} {φ : Function4} (γ : ℝ) (hg : A.metric =ᶠ[𝓝 p] g)
    (k : Index)
    (hBox : box g (u k) p = gaugeCoordinateForce γ g φ p k (gaugeCoordinateJet u p)) :
    let z := A.gaugeFramedState u
    (fun j => d4 (fun q => z k q j) 0 p) +
      (∑ l : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis l j) *ᵥ
        (fun j => d4 (fun q => z k q j) l.succ p)) =
      admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z k p +
        (fun j => ∑ l : Index × ADMWaveSlot,
          gaugeFramedCoupling γ g φ A.frame A.lapse A.shift (k,j) l p * z l.1 p l.2) := by
  obtain ⟨v, hv, _, _, hvu⟩ := exists_admCompactScalarSource
    (K := {p}) hS isCompact_singleton (singleton_subset_iff.mpr hp) (hu k)
  let w : Index → Function4 := fun _ => v
  have hnear : w k =ᶠ[𝓝 p] u k := hvu p (mem_singleton _)
  have hstate := A.gaugeFramedBlock_germ hnear
  have hstateD (l : Index) (j : ADMWaveSlot) :
      d4 (fun q => A.gaugeFramedState w k q j) l p =
      d4 (fun q => A.gaugeFramedState u k q j) l p :=
    (d4_eventuallyEq (hstate.fun_comp fun z => z j) l).eq_of_nhds
  have hdet := isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne'
  have hR : (A.frame p)ᵀ * A.frame p = ((A.inverseSpatial p)⁻¹)⁻¹ := by
    rw [A.frame_transpose_mul,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos p).det_pos.ne')]
  have he := admFramedScalarWave_equation (fun q => (A.inverseSpatial_pos q).inv)
    (fun j => (A.shift_smooth j).of_le (by simp)) (A.lapse_smooth.of_le (by simp)) A.lapse_pos
    (hv.of_le (by simp)) p hR hdet
    (fun j l => (A.frame_smooth j l).differentiable (by simp) p)
  change (fun j => d4 (fun q => A.gaugeFramedState w k q j) 0 p) +
      (∑ l : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis l j) *ᵥ
        (fun j => d4 (fun q => A.gaugeFramedState w k q j) l.succ p)) =
      admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ A.gaugeFramedState w k p +
        admFrameForcing (A.lapse p) (box A.metric v p) at he
  rw [hstate.eq_of_nhds, box_gaugeComponent_congr A.metric hnear,
    admScalar_box_congr_metric hg, hBox] at he
  simp only [hstateD] at he
  intro z
  have hJet : gaugeFramedCoordinateJet (A.frame p) (A.lapse p) (A.shift p)
      (fun l => z l.1 p l.2) = gaugeCoordinateJet u p :=
    gaugeFramedCoordinateJet_state (V := A.shift) hdet u p (A.lapse_pos p).ne'
  rw [gaugeFramedCoupling_eval γ g φ A.frame A.lapse A.shift p k
    (fun l => z l.1 p l.2), hJet]
  exact he

/-- Localize every entry of the homogeneous gauge coupling to a smooth
compactly supported coefficient without changing it on the target. -/
theorem exists_gaugeCompactCoupling (A : ADMCompactExtension G N V K)
    {g : Metric4} {φ : Function4} {S : Set Four} (hS : IsOpen S)
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hdet : ∀ p ∈ S, (g p).det ≠ 0) (γ : ℝ) :
    ∃ C : (Index × ADMWaveSlot) → (Index × ADMWaveSlot) → Function4,
      (∀ row col, ContDiff ℝ ∞ (C row col)) ∧
      (∀ row col, HasCompactSupport (C row col)) ∧
      (∀ row col, tsupport (C row col) ⊆ S) ∧
      ∀ row col p, p ∈ K →
        C row col =ᶠ[𝓝 p] gaugeFramedCoupling γ g φ A.frame A.lapse A.shift row col := by
  have hEntry (row col : Index × ADMWaveSlot) :=
    gaugeFramedCoupling_smooth hS hg hφ hdet (fun j k => (A.frameInverse_smooth j k).contDiffOn)
      A.lapse_smooth.contDiffOn (fun j => (A.shift_smooth j).contDiffOn) γ row col
  choose C hC hCompact hSupport hNear using
    fun row col => exists_admCompactScalarSource hS hK hKS (hEntry row col)
  exact ⟨C, hC, hCompact, hSupport, fun row col p hp => hNear row col p hp⟩

end ADMCompactExtension

/-- A smooth reduced metric–scalar solution with complete source gives a
homogeneous ADM system for its gauge covector on each compact interior
target, with a smooth compactly supported finite coupling. -/
theorem wait_gaugeWave_compactSystem_of_reduced_germ {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {K : Set Four} (hK : IsCompact K)
    (hKS : K ⊆ interior d i ×ˢ (univ : Set Space3))
    (A : ADMCompactExtension (fun p => (waitSpatialMetric e d i p)⁻¹) (waitLapse e d i)
      (fun p j => waitShift e d i p j) K)
    {m : Metric4} {ψ : Function4} {J : Source}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hMetric : ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      ∀ a b, metricScalarRicciVariation c.gamma g m φ ψ q a b -
        (waveGaugeCovariantDerivative c.gamma g m φ ψ q a b +
          waveGaugeCovariantDerivative c.gamma g m φ ψ q b a) / 2 =
        -c.gamma * traceAdjust (g q) (loweredSourceTensor g J.1 q) a b)
    (hScalar : ∀ p ∈ K,
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) = J.2 p) :
    let u (k : Index) (p : Four) :=
      loweredWaveGauge c.gamma (Canonical.waitMetric e d i) m (Canonical.waitScalar e d i) ψ p k
    let z := A.gaugeFramedState u
    ∃ C : (Index × ADMWaveSlot) → (Index × ADMWaveSlot) → Function4,
      (∀ row col, ContDiff ℝ ∞ (C row col)) ∧
      (∀ row col, HasCompactSupport (C row col)) ∧
      (∀ row col, tsupport (C row col) ⊆ interior d i ×ˢ (univ : Set Space3)) ∧
      (∀ k j, ContDiffOn ℝ ∞ (fun p => z k p j) (interior d i ×ˢ univ)) ∧
      ∀ k p, p ∈ K →
        (fun j => d4 (fun q => z k q j) 0 p) +
          (∑ l : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis l j) *ᵥ
            (fun j => d4 (fun q => z k q j) l.succ p)) =
          admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z k p +
            (fun j => ∑ l : Index × ADMWaveSlot, C (k,j) l p * z l.1 p l.2) := by
  intro u z
  let S := interior d i ×ˢ (univ : Set Space3)
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  obtain ⟨_, _, hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  have hg (a b : Index) : ContDiffOn ℝ ∞ (fun q => g q a b) S :=
    waitWaveCoefficient_smooth e hd hi (.metric a b)
  have hφ : ContDiffOn ℝ ∞ φ S := waitWaveCoefficient_smooth e hd hi .scalar
  have hdet (q : Four) (hq : q ∈ S) : (g q).det ≠ 0 := (hreg q hq.1).2.ne
  have hu (k : Index) : ContDiffOn ℝ ∞ (u k) S :=
    loweredWaveGauge_smooth_on hS hg hm (fun q hq => (hreg q hq.1).1) hms
      (fun q hq => isUnit_iff_ne_zero.mpr (hdet q hq)) hφ hψ c.gamma k
  obtain ⟨C, hC, hCompact, hSupport, hNear⟩ :=
    A.exists_gaugeCompactCoupling hS hK hKS hg hφ hdet c.gamma
  refine ⟨C, hC, hCompact, hSupport, fun k j => A.gaugeFramedState_smooth hS hu k j, ?_⟩
  intro k p hp
  have hBox := wait_gaugeWave_firstJet_of_reduced_germ e hd hi hm hms hψ hJ (hMetric p hp)
    (hKS hp).1 (hScalar p hp) k
  have he := A.gaugeFramedState_equation hS hu (hKS hp) c.gamma
    (wait_admCompactExtension_metric_near e hd hi hKS A hp) k hBox
  have hCoeff (row col : Index × ADMWaveSlot) :=
    (hNear row col p hp).eq_of_nhds
  simpa only [hCoeff] using he

theorem wait_gaugeWave_compactSystem_of_reduced {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {K : Set Four} (hK : IsCompact K)
    (hKS : K ⊆ interior d i ×ˢ (univ : Set Space3))
    (A : ADMCompactExtension (fun p => (waitSpatialMetric e d i p)⁻¹) (waitLapse e d i)
      (fun p j => waitShift e d i p j) K)
    {m : Metric4} {ψ : Function4} {J : Source}
    (hm : ∀ a b, ContDiffOn ℝ ∞ (fun q => m q a b) (interior d i ×ˢ univ))
    (hms : ∀ q ∈ interior d i ×ˢ (univ : Set Space3), (m q).IsSymm)
    (hψ : ContDiffOn ℝ ∞ ψ (interior d i ×ˢ univ))
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hMetric : ∀ q ∈ interior d i ×ˢ (univ : Set Space3),
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      ∀ a b, metricScalarRicciVariation c.gamma g m φ ψ q a b -
        (waveGaugeCovariantDerivative c.gamma g m φ ψ q a b +
          waveGaugeCovariantDerivative c.gamma g m φ ψ q b a) / 2 =
        -c.gamma * traceAdjust (g q) (loweredSourceTensor g J.1 q) a b)
    (hScalar : ∀ p ∈ K,
      let g := Canonical.waitMetric e d i
      let φ := Canonical.waitScalar e d i
      scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) = J.2 p) :
    let u (k : Index) (p : Four) :=
      loweredWaveGauge c.gamma (Canonical.waitMetric e d i) m (Canonical.waitScalar e d i) ψ p k
    let z := A.gaugeFramedState u
    ∃ C : (Index × ADMWaveSlot) → (Index × ADMWaveSlot) → Function4,
      (∀ row col, ContDiff ℝ ∞ (C row col)) ∧
      (∀ row col, HasCompactSupport (C row col)) ∧
      (∀ row col, tsupport (C row col) ⊆ interior d i ×ˢ (univ : Set Space3)) ∧
      (∀ k j, ContDiffOn ℝ ∞ (fun p => z k p j) (interior d i ×ˢ univ)) ∧
      ∀ k p, p ∈ K →
        (fun j => d4 (fun q => z k q j) 0 p) +
          (∑ l : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis l j) *ᵥ
            (fun j => d4 (fun q => z k q j) l.succ p)) =
          admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z k p +
            (fun j => ∑ l : Index × ADMWaveSlot, C (k,j) l p * z l.1 p l.2) := by
  refine wait_gaugeWave_compactSystem_of_reduced_germ e hd hi hK hKS A hm hms hψ hJ ?_ hScalar
  intro p hp
  filter_upwards [((isOpen_Ioo.prod isOpen_univ).mem_nhds (hKS hp))] with q hq
  exact hMetric q hq

end QG.Scalar.Fields
