import QG.Scalar.Fields.Slices.ADMFramedPropagation
import QG.Scalar.Fields.Slices.ADMCoupledWaveSolve
import QG.Scalar.Fields.Peierls.WaitGaugeCompactSystem
import QG.Scalar.Fields.Peierls.WaitEulerVariation
import QG.Scalar.Fields.Slices.ADMCompactReducedEinsteinSolve
import QG.Scalar.Fields.Slices.WaitGreenSource

/-! A compactly carried reduced solution with signed zero data has zero gauge covector. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields
open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)
open QG.Scalar.Geometry.Gauge (matrixD_apply)
open private sum_adm_block from QG.Scalar.Fields.Slices.ADMCoupledWaveSolve
open private gaugeFramedBlock_germ from QG.Scalar.Fields.Peierls.WaitGaugeCompactSystem

private theorem d4_zero_of_germ {f : Function4} {p : Four} (h : f =ᶠ[𝓝 p] 0) (i : Index) :
    d4 f i p = 0 := by
  rw [d4, h.fderiv_eq]
  exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 i)) (hasFDerivAt_const (x := p) (c := (0 : ℝ))).fderiv

private theorem loweredWaveGauge_zero_of_germs (γ : ℝ) (g : Metric4) (φ : Function4)
    {m : Metric4} {ψ : Function4} {p : Four} (hm : m =ᶠ[𝓝 p] 0) (hψ : ψ =ᶠ[𝓝 p] 0) :
    loweredWaveGauge γ g m φ ψ =ᶠ[𝓝 p] 0 := by
  have hD (i j k : Index) : (fun q => d4 (fun r => m r j k) i q) =ᶠ[𝓝 p] 0 := by
    have he : (fun q => m q j k) =ᶠ[𝓝 p] 0 :=
      hm.fun_comp (fun M : Tensor => M j k)
    have hd : fderiv ℝ (fun q => m q j k) =ᶠ[𝓝 p] fderiv ℝ (0 : Function4) := he.fderiv
    filter_upwards [hd] with q hq
    change (fderiv ℝ (fun r => m r j k) q) (unit4 i) = 0
    rw [hq, fderiv_zero]
    rfl
  filter_upwards [hm, hψ, eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (hD i j)] with q hm₀ hψ₀ hd
  change m q = 0 at hm₀
  change ψ q = 0 at hψ₀
  have hnum (b i j : Index) : connectionNumerator m q b i j = 0 := by
    simp [connectionNumerator, matrixD_apply, hd]
  have hc (a i j : Index) : connectionVariation g m q a i j = 0 := by
    simp [connectionVariation, hm₀, hnum, raise]
  have hz : scalarWaveGauge γ g m φ ψ q = 0 := by
    funext a
    simp [scalarWaveGauge, contractedConnectionVariation, hc, hψ₀]
  simp [loweredWaveGauge, hz]

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

private theorem gaugeFrame_zero_of_germs (A : ADMCompactExtension G N V K)
    (γ : ℝ) (g : Metric4) (φ : Function4)
    {m : Metric4} {ψ : Function4} {p : Four} (hm : m =ᶠ[𝓝 p] 0) (hψ : ψ =ᶠ[𝓝 p] 0) :
    (fun q (i : Index × ADMWaveSlot) =>
      A.gaugeFramedState (fun k r => loweredWaveGauge γ g m φ ψ r k) i.1 q i.2) =ᶠ[𝓝 p] 0 := by
  have hv := loweredWaveGauge_zero_of_germs γ g φ hm hψ
  let u (k : Index) (q : Four) := loweredWaveGauge γ g m φ ψ q k
  have hw (k : Index) : u k =ᶠ[𝓝 p] (fun _ => 0) := hv.fun_comp (fun v => v k)
  have hGauge (k : Index) : A.gaugeFramedState u k =ᶠ[𝓝 p]
      A.gaugeFramedState (fun _ _ => 0) k := gaugeFramedBlock_germ A (hw k)
  filter_upwards [eventually_all.mpr hGauge] with q hq
  funext i
  change A.gaugeFramedState u i.1 q i.2 = 0
  rw [hq i.1]
  rcases i with ⟨k, _ | (_ | l)⟩ <;>
    simp [gaugeFramedState, admScalarWaveState, admFrameState, admUnitNormalD, admNormalD, mulVec, dotProduct, d4]

end ADMCompactExtension

/-- The complete-source Ward equation and signed homogeneous uniqueness
kill the gauge covector of the same localized reduced solution. The
germs outside the target supply the equation there by vanishing. -/
theorem wait_loweredWaveGauge_zero_on_slab {c : Constants} {x : Realized c}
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
      scalarWaveVariation g m φ ψ p + (∑ a, scalarWaveGauge c.gamma g m φ ψ p a * d4 φ a p) = J.2 p)
    {a b L : ℝ} (forward : Bool) (hab : a ≤ b) (hsub : Icc a b ⊆ interior d i)
    (hL : 0 < L)
    (hspeed : ∀ p (v : Space3),
      (fun j => v j) ∈ admVelocities (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p) → ‖v‖ ≤ L)
    (hdata : ∀ r : Space3, let p : Four := ((if forward then a else b),r)
      (m =ᶠ[𝓝 p] 0) ∧ (ψ =ᶠ[𝓝 p] 0))
    (hout : ∀ p : Four, p.1 ∈ Icc a b → p ∉ K → (m =ᶠ[𝓝 p] 0) ∧ (ψ =ᶠ[𝓝 p] 0)) :
    ∀ p : Four, p.1 ∈ Icc a b →
      loweredWaveGauge c.gamma (Canonical.waitMetric e d i) m (Canonical.waitScalar e d i) ψ p = 0 := by
  obtain ⟨C,hC,hCK,_,hZ,hEq⟩ :=
    wait_gaugeWave_compactSystem_of_reduced_germ e hd hi hK hKS A hm hms hψ hJ hMetric hScalar
  obtain ⟨M,hM,hBound⟩ := A.coupledBulk_bounded C (fun k l => (hC k l).continuous) hCK
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let u (k : Index) (q : Four) := loweredWaveGauge c.gamma g m φ ψ q k
  let z (q : Four) (j : Index × ADMWaveSlot) := A.gaugeFramedState u j.1 q j.2
  have hla := (hsub ⟨le_rfl,hab⟩).1
  have hbh := (hsub ⟨hab,le_rfl⟩).2
  have he (q : Four) (hq : q.1 ∈ Icc a b) (j : Index × ADMWaveSlot) :
      d4 (fun p => z p j) 0 q +
        (∑ k : Axis, ∑ l, A.coupledPrincipal k q j l * d4 (fun p => z p l) k.succ q) =
        ∑ l, A.coupledLower C q j l * z q l := by
    by_cases hqK : q ∈ K
    · have h := congrFun (hEq j.1 q hqK) j.2
      simp only [ADMCompactExtension.coupledPrincipal, admFrameSystemPrincipal, Matrix.of_apply,
        ADMCompactExtension.coupledLower, add_mul, Finset.sum_add_distrib, z]
      have hP (k : Axis) := sum_adm_block
        (admFramePrincipal (A.frame q) (A.lapse q) (A.shift q) (fun l => axis k l))
        (fun i j => d4 (fun p => A.gaugeFramedState u i p j) k.succ q) j.1 j.2
      have hB := sum_adm_block (admFrameLower A.metric A.frame A.lapse A.shift q)
        (fun i j => A.gaugeFramedState u i q j) j.1 j.2
      simp only [hP, hB]
      simpa only [Pi.add_apply, Finset.sum_apply, z, u, g, φ] using h
    · obtain ⟨hm₀,hψ₀⟩ := hout q hq hqK
      have hv : z =ᶠ[𝓝 q] 0 := A.gaugeFrame_zero_of_germs c.gamma g φ hm₀ hψ₀
      have hvD (l : Index × ADMWaveSlot) (k : Index) : d4 (fun p => z p l) k q = 0 :=
        d4_zero_of_germ (hv.fun_comp (fun v => v l)) k
      simp only [hv.eq_of_nhds, Pi.zero_apply, mul_zero, Finset.sum_const_zero, hvD, add_zero]
  have hz0 (r : Space3) : z ((if forward then a else b),r) = 0 :=
    (A.gaugeFrame_zero_of_germs c.gamma g φ (hdata r).1 (hdata r).2).eq_of_nhds
  have hz (j : Index × ADMWaveSlot) :
      ContDiffOn ℝ 1 (fun q => z q j) (interior d i ×ˢ univ) :=
    (hZ j.1 j.2).of_le (by simp)
  intro p hp
  have h := A.framed_state_zero_of_homogeneous (A.coupledLower C) forward hla hbh hL hM
    hspeed hz hz0 he (fun q _ => hBound q) hp
  funext k
  exact congrFun h (k,none)

/-- A neighborhood of vanishing lowered gauge turns the reduced equations
into the certified Euler source derivative on the actual wait. -/
theorem wait_hasDerivAt_fieldEq_of_reduced_zero_gauge {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {m : Metric4} {ψ : Function4} {J : Source} {p : Four} (hp : p.1 ∈ interior d i)
    (hm : ∀ a b, ContDiffAt ℝ 2 (fun q => m q a b) p)
    (hψ : ContDiffAt ℝ 2 ψ p)
    (hgauge : loweredWaveGauge c.gamma (Canonical.waitMetric e d i) m
      (Canonical.waitScalar e d i) ψ =ᶠ[𝓝 p] 0)
    (hReduced : ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m
      (Canonical.waitScalar e d i) ψ p (reducedWaitRicciSource c (Canonical.waitMetric e d i) J p) (J.2 p)) :
    HasDerivAt (fun t : ℝ => ScalarModel.fieldEq c
      (Canonical.waitMetric e d i + t • m) (Canonical.waitScalar e d i + t • ψ) p)
      (J.1 p,J.2 p) 0 := by
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hpS : p ∈ S := ⟨hp,mem_univ _⟩
  have hg (a b : Index) : ContDiffAt ℝ 2 (fun q => g q a b) p :=
    ((waitWaveCoefficient_smooth e hd hi (.metric a b)).contDiffAt (hS.mem_nhds hpS)).of_le (by simp)
  have hφ : ContDiffAt ℝ 2 φ p :=
    ((waitWaveCoefficient_smooth e hd hi .scalar).contDiffAt (hS.mem_nhds hpS)).of_le (by simp)
  obtain ⟨_, _, hreg⟩ := actualWait_metric_regularity (e := e) hd hi
  have hdet : IsUnit (g p).det := isUnit_iff_ne_zero.mpr (hreg p hp).2.ne
  have hZ : loweredWaveGauge c.gamma g m φ ψ p = 0 := hgauge.eq_of_nhds
  have hRaised : scalarWaveGauge c.gamma g m φ ψ p = 0 := by
    have he := congrArg (fun v : Form4 => (g p)⁻¹ *ᵥ v) hZ
    rwa [loweredWaveGauge, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at he
  have hD (a b : Index) : waveGaugeCovariantDerivative c.gamma g m φ ψ p a b = 0 := by
    unfold waveGaugeCovariantDerivative
    have he : (fun q => loweredWaveGauge c.gamma g m φ ψ q b) =ᶠ[𝓝 p] 0 :=
      hgauge.fun_comp (fun v => v b)
    rw [d4_zero_of_germ he a, hZ]
    simp
  change ReducedEinsteinScalarEquations c.gamma g m φ ψ p (reducedWaitRicciSource c g J p) (J.2 p) at hReduced
  exact hasDerivAt_fieldEq_of_lowered_source hg hm hφ hψ hdet (hreg p hp).1
    (wait_fieldEq_interior e hd hi hp)
    (fun a b => by
      change metricScalarRicciVariation c.gamma g m φ ψ p a b =
        -c.gamma * traceAdjust (g p) (loweredSourceTensor g J.1 p) a b
      simpa only [hD, zero_add, zero_div, sub_zero, reducedWaitRicciSource, Matrix.smul_apply,
        smul_eq_mul] using hReduced.metric a b)
    (by
      change scalarWaveVariation g m φ ψ p = J.2 p
      simpa only [hRaised, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using hReduced.scalar)

end QG.Scalar.Fields
