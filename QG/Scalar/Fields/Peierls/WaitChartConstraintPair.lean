import QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
import QG.Scalar.Fields.Peierls.WaitCompactAffineSlice

/-! Compact gauge orthogonality for a genuine stationary slice variation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow
open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private bounded_parameter from QG.Scalar.Fields.Peierls.WaitCompactAffineSlice
open private canonical_tangent_of_coordinate_ray from QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection
open private conformalEvaluation longitudinalEvaluation longitudinalEvaluation_apply
  from QG.Scalar.Geometry.Flow.GraphTensorRates
open private partialD_add_right from QG.Scalar.Geometry.Dirichlet.VariationOrbit

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

/-- The genuine stationary chart tangent annihilates every compact
Hamiltonian gauge direction at the same background. The smooth ray is
chosen within the stationary ball, so all four constraints hold along it. -/
theorem stationarySlice_compactGaugePair {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (hv : SmoothEnergy v)
    {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hmK : HasCompactSupport m)
    (hY : ∀ i, ContDiff ℝ 2 (Y i)) (hYK : ∀ i, HasCompactSupport (Y i)) :
    let z := Canonical.Energy.data y
    let p := Canonical.Energy.potentials (B.lift y)
    let U := candidateRayVelocity c v (stationarySliceChartDirection B y v).2
    Integrable (fun x => pairing (generator c z p m Y x) (U x)) ∧
      fullCanonicalForm (generator c z p m Y) U = 0 := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (energy_ray_ball hy (hv 2))
  obtain ⟨a,ha,haB,haId⟩ := bounded_parameter hε
  have ha₀ : a 0 = 0 := haId.self_of_nhds
  let f (s : ℝ) := y + a s • v
  have hf (s : ℝ) : inBall B.radius (f s) := hBall (haB s)
  have hfs (s : ℝ) : SmoothEnergy (f s) := fun d => x_add (hyS d) (x_smul _ (hv d))
  have hf₀ : f 0 = y := by simp [f,ha₀]
  have hCoord (d : ℕ) : ContDiff ℝ ∞ (coordinates d ∘ f) := by
    have he (s : ℝ) : coordinates d (f s) = coordinates d y + a s • coordinates d v := by
      change coordinates d (y + a s • v) = _
      rw [coordinates_add (hyS d) (x_smul _ (hv d)),coordinates_smul _ (hv d)]
    change ContDiff ℝ ∞ (fun s => coordinates d (f s))
    simp_rw [he]
    exact contDiff_const.add (ha.smul contDiff_const)
  let F (q : ℝ × Space3) := DS.translate (-q.2) (f q.1)
  let G (q : ℝ × Space3) := coordinates 2 (F q)
  let P (q : ℝ × Space3) := B.w (G q)
  have hG : ContDiff ℝ ∞ G := by
    exact contDiffOn_univ.mp (by simpa only [univ_prod_univ] using
      translated_family_coordinates (I := univ) (fun s _ => hfs s) (fun d => (hCoord d).contDiffOn) 2)
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    have hA : inBall B.radius (F q) :=
      ⟨X_translate (hf q.1).1 _,by rw [xNorm_translate]; exact (hf q.1).2⟩
    exact (B.graph_analytic _ (reading_coordinates_ball B hA)).contDiffAt.comp q hG.contDiffAt
  have hPos (k : Component) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => position (f q.1) k q.2) := by
    apply contDiffOn_univ.mp
    apply ((positionEvaluation 2 k 0).contDiff.comp hG).contDiffOn.congr
    intro q _
    change position (f q.1) k q.2 = positionEvaluation 2 k 0 (G q)
    rw [positionEvaluation_eq le_rfl ((smoothEnergy_translate (hfs q.1) (-q.2)) 2),
      position_translate_neg,zero_add]
  have hVel (k : Component) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => velocity (f q.1) k q.2) := by
    apply contDiffOn_univ.mp
    apply ((velocityEvaluation 2 k 0).contDiff.comp hG).contDiffOn.congr
    intro q _
    change velocity (f q.1) k q.2 = velocityEvaluation 2 k 0 (G q)
    rw [velocityEvaluation_eq le_rfl ((smoothEnergy_translate (hfs q.1) (-q.2)) 2),
      velocity_translate_neg,zero_add]
  have hConf : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (B.lift (f q.1)).1.1 q.2) := by
    apply contDiffOn_univ.mp
    apply ((conformalEvaluation 0).contDiff.comp hP).contDiffOn.congr
    intro q _
    change (realizeAux (B.w (coordinates 2 (f q.1)))).1.1 q.2 = (realizeAux (P q)).1.1 0
    rw [show P q = auxShift q.2 (B.w (coordinates 2 (f q.1))) from B.graph_translate (hf q.1) q.2,
      realizeAux_shift]
    simp [shiftAuxFields]
  have hAux (i j : Axis) : ContDiff ℝ ∞ (fun q : ℝ × Space3 =>
      QG.Geometry.longitudinal (B.lift (f q.1)).1.2 i j q.2) := by
    apply contDiffOn_univ.mp
    apply ((longitudinalEvaluation 0 i j).contDiff.comp hP).contDiffOn.congr
    intro q _
    change QG.Geometry.longitudinal (B.lift (f q.1)).1.2 i j q.2 = longitudinalEvaluation 0 i j (P q)
    rw [longitudinalEvaluation_apply,
      show P q = auxShift q.2 (B.w (coordinates 2 (f q.1))) from B.graph_translate (hf q.1) q.2,
      realizeAux_shift]
    simp [StationaryEnergy.lift, QG.Geometry.longitudinal, QG.Geometry.divergence, shiftAuxFields,
      partialD_add_right]
  let z s := Canonical.Energy.data (f s)
  let p s := Canonical.Energy.potentials (B.lift (f s))
  have hM (i j : Axis) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).metric c (p q.1) q.2 i j) := by
    simp_rw [z,p,Canonical.Energy.metric_data]
    exact (((contDiff_const.add hConf).mul contDiff_const).add (contDiff_const.mul (hPos (tt i j))))
  have hT (i j : Axis) : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).momentum c (p q.1) q.2 i j) := by
    simp_rw [z,p,Canonical.Energy.momentum_data]
    convert ((hVel (tt i j)).div_const c.kappa).add (hAux i j) using 1
    ext q
    simp [spatialMomentum,QG.Geometry.longitudinal,QG.Geometry.divergence]
    ring
  have hΦ : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).phi q.2) := hPos sc
  have hPi : ContDiff ℝ ∞ (fun q : ℝ × Space3 => (z q.1).pi q.2) := hVel sc
  have hFamily : HamiltonianFamily c z p := ⟨fun i j => (hM i j).of_le (by simp),
    fun i j => (hT i j).of_le (by simp),hΦ.of_le (by simp),hPi.of_le (by simp)⟩
  have hStat (s : ℝ) := (B.constrained _ (hf s) (hfs s)).1
  have hR (s : ℝ) : RegularState c (z s) (p s) := by
    have H := Canonical.Energy.regularPoint_of_stationary (hStat s) (hfs s)
    refine ⟨regularMetric_of_posDef H.metric H.positive,H.symmetric,H.momentum,?_,?_⟩
    · exact ((hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    · exact ((hPi.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
  have hEquations s := stationary_adm_equations (hfs s) (hStat s)
  have hC (r : Space3) : HasDerivAt (fun s => QG.Geometry.SpatialSimilarity.scalarResidual c (z s) (p s) r) 0 0 :=
    (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (.of_forall fun s => (hEquations s r).1)
  have hMomentum (i : Axis) (r : Space3) : HasDerivAt
      (fun s => QG.Geometry.SpatialSimilarity.momentumResidual c (z s) (p s) r i) 0 0 :=
    (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (.of_forall fun s => (hEquations s r).2 i)
  have hPair := fullCanonicalForm_compactGauge_of_linearizedConstraints hFamily (.of_forall hR)
    (fun i j => (hM i j).of_le (by simp)) (fun i j => (hT i j).of_le (by simp))
    ((hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    ((hPi.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) hC hMomentum hm hmK hY hYK
  have hDeriv : HasDerivAt (fun s => coordinates 2 (f s)) (coordinates 2 v) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v)).const_add (coordinates 2 y)
    apply (by simpa only [one_smul] using h : HasDerivAt
      (fun s : ℝ => coordinates 2 y + s • coordinates 2 v) (coordinates 2 v) 0).congr_of_eventuallyEq
    filter_upwards [haId] with s hs
    simp only [f,coordinates_add (hyS 2) (x_smul _ (hv 2)),coordinates_smul _ (hv 2),show a s = s from hs]
  have hDir (r : Space3) : direction c z p r = candidateRayVelocity c v (stationarySliceChartDirection B y v).2 r := by
    obtain ⟨hH,hP,hφ,hπ⟩ := canonical_tangent_of_coordinate_ray B (.of_forall hfs) (hf 0) hv hDeriv r
    rw [hf₀] at hH hP hφ hπ
    apply direction_ext
    · ext i j
      change deriv (fun s => (z s).metric c (p s) r i j) 0 = _
      simp_rw [z,p,Canonical.Energy.metric_data]
      exact (hH i j).deriv
    · ext i j
      change deriv (fun s => (z s).momentum c (p s) r i j) 0 = _
      simp_rw [z,p,Canonical.Energy.momentum_data]
      exact (hP i j).deriv
    · exact hφ.deriv
    · exact hπ.deriv
  rw [funext hDir,show z 0 = Canonical.Energy.data y by simp [z,hf₀],
    show p 0 = Canonical.Energy.potentials (B.lift y) by simp [p,hf₀]] at hPair
  exact hPair

end QG.Scalar.Fields
