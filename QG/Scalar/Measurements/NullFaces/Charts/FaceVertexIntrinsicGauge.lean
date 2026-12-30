import QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet

/-! Vertex-fixed inhomogeneous radial gauge for the normalized polar fields. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private faceCartesianDirection_scale faceCartesianAssemble faceCartesianAssemble_jet
  faceAngularY_smooth faceAngularDY_smooth faceAngularRadialY_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
open private compact_slice_coordinate_jets scalarJet_of_rescaled norm_smul_pos_space
  from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet

set_option autoImplicit false
set_option maxHeartbeats 1200000

private def vertexMean (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (q.1,t*q.2)

private theorem vertexMean_smooth {U I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ 2 f (U ×ˢ I)) :
    ContDiffOn ℝ 2 (vertexMean f) (U ×ˢ I) := by
  let P : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.1,q.2*q.1.2)
  have hP : ContDiff ℝ 2 P := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (hU.prod hI)
    ((hU.prod hI).preimage hP.continuous) (f := f ∘ P) ?_
    (hf.comp hP.contDiffOn (fun _ hp => hp))
  rintro ⟨⟨u,r⟩,t⟩ ⟨⟨hu,hr⟩,ht⟩
  change (u,t*r) ∈ U ×ˢ I
  exact ⟨hu, by
    simpa [smul_eq_mul] using (hconv h0 hr (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))⟩

private theorem vertexMean_mul_eq_integral (f : ℝ × ℝ → ℝ) (u r : ℝ) :
    r * vertexMean f (u,r) = ∫ t in (0 : ℝ)..r, f (u,t) := by
  simpa [vertexMean, smul_eq_mul, mul_comm] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (fun t => f (u,t)) r 0)

private def vertexAlphaCore (k H : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * (H (q.1,t*q.2) / (2 * k (q.1,t*q.2)))

private def vertexAngularForcing (k H M : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  k q * vertexAlphaCore k H q - M q

private def vertexAngularCore (k H M : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  vertexMean (vertexAngularForcing k H M)

private theorem vertexAlphaCore_smooth {U I : Set ℝ} {k H : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hk : ContDiffOn ℝ 2 k (U ×ˢ I)) (hH : ContDiffOn ℝ 2 H (U ×ˢ I))
    (hKn : ∀ q ∈ U ×ˢ I, k q ≠ 0) :
    ContDiffOn ℝ 2 (vertexAlphaCore k H) (U ×ˢ I) := by
  let P : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.1,q.2*q.1.2)
  have hP : ContDiff ℝ 2 P := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  have hQ := hH.div ((contDiffOn_const (c := (2 : ℝ))).mul hk)
    (fun q hq => mul_ne_zero two_ne_zero (hKn q hq))
  refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral (hU.prod hI)
    ((hU.prod hI).preimage hP.continuous)
    (f := fun q => q.2 * (H (P q) / (2 * k (P q)))) ?_
    (contDiffOn_snd.mul (hQ.comp hP.contDiffOn (fun _ hp => hp)))
  rintro ⟨⟨u,r⟩,t⟩ ⟨⟨hu,hr⟩,ht⟩
  change (u,t*r) ∈ U ×ˢ I
  exact ⟨hu, by
    simpa [smul_eq_mul] using (hconv h0 hr (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))⟩

private theorem vertexAlpha_eq_integral (k H : ℝ × ℝ → ℝ) (u r : ℝ) :
    r^2 * vertexAlphaCore k H (u,r) = ∫ t in (0 : ℝ)..r, t * (H (u,t)/(2*k (u,t))) := by
  rw [← vertexMean_mul_eq_integral (fun q => q.2 * (H q/(2*k q))) u r]
  unfold vertexMean vertexAlphaCore
  simp_rw [show ∀ t : ℝ, t*r*(H (u,t*r)/(2*k (u,t*r))) =
      r*(t*(H (u,t*r)/(2*k (u,t*r)))) from fun t => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The transverse shift, radial reset and weighted angular shift after
fixing the vertex. The supplied normalized data represent
`h_rr = r H`, `h_rA = r² M` and `τ = r T`. -/
def faceVertexGaugeAmplitudes (a : ℝ) (k H M T : ℝ × ℝ → ℝ) :
    Fin 3 → ℝ × ℝ → ℝ :=
  Fin.cases (fun q => q.2^2 * vertexAlphaCore k H q) (Fin.cases
    (fun q => q.2^2 * (a/2 * vertexAngularCore k H M q - T q/4))
    (fun _ q => q.2^2 * vertexAngularCore k H M q))

private def vertexAmplitudeCore (a : ℝ) (k H M T : ℝ × ℝ → ℝ) :
    Fin 3 → ℝ × ℝ → ℝ :=
  Fin.cases (vertexAlphaCore k H) (Fin.cases
    (fun q => a/2 * vertexAngularCore k H M q - T q/4)
    (fun _ => vertexAngularCore k H M))

private theorem vertexAmplitude_factor (a : ℝ) (k H M T : ℝ × ℝ → ℝ)
    (i : Fin 3) (q : ℝ × ℝ) :
    faceVertexGaugeAmplitudes a k H M T i q = q.2^2 * vertexAmplitudeCore a k H M T i q := by
  fin_cases i <;> rfl

private theorem vertexAmplitudeCore_smooth {U I : Set ℝ} {a : ℝ}
    {k H M T : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hk : ContDiffOn ℝ 2 k (U ×ˢ I)) (hH : ContDiffOn ℝ 2 H (U ×ˢ I))
    (hM : ContDiffOn ℝ 2 M (U ×ˢ I)) (hT : ContDiffOn ℝ 2 T (U ×ˢ I))
    (hKn : ∀ q ∈ U ×ˢ I, k q ≠ 0) (i : Fin 3) :
    ContDiffOn ℝ 2 (vertexAmplitudeCore a k H M T i) (U ×ˢ I) := by
  have hA := vertexAlphaCore_smooth hU hI hconv h0 hk hH hKn
  have hY : ContDiffOn ℝ 2 (vertexAngularCore k H M) (U ×ˢ I) :=
    vertexMean_smooth hU hI hconv h0 ((hk.mul hA).sub hM)
  fin_cases i
  · exact hA
  · exact (contDiffOn_const.mul hY).sub (hT.div_const 4)
  · exact hY

/-- The vertex anchoring gives the original inhomogeneous radial equations
and the algebraic area reset at each positive cut. -/
theorem faceVertexGauge_satisfies {U I : Set ℝ} {a u r : ℝ}
    {k H M T : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hk : ContDiffOn ℝ 2 k (U ×ˢ I)) (hH : ContDiffOn ℝ 2 H (U ×ˢ I))
    (hM : ContDiffOn ℝ 2 M (U ×ˢ I)) (hKn : ∀ q ∈ U ×ˢ I, k q ≠ 0)
    (hu : u ∈ U) (hr : r ∈ I) (hpos : 0 < r) :
    let A := faceVertexGaugeAmplitudes a k H M T
    let y := fun s => s * vertexAngularCore k H M (u,s)
    HasDerivAt (fun s => A 0 (u,s)) (r * (H (u,r)/(2*k (u,r)))) r ∧
      HasDerivAt y ((k (u,r)*A 0 (u,r) - r^2*M (u,r))/r^2) r ∧
      4 * A 1 (u,r) + r * (r*T (u,r)) - 2*a*(r*y r) = 0 := by
  intro A y
  have hA := vertexAlphaCore_smooth hU hI hconv h0 hk hH hKn
  have hF : ContDiffOn ℝ 2 (vertexAngularForcing k H M) (U ×ˢ I) := (hk.mul hA).sub hM
  have hcont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (U ×ˢ I)) :
      ContinuousOn (fun s => f (u,s)) I :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hu,hs⟩)
  have hsub : Icc 0 r ⊆ I := hconv.ordConnected.out h0 hr
  have hDeriv {f : ℝ → ℝ} (hf : ContinuousOn f I) :
      HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, f t) (f r) r :=
    intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable_of_Icc hpos.le)
      (hf.stronglyMeasurableAtFilter hI r hr) (hf.continuousAt (hI.mem_nhds hr))
  have hP := hcont ((contDiffOn_snd.mul (hH.div ((contDiffOn_const (c := (2 : ℝ))).mul hk)
    (fun q hq => mul_ne_zero two_ne_zero (hKn q hq)))).continuousOn)
  refine ⟨(hDeriv hP).congr_of_eventuallyEq (.of_forall (fun s => ?_)), ?_, ?_⟩
  · exact vertexAlpha_eq_integral k H u s
  · have hy := (hDeriv (hcont hF.continuousOn)).congr_of_eventuallyEq
      (.of_forall (fun s => vertexMean_mul_eq_integral (vertexAngularForcing k H M) u s))
    have hEq : (k (u,r)*A 0 (u,r) - r^2*M (u,r))/r^2 =
        vertexAngularForcing k H M (u,r) := by
      change (k (u,r)*(r^2*vertexAlphaCore k H (u,r)) - r^2*M (u,r))/r^2 =
        k (u,r)*vertexAlphaCore k H (u,r) - M (u,r)
      field_simp [hpos.ne']
    rw [hEq]
    exact hy
  · change 4*(r^2*(a/2*vertexAngularCore k H M (u,r) - T (u,r)/4)) +
      r*(r*T (u,r)) - 2*a*(r*(r*vertexAngularCore k H M (u,r))) = 0
    ring

/-- The fixed-harmonic Cartesian field of the vertex-anchored gauge. -/
def faceVertexFixedHarmonicCartesian (l : ℕ) (j : Fin (2*l+1))
    (k H M T : ℝ × ℝ → ℝ) : Four → Four :=
  let F := faceVertexGaugeAmplitudes ((l : ℝ)*(l+1)) k H M T
  faceFixedHarmonicCartesian QG.Scalar.Barriers.modes l j (F 0) (F 1) (F 2)

private def vertexComponents (l : ℕ) (j : Fin (2*l+1))
    (F : Fin 3 → ℝ × ℝ → ℝ) (s : ℝ × ℝ) (x : Space3) (i : Index) : ℝ :=
  let H := QG.Scalar.Barriers.modes
  Fin.cases (F 0 s * faceAngularY H l j x)
    (fun a => F 1 s * faceAngularRadialY H l j a x + F 2 s * faceAngularDY H l j a x) i

private theorem vertexComponents_factor (l : ℕ) (j : Fin (2*l+1))
    (F : Fin 3 → ℝ × ℝ → ℝ) (s : ℝ × ℝ) (x : Space3) (i : Index) :
    vertexComponents l j (fun b q => q.2^2 * F b q) s x i =
      s.2^2 * vertexComponents l j F s x i := by
  cases i using Fin.cases <;> simp only [vertexComponents, Fin.cases_zero, Fin.cases_succ] <;> ring

private theorem vertexComponents_angle_scale (l : ℕ) (j : Fin (2*l+1))
    (F : Fin 3 → ℝ × ℝ → ℝ) (s : ℝ × ℝ) (x : Space3) (i : Index) {r : ℝ} (hr : 0 < r) :
    vertexComponents l j F s (r • x) i = vertexComponents l j F s x i := by
  cases i using Fin.cases <;> simp [vertexComponents, faceAngularY, faceAngularRadialY,
    faceAngularDY, faceCartesianDirection_scale hr]

/-- The normalized regular vertex move has value, first and second
coordinate bounds `C r², C r, C` on the entire positive radial interval,
uniformly in angle. No template for its displacement jets is required. -/
theorem faceVertexFixedHarmonicCartesian_jet (l : ℕ) (j : Fin (2*l+1))
    {U I : Set ℝ} {R : ℝ} (hR : 0 ≤ R)
    {k H M T : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hU0 : (0 : ℝ) ∈ U) (hI : IsOpen I) (hconv : Convex ℝ I)
    (hIR : Icc 0 R ⊆ I)
    (hk : ContDiffOn ℝ 2 k (U ×ˢ I)) (hH : ContDiffOn ℝ 2 H (U ×ˢ I))
    (hM : ContDiffOn ℝ 2 M (U ×ˢ I)) (hT : ContDiffOn ℝ 2 T (U ×ˢ I))
    (hKn : ∀ q ∈ U ×ˢ I, k q ≠ 0) :
    ∃ C ≥ 0, ∀ r ∈ Ioc 0 R, ∀ n : Angle,
      FaceMoveDisplacementCoordinateBound (faceVertexFixedHarmonicCartesian l j k H M T)
        (0,r • n.val) (C*r^2) (C*r) C := by
  let a : ℝ := (l : ℝ)*(l+1)
  let F := vertexAmplitudeCore a k H M T
  let N : ℝ × Four → ℝ := fun q => ‖q.2.2‖
  let P : ℝ × Four → ℝ × ℝ := fun q => (q.1*q.2.1,q.1*N q)
  let K : Set (ℝ × Four) := Icc 0 R ×ˢ ({0} ×ˢ Metric.sphere (0 : Space3) 1)
  let S : Set (ℝ × Four) := {q | q.2.2 ≠ 0} ∩ P ⁻¹' (U ×ˢ I)
  let f (i : Index) (q : ℝ × Four) :=
    (N q)^2 * vertexComponents l j F (P q) q.2.2 i
  have hNs : ∀ q : ℝ × Four, q.2.2 ≠ 0 → ContDiffAt ℝ 2 N q := by
    intro q hq
    exact (contDiffAt_norm ℝ hq).comp q contDiff_snd.snd.contDiffAt
  have hPcont : Continuous P :=
    (continuous_fst.mul continuous_snd.fst).prodMk (continuous_fst.mul continuous_snd.snd.norm)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_singleton.prod (isCompact_sphere _ _))
  have hS : IsOpen S := (isOpen_ne.preimage continuous_snd.snd).inter
    ((hU.prod hI).preimage hPcont)
  have hKS : K ⊆ S := by
    rintro ⟨r,⟨u,x⟩⟩ ⟨hr,hu,hx⟩
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hzero : u = 0 := hu
    refine ⟨norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero), ?_⟩
    change (r*u,r*‖x‖) ∈ U ×ˢ I
    rw [hzero, hn, mul_zero, mul_one]
    exact ⟨hU0,hIR hr⟩
  have hPs : ContDiffOn ℝ 2 P S := by
    intro q hq
    exact (((contDiff_fst.mul contDiff_snd.fst).contDiffAt).prodMk
      (contDiff_fst.contDiffAt.mul (hNs q hq.1))).contDiffWithinAt
  have hF (i : Fin 3) : ContDiffOn ℝ 2 (fun q => F i (P q)) S :=
    (vertexAmplitudeCore_smooth hU hI hconv (hIR ⟨le_rfl,hR⟩) hk hH hM hT hKn i).comp
      hPs (fun _ hq => hq.2)
  have hfs (i : Index) : ContDiffOn ℝ 2 (f i) S := by
    have hY : ContDiffOn ℝ 2 (fun q : ℝ × Four =>
        faceAngularY QG.Scalar.Barriers.modes l j q.2.2) S := fun q hq =>
      ((faceAngularY_smooth _ _ _ hq.1).comp q contDiff_snd.snd.contDiffAt).contDiffWithinAt
    have hR (b : Axis) : ContDiffOn ℝ 2 (fun q : ℝ × Four =>
        faceAngularRadialY QG.Scalar.Barriers.modes l j b q.2.2) S := fun q hq =>
      ((faceAngularRadialY_smooth _ _ _ b hq.1).comp q contDiff_snd.snd.contDiffAt).contDiffWithinAt
    have hD (b : Axis) : ContDiffOn ℝ 2 (fun q : ℝ × Four =>
        faceAngularDY QG.Scalar.Barriers.modes l j b q.2.2) S := fun q hq =>
      ((faceAngularDY_smooth _ _ _ b hq.1).comp q contDiff_snd.snd.contDiffAt).contDiffWithinAt
    have hN : ContDiffOn ℝ 2 N S := fun q hq => (hNs q hq.1).contDiffWithinAt
    cases i using Fin.cases with
    | zero => exact (hN.pow 2).mul ((hF 0).mul hY)
    | succ b => exact (hN.pow 2).mul (((hF 1).mul (hR b)).add ((hF 2).mul (hD b)))
  obtain ⟨C,hC,hJets⟩ := compact_slice_coordinate_jets hK hS hKS hfs
  refine ⟨C,hC,fun r hr n => ?_⟩
  let q : Four := (0,n.val)
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hq : (r,q) ∈ K := ⟨⟨hr.1.le,hr.2⟩,rfl,n.property⟩
  have hbase : r • q = (0,r • n.val) := by change (r*0,_) = _; rw [mul_zero]
  let X (i : Index) (v : Four) :=
    vertexComponents l j (faceVertexGaugeAmplitudes a k H M T) (faceCartesianUR v) v.2 i
  have hScale (i : Index) : (fun v => f i (r,v)) =ᶠ[𝓝 q] fun v => (r^2)⁻¹ * X i (r • v) :=
    .of_forall fun v => by
      have hP : faceCartesianUR (r • v) = P (r,v) :=
        Prod.ext rfl (norm_smul_pos_space hr.1 v.2)
      change N (r,v)^2 * vertexComponents l j F (P (r,v)) v.2 i =
        (r^2)⁻¹ * vertexComponents l j (faceVertexGaugeAmplitudes a k H M T)
          (faceCartesianUR (r • v)) (r • v.2) i
      have hFactor : faceVertexGaugeAmplitudes a k H M T =
          fun b s => s.2^2 * F b s := by
        funext b s
        exact vertexAmplitude_factor a k H M T b s
      rw [hP, hFactor, vertexComponents_factor, vertexComponents_angle_scale _ _ _ _ _ _ hr.1]
      change ‖v.2‖^2 * _ = (r^2)⁻¹ * ((r * ‖v.2‖)^2 * _)
      field_simp [hr.1.ne']
  have hX (i : Index) :
      FaceCartesianScalarJet (X i) (0,r • n.val) (C*r^2) (C*r) C := by
    have h := scalarJet_of_rescaled hr.1 (inv_pos.mpr (sq_pos_of_pos hr.1))
      (hJets r q hq i) (hScale i)
    rw [hbase] at h
    have hV : C/(r^2)⁻¹ = C*r^2 := by rw [div_inv_eq_mul]
    have hD : C/((r^2)⁻¹*r) = C*r := by field_simp [hr.1.ne']
    have hW : C/((r^2)⁻¹*r^2) = C := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hr.1.ne'),div_one]
    rwa [hV,hD,hW] at h
  apply faceCartesianAssemble_jet
  intro i
  cases i using Fin.cases with
  | zero => exact hX 0
  | succ i => exact hX i.succ

/-- A smooth unweighted coefficient that vanishes on the normalized
vertex line admits one signed radial factor with two remaining jets. -/
theorem faceVertex_factor_of_zero {U I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ 3 f (U ×ˢ I)) (hzero : ∀ u ∈ U, f (u,0) = 0) :
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 g (U ×ˢ I) ∧
      ∀ q ∈ U ×ˢ I, f q = q.2 * g q := by
  let d := faceURPartial 1 f
  have hd : ContDiffOn ℝ 2 d (U ×ˢ I) :=
    (hf.fderiv_of_isOpen (hU.prod hI) (by norm_num)).clm_apply contDiffOn_const
  refine ⟨vertexMean d, vertexMean_smooth hU hI hconv h0 hd, ?_⟩
  rintro ⟨u,r⟩ ⟨hu,hr⟩
  have hD : ContinuousOn (fun s => d (u,s)) I :=
    hd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨hu,hs⟩)
  have hDeriv (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun t => f (u,t)) (d (u,s)) s := by
    have hmem : (u,s) ∈ U ×ˢ I := ⟨hu,hs⟩
    have hf' := ((hf.contDiffAt ((hU.prod hI).mem_nhds hmem)).differentiableAt
      (by decide)).hasFDerivAt
    exact hf'.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
  have hsub := hconv.ordConnected.uIcc_subset h0 hr
  have hInt : IntervalIntegrable (fun s => d (u,s)) volume 0 r :=
    (hD.mono hsub).intervalIntegrable
  rw [vertexMean_mul_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hDeriv s (hsub hs)) hInt,
    hzero u hu, sub_zero]

/-- The three normalized polar coefficients determine the literal regular
displacement when their unweighted readings are smooth and vanish
on the vertex line. The mixed angular coefficient carries the single
extra power of radius from the original angular coordinate vector. -/
theorem faceVertexFixedHarmonicCartesian_of_zero_reads
    (l : ℕ) (j : Fin (2*l+1)) {U I : Set ℝ} {R : ℝ} (hR : 0 ≤ R)
    {k h m τ : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hU0 : (0 : ℝ) ∈ U) (hI : IsOpen I) (hconv : Convex ℝ I)
    (hIR : Icc 0 R ⊆ I)
    (hk : ContDiffOn ℝ 2 k (U ×ˢ I)) (hh : ContDiffOn ℝ 3 h (U ×ˢ I))
    (hm : ContDiffOn ℝ 3 m (U ×ˢ I)) (hτ : ContDiffOn ℝ 3 τ (U ×ˢ I))
    (hKn : ∀ q ∈ U ×ˢ I, k q ≠ 0)
    (hzero : ∀ u ∈ U, h (u,0) = 0 ∧ m (u,0) = 0 ∧ τ (u,0) = 0) :
    ∃ H M T : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 H (U ×ˢ I) ∧ ContDiffOn ℝ 2 M (U ×ˢ I) ∧ ContDiffOn ℝ 2 T (U ×ˢ I) ∧
      (∀ q ∈ U ×ˢ I, h q = q.2 * H q ∧ q.2 * m q = q.2^2 * M q ∧ τ q = q.2 * T q) ∧
      ∃ C ≥ 0, ∀ r ∈ Ioc 0 R, ∀ n : Angle,
        FaceMoveDisplacementCoordinateBound (faceVertexFixedHarmonicCartesian l j k H M T)
          (0,r • n.val) (C*r^2) (C*r) C := by
  have h0 := hIR ⟨le_rfl,hR⟩
  obtain ⟨H,hH,hHf⟩ := faceVertex_factor_of_zero hU hI hconv h0 hh (fun u hu => (hzero u hu).1)
  obtain ⟨M,hM,hMf⟩ := faceVertex_factor_of_zero hU hI hconv h0 hm (fun u hu => (hzero u hu).2.1)
  obtain ⟨T,hT,hTf⟩ := faceVertex_factor_of_zero hU hI hconv h0 hτ (fun u hu => (hzero u hu).2.2)
  refine ⟨H,M,T,hH,hM,hT,fun q hq => ⟨hHf q hq,?_,hTf q hq⟩,
    faceVertexFixedHarmonicCartesian_jet l j hR hU hU0 hI hconv hIR hk hH hM hT hKn⟩
  rw [hMf q hq, pow_two, mul_assoc]

/-- The actual rim-anchored displacement has a spacetime zero germ
when the three compact polar coefficient germs vanish at that rim.
The radius in the conclusion is the original areal radius. -/
theorem faceRimFixedHarmonicCartesian_zero_germ (l : ℕ) (j : Fin (2*l+1))
    {R : ℝ} (hR : 0 < R) {k h m τ : ℝ → ℝ → ℝ}
    (hZero : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,R), h q.1 q.2 = 0 ∧ m q.1 q.2 = 0 ∧ τ q.1 q.2 = 0)
    (n : Angle) :
    faceRimFixedHarmonicCartesian l j R k h m τ =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0 := by
  obtain ⟨S,hSSub,hS,hS0⟩ := mem_nhds_iff.mp hZero
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hS0)
  have hCont : Continuous faceCartesianUR := continuous_fst.prodMk continuous_snd.norm
  have hAt : faceCartesianUR (0,R • n.val) = (0,R) := by
    change (0,‖R • n.val‖) = (0,R)
    rw [norm_smul_pos_space hR,mem_sphere_zero_iff_norm.mp n.property,mul_one]
  have hNear : ∀ᶠ q : Four in 𝓝 (0,R • n.val), faceCartesianUR q ∈ Metric.ball (0,R) δ := by
    apply hCont.continuousAt.preimage_mem_nhds
    rw [hAt]
    exact Metric.ball_mem_nhds _ hδ
  filter_upwards [hNear] with q hq
  let r := ‖q.2‖
  let u := q.1
  have hp : max (dist u 0) (dist r R) < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,faceCartesianUR,u,r] using hq
  have hu : dist u 0 < δ := (max_lt_iff.mp hp).1
  have hr : r ∈ Metric.ball R δ := (max_lt_iff.mp hp).2
  have hBand (s : ℝ) (hs : s ∈ uIcc R r) : h u s = 0 ∧ m u s = 0 ∧ τ u s = 0 := by
    have hs' := (convex_ball R δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hr hs
    have hmem : (u,s) ∈ Metric.ball (0,R) δ := by
      simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using
        (show dist u 0 < δ ∧ dist s R < δ from ⟨hu, hs'⟩)
    exact hSSub (hBall hmem)
  have hτ := (hBand r right_mem_uIcc).2.2
  obtain ⟨hA,hY,hB⟩ := faceRimRadialGauge_zero_of_zero_interval
    (k := k u) (a := (l : ℝ)*(l+1))
    (fun s hs => (hBand s hs).1) (fun s hs => (hBand s hs).2.1) hτ
  unfold faceRimFixedHarmonicCartesian faceFixedHarmonicCartesian faceCartesianAssemble
  apply Finset.sum_eq_zero
  intro i _
  cases i using Fin.cases
  · change (faceRimAlpha R (k u) (h u) r * _ ) • _ = _
    rw [hA,zero_mul,zero_smul]
  · change (faceRimRadial _ R (k u) (h u) (m u) (τ u) r * _ +
        (r * faceRimAngular R (k u) (h u) (m u) r) * _) • _ = _
    rw [hB,hY,mul_zero,zero_mul,zero_mul,zero_add,zero_smul]

end QG.Scalar.Laboratory
