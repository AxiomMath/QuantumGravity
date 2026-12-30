import QG.Scalar.Fields.Peierls.WaitBoundaryParameter
import QG.Scalar.Fields.Peierls.WaitCanonicalPotential

/-! The canonical expression for an affine variation of the metric. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry (MatVariation)
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative

private theorem parameterRate_contDiffAt {F : ℝ × Four → ℝ} {s : ℝ} {p : Four}
    (hF : ContDiffAt ℝ ∞ F (s,p)) :
    ContDiffAt ℝ ∞ (fun q => deriv (fun t => F (t,q)) s) p := by
  have hs : ContDiffAt ℝ 1 F (s,p) := hF.of_le (by simp)
  have hN : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 F (s,q) :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      Tendsto (fun q : Four => (s,q)) (𝓝 p) (𝓝 (s,p))).eventually (hs.eventually (by simp))
  have he : (fun q => deriv (fun t => F (t,q)) s) =ᶠ[𝓝 p]
      fun q => fderiv ℝ F (s,q) (1,0) :=
    hN.mono fun _ hq => (parameter_slice_derivative (hq.differentiableAt (by simp))).deriv
  have hD := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × Four))))
  have h := hD.comp p ((contDiff_const.prodMk contDiff_id).contDiffAt :
    ContDiffAt ℝ ∞ (fun q : Four => (s,q)) p)
  exact h.congr_of_eventuallyEq he

/-- At a point in an open positive ADM parameter patch, the derivatives of
the lapse and shift are the ones used by the canonical time potential.
All spatial derivatives are taken before restricting to the slice. -/
theorem einsteinScalarBoundaryFlux_affineTime_canonical {c : Constants}
    {g : Metric4} {φ : Function4} {u : Source} {p : Four}
    {O : Set (ℝ × Four)} (hO : IsOpen O) (hp : (0,p) ∈ O)
    (hu : ContDiffAt ℝ 1 u.1 p) (hus : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm)
    (hReg : ∀ z ∈ O, let G := affineMetric g u.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Four => spatialBlock (affineMetric g u.1 z.1 z.2) i j) O)
    (hN : ContDiffOn ℝ ∞ (fun z : ℝ × Four => blockLapse (affineMetric g u.1 z.1 z.2)) O)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × Four => shiftOf (affineMetric g u.1 z.1 z.2) i) O) :
    let G := affineMetric g u.1
    let h (s : ℝ) (q : Four) := spatialBlock (G s q)
    let N (s : ℝ) (q : Four) := blockLapse (G s q)
    let V (s : ℝ) (i : Axis) (q : Four) := shiftOf (G s q) i
    let K := Matrix.of (secondForm (h 0) (N 0) (V 0) p)
    let P := legendreMomentum c.gamma (h 0 p) K
    let δV (i : Axis) (q : Four) := deriv (fun s => V s i q) 0
    einsteinScalarBoundaryFlux c g φ u 0 p =
      canonicalTimeBoundaryDensity c.gamma P (boundarySpatialVariation u.1 p) (scalarPi (g,φ) p)
        (u.2 p) (deriv (fun s => boundarySpatialVolume (h s) p *
          boundaryMeanCurvature (h s) (N s) (V s) p) 0)
        (timeBoundaryShiftDensity (h 0) (N 0) δV) p := by
  dsimp only
  let G := affineMetric g u.1
  let h (s : ℝ) (q : Four) := spatialBlock (G s q)
  let N (s : ℝ) (q : Four) := blockLapse (G s q)
  let V (s : ℝ) (i : Axis) (q : Four) := shiftOf (G s q) i
  let δh := boundarySpatialVariation u.1
  let δN (q : Four) := deriv (fun s => N s q) 0
  let δV (i : Axis) (q : Four) := deriv (fun s => V s i q) 0
  have hneighborhood (s : ℝ) (q : Four) (hsq : (s,q) ∈ O) :
      ∀ᶠ r in 𝓝 q, (s,r) ∈ O :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      Tendsto (fun r : Four => (s,r)) (𝓝 q) (𝓝 (s,q))).eventually (hO.mem_nhds hsq)
  have hparam (s : ℝ) (q : Four) (hsq : (s,q) ∈ O) :
      ∀ᶠ t in 𝓝 s, (t,q) ∈ O :=
    ((continuous_id.prodMk continuous_const).continuousAt :
      Tendsto (fun t : ℝ => (t,q)) (𝓝 s) (𝓝 (s,q))).eventually (hO.mem_nhds hsq)
  have hlocal (s : ℝ) (q : Four) (hsq : (s,q) ∈ O) : RegularADM (h s) (N s) (V s) q := by
    have hC : ContDiffAt ℝ ∞ (fun r : Four => (s,r)) q :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hE (F : ℝ × Four → ℝ) (hF : ContDiffOn ℝ ∞ F O) :
        ContDiffAt ℝ 2 (fun r => F (s,r)) q :=
      ((hF.contDiffAt (hO.mem_nhds hsq)).comp q hC).of_le (by simp)
    exact ⟨fun i j => hE _ (hH i j), hE _ hN, fun i => hE _ (hV i),
      (hneighborhood s q hsq).mono fun r hr => ⟨(hReg _ hr).2.1, Real.sqrt_pos.2 (hReg _ hr).2.2⟩⟩
  have hRegular : ∀ᶠ s in 𝓝 (0 : ℝ), RegularADM (h s) (N s) (V s) p :=
    (hparam 0 p hp).mono fun s hs => hlocal s p hs
  have hDerivG (q : Four) (i j : Index) : HasDerivAt (fun s => G s q i j) (u.1 q i j) 0 := by
    exact hasDerivAt_affine_value ..
  have hT (F : ℝ × Four → ℝ) (hF : ContDiffOn ℝ ∞ F O) {q : Four} (hq : (0,q) ∈ O) :
      DifferentiableAt ℝ (fun t => F (t,q)) 0 :=
    (parameter_slice_derivative ((hF.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))).differentiableAt
  have hFrame := frameMetric_eq_admFrameVariation_of_parameter (G := G) (m := u.1) (s := 0) (p := p)
    (.of_forall hDerivG)
    ((hneighborhood 0 p hp).mono fun q hq => (hparam 0 q hq).mono fun s hs => hReg _ hs)
    ((hneighborhood 0 p hp).mono fun q hq => hT _ hN hq)
    ((hneighborhood 0 p hp).mono fun q hq i => hT _ (hV i) hq)
  apply einsteinScalarBoundaryFlux_eq_canonicalTimeBoundaryDensity (h := h) (N := N) (V := V)
    (δh := δh) (δN := δN) (δV := δV) hRegular _ hu hus
    (fun i j => ((hH i j).contDiffAt (hO.mem_nhds hp)).of_le (by simp))
    (fun i => ((hV i).contDiffAt (hO.mem_nhds hp)).of_le (by simp))
    (.of_forall fun q i j => hDerivG q i.succ j.succ)
    (fun i => (hneighborhood 0 p hp).mono fun q hq => (hT _ (hV i) hq).hasDerivAt)
    ((hT _ hN hp).hasDerivAt)
    (fun i j => (contDiffAt_metric_iff.mp hu i.succ j.succ).differentiableAt one_ne_zero)
    ((parameterRate_contDiffAt (hN.contDiffAt (hO.mem_nhds hp))).differentiableAt (by simp))
    (fun i => (parameterRate_contDiffAt ((hV i).contDiffAt (hO.mem_nhds hp))).differentiableAt (by simp))
    hFrame
  filter_upwards [hneighborhood 0 p hp] with q hq
  rw [← affineMetric_zero g u.1]
  exact (reconstruct_of_blocks (hReg _ hq).1
    (isUnit_iff_ne_zero.mpr (hReg _ hq).2.1.det_pos.ne') (hReg _ hq).2.2.le).symm

end QG.Scalar.Fields
