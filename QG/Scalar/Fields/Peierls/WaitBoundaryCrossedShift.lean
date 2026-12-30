import QG.Scalar.Fields.Peierls.WaitBoundaryJets

/-! Crossed derivatives of the shift part of the time boundary potential. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential

private abbrev Plane := ℝ × ℝ
private abbrev Parameter := Plane × Four

private theorem plane_rateX {F : Parameter → ℝ} {s t : ℝ} {p : Four}
    (hF : DifferentiableAt ℝ F ((s,t),p)) :
    HasDerivAt (fun a => F ((a,t),p)) (fderiv ℝ F ((s,t),p) ((1,0),0)) s :=
  hF.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)).prodMk (hasDerivAt_const s p))

private theorem plane_rateY {F : Parameter → ℝ} {s t : ℝ} {p : Four}
    (hF : DifferentiableAt ℝ F ((s,t),p)) :
    HasDerivAt (fun a => F ((s,a),p)) (fderiv ℝ F ((s,t),p) ((0,1),0)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)).prodMk (hasDerivAt_const t p))

private theorem planeRateX_contDiffAt {O : Set Parameter} (hO : IsOpen O) {F : Parameter → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) {p : Four} (hp : ((0,0),p) ∈ O) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Four => deriv (fun s => F ((s,z.1),z.2)) 0) (0,p) := by
  let put (z : ℝ × Four) : Parameter := ((0,z.1),z.2)
  have hP : ContDiff ℝ ∞ put := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have h := ((hF.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply
    (contDiffOn_const (c := (((1,0),0) : Parameter)))).contDiffAt (hO.mem_nhds hp)
  have hc := h.comp (0,p) hP.contDiffAt
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ z in 𝓝 ((0 : ℝ),p), put z ∈ O :=
    hP.continuous.continuousAt.tendsto.eventually (hO.mem_nhds hp)
  filter_upwards [hn] with z hz
  exact (plane_rateX ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))).deriv

private theorem planeRateY_contDiffAt {O : Set Parameter} (hO : IsOpen O) {F : Parameter → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) {p : Four} (hp : ((0,0),p) ∈ O) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Four => deriv (fun t => F ((z.1,t),z.2)) 0) (0,p) := by
  let put (z : ℝ × Four) : Parameter := ((z.1,0),z.2)
  have hP : ContDiff ℝ ∞ put := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have h := ((hF.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply
    (contDiffOn_const (c := (((0,1),0) : Parameter)))).contDiffAt (hO.mem_nhds hp)
  have hc := h.comp (0,p) hP.contDiffAt
  apply hc.congr_of_eventuallyEq
  have hn : ∀ᶠ z in 𝓝 ((0 : ℝ),p), put z ∈ O :=
    hP.continuous.continuousAt.tendsto.eventually (hO.mem_nhds hp)
  filter_upwards [hn] with z hz
  exact (plane_rateY ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))).deriv

/-- The two differentiated shift densities have the same mixed shift
variation. The difference of their divergences is the explicit crossed
derivative of the weight times the first shift variation. -/
theorem boundaryPlane_shift_crossed {O : Set Parameter} (hO : IsOpen O)
    {R : Parameter → ℝ} {V : Axis → Parameter → ℝ}
    (hR : ContDiffOn ℝ ∞ R O) (hV : ∀ i, ContDiffOn ℝ ∞ (V i) O)
    {p : Four} (hp : ((0,0),p) ∈ O) (γ : ℝ) :
    let RX (s : ℝ) (q : Four) := R ((s,0),q)
    let RY (t : ℝ) (q : Four) := R ((0,t),q)
    let VX (t : ℝ) (i : Axis) (q : Four) := deriv (fun s => V i ((s,t),q)) 0
    let VY (s : ℝ) (i : Axis) (q : Four) := deriv (fun t => V i ((s,t),q)) 0
    let δRX (q : Four) := deriv (fun s => RX s q) 0
    let δRY (q : Four) := deriv (fun t => RY t q) 0
    let JX (t : ℝ) (i : Axis) (q : Four) := RY t q * VX t i q
    let JY (s : ℝ) (i : Axis) (q : Four) := RX s q * VY s i q
    let J (i : Axis) (q : Four) := (δRY q * VX 0 i q - δRX q * VY 0 i q) / γ
    ∃ dJX dJY : Axis → Function4,
      (∀ i, HasDerivAt (fun t => d4 (JX t i) i.succ p) (d4 (dJX i) i.succ p) 0) ∧
      (∀ i, HasDerivAt (fun s => d4 (JY s i) i.succ p) (d4 (dJY i) i.succ p) 0) ∧
      (sliceDensityDivergence dJX p - sliceDensityDivergence dJY p) / γ = sliceDensityDivergence J p := by
  dsimp only
  let RX (s : ℝ) (q : Four) := R ((s,0),q)
  let RY (t : ℝ) (q : Four) := R ((0,t),q)
  let VX (t : ℝ) (i : Axis) (q : Four) := deriv (fun s => V i ((s,t),q)) 0
  let VY (s : ℝ) (i : Axis) (q : Four) := deriv (fun t => V i ((s,t),q)) 0
  let δRX (q : Four) := deriv (fun s => RX s q) 0
  let δRY (q : Four) := deriv (fun t => RY t q) 0
  let dV (i : Axis) (q : Four) := deriv (fun t => VX t i q) 0
  have hRX : ContDiffAt ℝ ∞ (fun z : ℝ × Four => RX z.1 z.2) (0,p) :=
    (hR.contDiffAt (hO.mem_nhds hp)).comp (0,p)
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffAt
  have hRY : ContDiffAt ℝ ∞ (fun z : ℝ × Four => RY z.1 z.2) (0,p) :=
    (hR.contDiffAt (hO.mem_nhds hp)).comp (0,p)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hVX (i : Axis) : ContDiffAt ℝ ∞ (fun z : ℝ × Four => VX z.1 i z.2) (0,p) :=
    planeRateX_contDiffAt hO (hV i) hp
  have hVY (i : Axis) : ContDiffAt ℝ ∞ (fun z : ℝ × Four => VY z.1 i z.2) (0,p) :=
    planeRateY_contDiffAt hO (hV i) hp
  have hnear : ∀ᶠ q in 𝓝 p, ((0,0),q) ∈ O :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      Tendsto (fun q : Four => (((0,0) : Plane),q)) (𝓝 p) (𝓝 ((0,0),p))).eventually (hO.mem_nhds hp)
  have hrX : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => RX s q) (δRX q) 0 := hnear.mono fun q hq =>
    (plane_rateX ((hR.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  have hrY : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => RY t q) (δRY q) 0 := hnear.mono fun q hq =>
    (plane_rateY ((hR.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  have hmix (i : Axis) : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun t => VX t i q) (dV i q) 0 ∧
      HasDerivAt (fun s => VY s i q) (dV i q) 0 := hnear.mono fun q hq => by
    have h := (hV i).contDiffAt (hO.mem_nhds hq)
    have hC : ContDiffAt ℝ 2 (fun a : Plane => V i (a,q)) (0,0) :=
      (h.comp (0,0) (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp)
    obtain ⟨h1,h2⟩ := hasDerivAt_boundaryMixedParameterRates hC
    have he : dV i q = _ := h1.deriv
    rw [he]
    exact ⟨h1, h2⟩
  let dJX (i : Axis) (q : Four) := δRY q * VX 0 i q + RX 0 q * dV i q
  let dJY (i : Axis) (q : Four) := δRX q * VY 0 i q + RX 0 q * dV i q
  refine ⟨dJX,dJY,?_,?_,?_⟩
  · exact fun i => hasDerivAt_weightedShift_d4 (hRY.of_le (by simp))
      (fun j => (hVX j).of_le (by simp)) hrY (fun j => (hmix j).mono fun _ h => h.1) i
  · exact fun i => hasDerivAt_weightedShift_d4 (hRX.of_le (by simp))
      (fun j => (hVY j).of_le (by simp)) hrX (fun j => (hmix j).mono fun _ h => h.2) i
  · have hLift : ContDiffAt ℝ ∞ (fun q : Four => ((0 : ℝ),q)) p :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have take (F : ℝ × Four → ℝ) (hF : ContDiffAt ℝ ∞ F (0,p)) :
        DifferentiableAt ℝ (fun q => F (0,q)) p :=
      (hF.comp p hLift).differentiableAt (by simp)
    exact weightedShift_crossedDivergence γ (take _ hRX)
      ((parameterRate_contDiffAt hRX).differentiableAt (by simp))
      ((parameterRate_contDiffAt hRY).differentiableAt (by simp))
      (fun i => take _ (hVX i)) (fun i => take _ (hVY i))
      (fun i => (parameterRate_contDiffAt (hVX i)).differentiableAt (by simp))

end QG.Scalar.Fields
