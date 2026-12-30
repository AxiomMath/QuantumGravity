import QG.Scalar.Geometry.Spacetime.HarmonicLocalUniqueness
import QG.Scalar.Geometry.Spacetime.HarmonicRestartChart
import QG.Scalar.Geometry.Spacetime.HarmonicRestartJets
import QG.Scalar.Geometry.Spacetime.HarmonicCauchyJet

/-! Local uniqueness from the matched first jets on a flattened restart
section, including the case of different spacetime neighborhoods. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

/-- The smooth field equations on an open coordinate neighborhood. -/
structure EinsteinScalarOn (c : Constants) (g : Metric4) (φ : Function4) (S : Set Four) : Prop where
  metric_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S
  scalar_smooth : ContDiffOn ℝ ∞ φ S
  symmetric : ∀ q ∈ S, (g q).IsSymm
  invertible : ∀ q ∈ S, IsUnit (g q).det
  equation : ∀ q ∈ S, fieldEq c g φ q = 0

private theorem EinsteinScalarOn.harmonic_solution {c : Constants} {g : Metric4} {φ : Function4}
    {S : Set Four} (h : EinsteinScalarOn c g φ S) {r : Space3}
    {C : OpenPartialHomeomorph Four Four} (hC : RestartHarmonicChart g S r C)
    {U : Set Four} (hU : U ⊆ C.target) :
    HarmonicSolutionOn c (pullMetric C.symm g) (φ ∘ C.symm) U := by
  obtain ⟨hs,he⟩ := harmonicChart_equations_on C hC.smooth
    (fun i j => (h.metric_smooth i j).mono hC.source) (h.scalar_smooth.mono hC.source)
    (fun q hq => h.symmetric q (hC.source hq)) (fun q hq => h.invertible q (hC.source hq))
    (fun q hq => h.equation q (hC.source hq)) hC.wave
  exact ⟨contDiffOn_infty.mpr fun n => (hs n).1.mono hU,
    contDiffOn_infty.mpr fun n => (hs n).2.mono hU, fun q hq => (he q (hU hq)).1,
    fun q hq => (he q (hU hq)).2.1, fun q hq => (he q (hU hq)).2.2.1,
    fun q hq => (he q (hU hq)).2.2.2.1, fun q hq => (he q (hU hq)).2.2.2.2⟩

/-- Smooth Einstein–scalar fields sharing the complete first jets on a
spacelike restart section agree in their prescribed harmonic coordinates. -/
theorem exists_harmonic_restart_agreement {c : Constants} {g k : Metric4} {φ ψ : Function4}
    {S S' : Set Four} (hS : IsOpen S) (hS' : IsOpen S')
    (hg : EinsteinScalarOn c g φ S) (hk : EinsteinScalarOn c k ψ S')
    {T : Set Space3} (hT : IsOpen T) {r : Space3} (hr : r ∈ T)
    (hPos : (spatialBlock (g (0,r))).PosDef) (hLapse : 0 < ADM.blockLapseSq (g (0,r)))
    (hData : ∀ w ∈ T, (0,w) ∈ S ∩ S' ∧ g (0,w) = k (0,w) ∧
      (∀ i j, fderiv ℝ (fun q => g q i j) (0,w) = fderiv ℝ (fun q => k q i j) (0,w)) ∧
      φ (0,w) = ψ (0,w) ∧ fderiv ℝ φ (0,w) = fderiv ℝ ψ (0,w)) :
    ∃ C D : OpenPartialHomeomorph Four Four, ∃ U : Set Four,
      RestartHarmonicChart g S r C ∧ RestartHarmonicChart k S' r D ∧
      IsOpen U ∧ (0,r) ∈ U ∧ U ⊆ C.target ∩ D.target ∧
      EqOn (pullMetric C.symm g) (pullMetric D.symm k) U ∧ EqOn (φ ∘ C.symm) (ψ ∘ D.symm) U := by
  obtain ⟨⟨hrS,hrS'⟩,hrValue,_⟩ := hData r hr
  obtain ⟨C,hC⟩ := exists_restartHarmonicChart hS hrS hg.metric_smooth hg.symmetric hPos hLapse
  obtain ⟨D,hD⟩ := exists_restartHarmonicChart hS' hrS' hk.metric_smooth hk.symmetric
    (hrValue ▸ hPos) (hrValue ▸ hLapse)
  let W := C.target ∩ D.target
  let T₀ := T ∩ (fun w : Space3 => ((0,w) : Four)) ⁻¹' (C.source ∩ D.source)
  let G := pullMetric C.symm g
  let K := pullMetric D.symm k
  have hW : IsOpen W := C.open_target.inter D.open_target
  have hT₀ : IsOpen T₀ := hT.inter ((C.open_source.inter D.open_source).preimage
    (continuous_const.prodMk continuous_id))
  have hr₀ : r ∈ T₀ := ⟨hr,hC.center,hD.center⟩
  have hCharts (w : Space3) (hw : w ∈ T₀) :
      (0,w) ∈ W ∧ C.symm (0,w) = (0,w) ∧ D.symm (0,w) = (0,w) := by
    have hc := hC.forward w hw.2.1
    have hd := hD.forward w hw.2.2
    exact ⟨⟨hc ▸ C.map_source hw.2.1, hd ▸ D.map_source hw.2.2⟩,
      (congrArg (C.symm : Four → Four) hc.symm).trans (C.left_inv hw.2.1),
      (congrArg (D.symm : Four → Four) hd.symm).trans (D.left_inv hw.2.2)⟩
  have hG := hg.harmonic_solution hC (U := W) inter_subset_left
  have hK := hk.harmonic_solution hD (U := W) inter_subset_right
  have hPartial (w : Space3) (hw : w ∈ T₀) :
      G (0,w) = K (0,w) ∧ (φ ∘ C.symm) (0,w) = (ψ ∘ D.symm) (0,w) ∧
      fderiv ℝ (φ ∘ C.symm) (0,w) = fderiv ℝ (ψ ∘ D.symm) (0,w) ∧
      ∀ i j : Axis, matrixD G 0 (0,w) i.succ j.succ = matrixD K 0 (0,w) i.succ j.succ := by
    obtain ⟨⟨hwC,hwD⟩,hwY,hwZ⟩ := hCharts w hw
    obtain ⟨⟨hwS,hwS'⟩,hv,hder,hsv,hsd⟩ := hData w hw.1
    have hn : ∀ᶠ v in 𝓝 w, v ∈ T₀ := hT₀.mem_nhds hw
    have he := hn.mono fun v hv => (hCharts v hv).2.1.trans (hCharts v hv).2.2.symm
    have hNormals : (fun v : Space3 => fderiv ℝ C.symm (0,v) (1,0)) =ᶠ[𝓝 w]
        fun v => fderiv ℝ D.symm (0,v) (1,0) := hn.mono fun v hv => by
      change fderiv ℝ C.symm (0,v) (1,0) = fderiv ℝ D.symm (0,v) (1,0)
      rw [hC.inverse_normal v hv.2.1, hD.inverse_normal v hv.2.2, (hData v hv.1).2.1]
    exact harmonicRestart_partialJets
      ((hC.smooth 2).2.contDiffAt (C.open_target.mem_nhds hwC))
      ((hD.smooth 2).2.contDiffAt (D.open_target.mem_nhds hwD)) he hNormals
      (fun i j => hwY.symm ▸ ((hg.metric_smooth i j).contDiffAt (hS.mem_nhds hwS)).differentiableAt (by simp))
      (fun i j => hwZ.symm ▸ ((hk.metric_smooth i j).contDiffAt (hS'.mem_nhds hwS')).differentiableAt (by simp))
      (by rw [hwY, hwZ, hv]) (fun i j => by rw [hwY,hwZ,hder i j])
      (hwY.symm ▸ (hg.scalar_smooth.contDiffAt (hS.mem_nhds hwS)).differentiableAt (by simp))
      (hwZ.symm ▸ (hk.scalar_smooth.contDiffAt (hS'.mem_nhds hwS')).differentiableAt (by simp))
      (by rwa [hwY,hwZ]) (by rwa [hwY,hwZ])
  have hComplete (w : Space3) (hw : w ∈ T₀) :
      (0,w) ∈ W ∧ G (0,w) = K (0,w) ∧ (φ ∘ C.symm) (0,w) = (ψ ∘ D.symm) (0,w) ∧
      fderiv ℝ (φ ∘ C.symm) (0,w) = fderiv ℝ (ψ ∘ D.symm) (0,w) ∧
      ∀ i : Index, matrixD G i (0,w) = matrixD K i (0,w) := by
    have hwW := (hCharts w hw).1
    have hn : ∀ᶠ q in 𝓝 (0,w), q ∈ W := hW.mem_nhds hwW
    obtain ⟨hp,hN⟩ := hC.normalized w hw.2.1
    obtain ⟨hEq,hV,hDφ,hτ⟩ := hPartial w hw
    have hTan (i : Axis) : matrixD G i.succ (0,w) = matrixD K i.succ (0,w) := by
      ext a b
      exact tangential_metric_jet_eq_on_slice hT₀ (fun v hv => (hPartial v hv).1) hw
        (fun a b => ((ADM.contDiffAt_metric_iff.mp (hG.metric_smooth.contDiffAt hn)) a b).differentiableAt (by simp))
        (fun a b => ((ADM.contDiffAt_metric_iff.mp (hK.metric_smooth.contDiffAt hn)) a b).differentiableAt (by simp)) i a b
    exact ⟨hwW,hEq,hV,hDφ,matched_harmonic_first_jet hp hN hEq.symm
      (hn.mono fun q hq => hG.symmetric q hq) (hn.mono fun q hq => hK.symmetric q hq)
      (hG.harmonic _ hwW) (hK.harmonic _ hwW) hTan hτ⟩
  obtain ⟨U,hU,hrU,hUW,hMetric,hScalar⟩ := harmonic_local_unique hW hT₀ hr₀
    (hCharts r hr₀).1 hG hK hPos (hC.normalized r hC.center).2 hComplete
  exact ⟨C,D,U,hC,hD,hU,hrU,hUW,hMetric,hScalar⟩

end QG.Scalar.Geometry
