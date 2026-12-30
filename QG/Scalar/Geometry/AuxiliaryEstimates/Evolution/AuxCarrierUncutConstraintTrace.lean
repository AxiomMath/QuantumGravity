import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutADM
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutInitialGauge
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicADMInitial

/-! Compact critical entrance constraints give the second gauge trace. -/

noncomputable section
open Filter MeasureTheory Set Metric Matrix QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Canonical.Energy QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge
private theorem d4_eventuallyEq_of_germ {f g : Function4} {p : Four}
    (h : f =ᶠ[𝓝 p] g) (k : Index) : d4 f k =ᶠ[𝓝 p] d4 g k :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 k)) he

private theorem harmonicSource_eventuallyEq_of_metric {g G : Metric4} {p : Four}
    (h : g =ᶠ[𝓝 p] G) (i : Index) :
    harmonicSource g i =ᶠ[𝓝 p] harmonicSource G i := by
  have hD (k a b : Index) :
      d4 (fun q => g q a b) k =ᶠ[𝓝 p] d4 (fun q => G q a b) k :=
    d4_eventuallyEq_of_germ (h.fun_comp fun M => M a b) k
  filter_upwards [h, eventually_all.mpr fun k => eventually_all.mpr fun a =>
    eventually_all.mpr fun b => hD k a b] with q hq hDQ
  simp only [harmonicSource, hq, hDQ]

private theorem reduced_of_metric_germ {c : Constants} {g G : Metric4} {φ : Function4} {p : Four}
    (h : g =ᶠ[𝓝 p] G) (hRed : ReducedEinsteinScalar c g φ p) :
    ReducedEinsteinScalar c G φ p := by
  have hD (k a b : Index) :
      d4 (fun q => g q a b) k =ᶠ[𝓝 p] d4 (fun q => G q a b) k :=
    d4_eventuallyEq_of_germ (h.fun_comp fun M => M a b) k
  have h₁ (k a b : Index) := (hD k a b).eq_of_nhds
  have h₂ (l k a b : Index) := (d4_eventuallyEq_of_germ (hD k a b) l).eq_of_nhds
  have hM (k : Index) : matrixD g k p = matrixD G k p := Matrix.ext fun a b => h₁ k a b
  simpa only [ReducedEinsteinScalar, metricWaveTerm, h.eq_of_nhds, h₂, hM] using hRed

private theorem shiftOf_differentiableAt {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun q => g q i j) p)
    (hh : (spatialBlock (g p)).PosDef) (i : Axis) :
    DifferentiableAt ℝ (fun q => shiftOf (g q) i) p := by
  let h (q : Four) := spatialBlock (g q)
  have hi : ContDiffAt ℝ 1 (fun q => (h q)⁻¹) p :=
    mat3_inv_smooth_at (contDiffAt_mat3_iff.mpr fun i j => hg i.succ j.succ)
      (isUnit_iff_ne_zero.mpr hh.det_pos.ne')
  have hc : ContDiffAt ℝ 1 (fun q => shiftOf (g q) i) p := by
    change ContDiffAt ℝ 1 (fun q => ∑ j : Axis, (h q)⁻¹ i j * g q 0 j.succ) p
    exact ContDiffAt.sum fun j _ => ((contDiffAt_mat3_iff.mp hi) i j).mul (hg 0 j.succ)
  exact hc.differentiableAt one_ne_zero

set_option maxHeartbeats 5000000 in
/-- The ADM projections at each point of the inner bump impose the missing
time derivative of the harmonic gauge source on the original uncut orbit. -/
theorem CarrierUncutComparison.development_entrance_harmonic_time
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u) (hρ : 0 < ρ)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {V₀ : ReducedComponent → ModeDensity} {G₀ : ReducedRate → ModeDensity}
    (hV₀ : ∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V₀ j l)
    (hG₀ : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G₀ k q.1 q.2)
    {a₀ : Aux} {y : Amp} {Z : Development} (hZ : CylinderInitialSlice c a₀ y Z)
    {D : Set Space3} (hD : IsOpen D) (θ : ℝ)
    (hConfig : ∀ j x, x ∈ D → evalMode Q (V₀ j) θ x = (carrierField Z j (-1,x) : ℂ))
    (hRate : ∀ (k : ReducedRate) x, x ∈ D → evalMode Q (G₀ k) θ x =
      (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))
    (hADM : ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
      let g := (U.development θ).1 p
      let h := spatialBlock g
      let N := ADM.blockLapse g
      let V := shiftOf g
      h.PosDef ∧ 0 < N ∧ g = assemble h N V)
    {x : Space3} (hx : x ∈ D) (i : Index) :
    d4 (harmonicSource (U.development θ).1 i) 0 (0,x) = 0 := by
  let g := (U.development θ).1
  let φ := (U.development θ).2
  let J := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
  let h (q : Four) := spatialBlock (g q)
  let N (q : Four) := blockLapse (g q)
  let V (j : Axis) (q : Four) := shiftOf (g q) j
  let G := admMetric h N V
  let z := Energy.data y
  let aP := Energy.potentials a₀
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  have h0 : ∀ r : Space3, (0,r) ∈ J := fun _ => ⟨⟨neg_lt_zero.mpr hρ,hρ⟩,mem_univ _⟩
  have hh (p : Four) (hp : p ∈ J) : (h p).PosDef := (hADM p hp.1).1
  have hN (p : Four) (hp : p ∈ J) : 0 < N p := (hADM p hp.1).2.1
  have hG (p : Four) (hp : p ∈ J) : g p = G p := (hADM p hp.1).2.2
  have hGerm (p : Four) (hp : p ∈ J) : g =ᶠ[𝓝 p] G :=
    Filter.mem_of_superset (hJ.mem_nhds hp) fun q hq => hG q hq
  obtain ⟨hMetric,hScalar,hReduced⟩ := CarrierUncutComparison.development_reduced U hU ha hEntrance θ
  have hEntries (a b : Index) : ContDiffOn ℝ 2 (fun q => g q a b) J :=
    fun q hq => ((contDiffAt_metric_iff.mp (hMetric.contDiffAt (hJ.mem_nhds hq))) a b).contDiffWithinAt
  obtain ⟨_,hNC,hVC⟩ := contDiffOn_admBlocks hEntries hh hN
  have H (r : Space3) : RegularADM h N V (0,r) :=
    ⟨fun a b => (hEntries a.succ b.succ).contDiffAt (hJ.mem_nhds (h0 r)),
      hNC.contDiffAt (hJ.mem_nhds (h0 r)), fun a => (hVC a).contDiffAt (hJ.mem_nhds (h0 r)),
      Filter.mem_of_superset (hJ.mem_nhds (h0 r)) fun q hq => ⟨hh q hq,hN q hq⟩⟩
  have hJet (r : Space3) (hr : r ∈ D) :
      g (0,r) = Z.1 (-1,r) ∧ φ (0,r) = Z.2 (-1,r) ∧
      (∀ k i j : Index, d4 (fun p => g p i j) k (0,r) =
        d4 (fun p => Z.1 p i j) k (-1,r)) ∧
      (∀ k : Index, d4 φ k (0,r) = d4 Z.2 k (-1,r)) ∧ waveGauge g (0,r) :=
    hU.development_entrance_firstJet hρ hEntrance hV₀ hG₀ hZ θ r
      (fun j => hConfig j r hr) (fun k => hRate k r hr)
  have hH : (fun r => h (0,r)) =ᶠ[𝓝 x] z.metric c aP := by
    filter_upwards [hD.mem_nhds hx] with r hr
    change spatialBlock (g (0,r)) = z.metric c aP r
    rw [(hJet r hr).1,(hZ.develops r).1]
    exact spatialBlock_assemble ..
  have hShift (r : Space3) (hr : r ∈ D) (a : Axis) : V a (0,r) = shiftOf (Z.1 (-1,r)) a :=
    congrArg (fun M : Tensor => shiftOf M a) (hJet r hr).1
  have hShiftD (r : Space3) (hr : r ∈ D) (a b : Axis) :
      d4 (V a) b.succ (0,r) = d4 (fun q => shiftOf (Z.1 q) a) b.succ (-1,r) := by
    have hb : (spatialBlock (Z.1 (-1,r))).PosDef := (hJet r hr).1 ▸ hh _ (h0 r)
    have hDiff := shiftOf_differentiableAt (fun a b => (hZ.metricSmooth a b).contDiffAt.of_le (by decide)) hb a
    rw [d4_space ((H r).shift a |>.differentiableAt two_ne_zero), d4_space hDiff]
    have hNear : (fun s => V a (0,s)) =ᶠ[𝓝 r] fun s => shiftOf (Z.1 (-1,s)) a :=
      Filter.mem_of_superset (hD.mem_nhds hr) fun s hs => hShift s hs a
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis b)) hNear.fderiv_eq
  have hLapse (r : Space3) : lapseOf (g (0,r)) = N (0,r) := by
    rw [hG _ (h0 r)]
    exact lapseOf_assemble _ _ _ (hh _ (h0 r)) (hN _ (h0 r))
  have hK : ∀ᶠ r in 𝓝 x, ∀ a b : Axis, secondForm h N V (0,r) a b =
      canonicalSecondForm c.gamma (h (0,r)) (z.momentum c aP r) a b := by
    filter_upwards [hD.mem_nhds hx] with r hr
    intro a b
    have ht := (hZ.develops r).2.2.2 a b
    simp only [← (hJet r hr).1, hLapse r, ← (hJet r hr).2.2.1, ← hShiftD r hr] at ht
    change d4 (fun q => h q a b) 0 (0,r) =
      2 * N (0,r) * canonicalSecondForm c.gamma (h (0,r)) (spatialMomentum c y a₀ r) a b +
        ∑ j, (V j (0,r) * d4 (fun q => h q a b) j.succ (0,r) +
          h (0,r) j b * d4 (V j) a.succ (0,r) + h (0,r) a j * d4 (V j) b.succ (0,r)) at ht
    unfold secondForm lapseCurvature normalD shiftLower
    rw [ht, congrFun (Energy.momentum_data c y a₀) r]
    change (_ - _ - _) / 2 / N (0,r) = _
    have hs := isHermitian_iff_isSymm.mp (hh _ (h0 r)).1
    simp only [Finset.sum_add_distrib, hs.apply _ b, canonicalSecondForm]
    field_simp [(hN _ (h0 r)).ne']
    ring
  have hφ (j : Axis) : d4 φ j.succ (0,x) = partialD z.phi j x := by
    rw [(hJet x hx).2.2.2.1, d4_space (hZ.scalarSmooth.differentiable (by decide) (-1,x))]
    exact congrArg (fun f => partialD f j x) (funext fun r => (hZ.develops r).2.1)
  have hφn : normalD V φ (0,x) = N (0,x) * (z.pi x / Real.sqrt (h (0,x)).det) := by
    have ht := (hZ.develops x).2.2.1
    simp only [← (hJet x hx).1, hLapse x, ← (hJet x hx).2.2.2.1] at ht
    change d4 φ 0 (0,x) = N (0,x) * z.pi x / Real.sqrt (h (0,x)).det +
      ∑ j, V j (0,x) * d4 φ j.succ (0,x) at ht
    unfold normalD
    rw [ht, add_sub_cancel_right]
    exact mul_div_assoc ..
  have hA (p : Four) (hp : p ∈ J) : (G p).IsSymm :=
    ADM.assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hh p hp).1)
  have hUdet (p : Four) (hp : p ∈ J) : IsUnit (G p).det := by
    change IsUnit (assemble (h p) (N p) (fun j => V j p)).det
    rw [ADM.det_assemble _ _ _ (isHermitian_iff_isSymm.mp (hh p hp).1)]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (hN p hp).ne'))
      (hh p hp).det_pos.ne')
  have hSmooth (a b : Index) : ContDiffOn ℝ 2 (fun q => G q a b) J :=
    (hEntries a b).congr (fun q hq => congrArg (fun M : Tensor => M a b) (hG q hq).symm)
  have hGauge : ∀ᶠ r in 𝓝 x, waveGauge G (0,r) := by
    filter_upwards [hD.mem_nhds hx] with r hr
    have hE := hGerm _ (h0 r)
    have hD (a b k : Index) :
        d4 (fun q => g q a b) k (0,r) = d4 (fun q => G q a b) k (0,r) :=
      (d4_eventuallyEq_of_germ (hE.fun_comp fun M => M a b) k).eq_of_nhds
    simpa only [waveGauge,connection,hD,hE.eq_of_nhds] using (hJet r hr).2.2.2.2
  have hMargin (r : Space3) : (spatialMetric c y a₀ r).PosDef ∧ 0 < 1 + a₀.2.1 r :=
    ⟨(hZ.margin r).2.1,(hZ.margin r).2.2.1⟩
  have hAux : ∀ f ∈ auxFields a₀, ContDiff ℝ 2 f :=
    fun f hf => ((hZ.regular f hf).1).of_le (by decide)
  have hConstraints := adm_equations_of_contDiff_two_critical hZ.smooth hAux hMargin hZ.finite hZ.critical
  have hReg := regularPoint_of_contDiff_two_fields hZ.smooth hAux hMargin
  have ht := (H x).harmonicSource_time_zero_of_admEquations_near z aP hConstraints hH
    (hReg.metric.of_le (by decide)) hReg.momentum hReg.symmetric hReg.positive hK hφ hφn
    hJ hSmooth hA hUdet (Filter.Eventually.of_forall h0) hGauge
    (reduced_of_metric_germ (hGerm _ (h0 x)) (hReduced _ (h0 x))) i
  exact (d4_eventuallyEq_of_germ (harmonicSource_eventuallyEq_of_metric (hGerm _ (h0 x)) i) 0).eq_of_nhds.trans ht

end QG.Scalar.Geometry.AuxiliaryPrice
