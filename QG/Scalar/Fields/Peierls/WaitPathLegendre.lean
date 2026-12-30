import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice
import QG.Scalar.Geometry.Spacetime.ADMPath

/-! Canonical momenta of every reconstructed stationary trajectory. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry.Hamiltonian QG.Scalar.Geometry.ADM
open QG.Geometry (dot3_trace)
open private admSecondForm_kslice from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum

/-- On a regular Hamiltonian trajectory, the spacetime Legendre map gives
back the very same spatial tensor and scalar momenta. -/
theorem metricPath_legendre_eq {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {I : Set ℝ} (hI : IsOpen I) (hSmooth : RegularSlices.SmoothFields lift f I)
    (hStationary : ∀ s ∈ I, SmoothEnergy (f s) ∧ Energy.Stationary c (f s) 0 (lift (f s)))
    (hVelocity : ∀ s ∈ I, ∀ r, RegularSlices.Velocities c lift f s r)
    {t : ℝ} (ht : t ∈ I) (r : Space3) :
    densitized c (metricPath c lift f) (t,r) = spatialMomentum c (f t) (lift (f t)) r ∧
    scalarPi (metricPath c lift f, scalarPath f) (t,r) = velocity (f t) sc r := by
  let h (p : Four) := spatialMetric c (f p.1) (lift (f p.1)) p.2
  let N (p : Four) := 1 + (lift (f p.1)).2.1 p.2
  let V (i : Axis) (p : Four) := (lift (f p.1)).2.2 i p.2
  let p : Four := (t,r)
  let g := metricPath c lift f
  let φ := scalarPath f
  let y := f t
  let a := lift y
  have hMargins (q : Four) (hq : q.1 ∈ I) :=
    (hStationary q.1 hq).2.margins q.2
  have hNear := (hI.prod isOpen_univ).mem_nhds (show p ∈ I ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
  have H : RegularADM h N V p :=
    ⟨fun i j => ((hSmooth.metric c i.succ j.succ).contDiffAt hNear).of_le (by simp),
      ((contDiffOn_const.add hSmooth.lapse).contDiffAt hNear).of_le (by simp),
      fun i => ((hSmooth.shift i).contDiffAt hNear).of_le (by simp),
      mem_of_superset hNear fun q hq => ⟨(hMargins q hq.1).1,(hMargins q hq.1).2.1⟩⟩
  have hPos : (h p).PosDef := H.positive.self_of_nhds.1
  have hN : 0 < N p := H.positive.self_of_nhds.2
  have hSym := Matrix.isHermitian_iff_isSymm.mp hPos.1
  have hAssemble (q : Four) : g q = assemble (h q) (N q) (fun i => V i q) := rfl
  have hBlock : (fun q => spatialBlock (g q)) = h := by
    funext q
    rw [hAssemble,Energy.spatialBlock_assemble]
  have hBlockAt (q : Four) : spatialBlock (g q) = h q := congrFun hBlock q
  have hShift : ∀ᶠ q in 𝓝 p, shiftOf (g q) = fun i => V i q := by
    filter_upwards [hNear] with q hq
    rw [hAssemble, Energy.shiftOf_assemble _ _ _ (hMargins q hq.1).1]
  have hSq : 0 < blockLapseSq (g p) := by
    rw [hAssemble,blockLapseSq_assemble _ _ _ hPos]
    exact sq_pos_of_pos hN
  have hGSym : (g p).IsSymm := by
    rw [hAssemble]
    exact assemble_symm _ _ _ hSym
  have hLapse : lapseOf (g p) = N p := by
    rw [lapseOf_eq_blockLapse hGSym (by rwa [congrFun hBlock p]) hSq,
      hAssemble,blockLapse,blockLapseSq_assemble _ _ _ hPos,Real.sqrt_sq hN.le]
  have hK : Kslice g p = Matrix.of (secondForm h N V p) := by
    apply Matrix.ext
    intro i j
    have he := admSecondForm_kslice g p (by rwa [congrFun hBlock p]) i j
    rw [secondForm] at he
    change _ = secondForm h N V p i j
    rw [← he,secondForm,hLapse]
    congr 1
    have hjet (i a : Axis) : d4 (fun q => shiftOf (g q) i) a.succ p = d4 (V i) a.succ p := by
      have heq : (fun q => shiftOf (g q) i) =ᶠ[𝓝 p] V i :=
        hShift.mono fun q hq => congrFun hq i
      exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a.succ)) heq.fderiv_eq
    simp only [lapseCurvature,normalD,shiftLower,hBlockAt,hShift.self_of_nhds,hjet]
  have hL : Matrix.of (secondForm h N V p) =
      canonicalSecondForm c.gamma (h p) (spatialMomentum c y a r) := by
    apply Matrix.ext
    intro i j
    apply H.secondForm_eq
    intro j k
    have d := (hVelocity t ht r).metric j k
    simp only [generator,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,metricLie,
      Matrix.of_apply, Energy.metric_data,Energy.momentum_data] at d
    exact d
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  constructor
  · change densitized c g p = spatialMomentum c y a r
    have hInv : Matrix.transpose (h p)⁻¹ = (h p)⁻¹ := hSym.inv.eq
    rw [show densitized c g p = legendreMomentum c.gamma (h p) (Kslice g p) by
      simp only [densitized,legendreMomentum,hBlockAt,dot3_trace,hInv], hK,hL]
    exact legendreMomentum_canonicalSecondForm c.gamma _ _ hγ hPos
  · have hDiff := (hSmooth.scalar.contDiffAt hNear).differentiableAt (by simp)
    have hD (i : Axis) : d4 φ i.succ p = partialD (position y sc) i r := d4_space hDiff i
    have hV := (hVelocity t ht r).scalar.deriv
    have hTime : d4 φ 0 p = N p * (velocity y sc r / Real.sqrt (h p).det) +
        ∑ i, V i p * partialD (position y sc) i r := by
      rw [d4_time hDiff]
      change deriv (fun s => position (f s) sc r) t = _
      rw [hV]
      rfl
    change scalarPi (g,φ) p = velocity y sc r
    have hVol : Real.sqrt (h p).det ≠ 0 := (Real.sqrt_pos.mpr hPos.det_pos).ne'
    simp only [scalarPi,hBlockAt,hLapse,hShift.self_of_nhds,hTime,hD,add_sub_cancel_right]
    field_simp

end QG.Scalar.Fields
