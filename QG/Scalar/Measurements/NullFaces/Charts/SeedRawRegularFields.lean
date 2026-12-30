import QG.Scalar.Measurements.NullFaces.Charts.FacePastRawSpherical
import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import QG.Scalar.Geometry.Spacetime.MetricDifferential

/-! The raw spherical Einstein–scalar fields on the original solved time slab. -/

noncomputable section
open Set MeasureTheory Matrix
open scoped Matrix ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry QG.Scalar.Geometry.ADM NativePilotAdmission PilotGrazingNewtonMargin
open private singletonPsi singletonConformal singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private norm_radial unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label}

private theorem seedRaw_regularDate {t : ℝ} (ht : Regular e [(z,t)]) :
    ∃ d ∈ Ioc (0 : ℝ) e.small,
      SmoothEnergy (Canonical.restart e [(z,0)] 0) ∧
      xNorm 6 (Canonical.restart e [(z,0)] 0) ≤ d ∧ |t| ≤ e.time/d := by
  obtain ⟨hy,d,hd,hsize,hsmall,hwin⟩ := ht ⟨0,by simp⟩
  have hStart : Canonical.restart e [(z,t)] 0 = Canonical.restart e [(z,0)] 0 := by
    simp [Canonical.restart,Canonical.follow]
  rw [hStart] at hy hsize
  exact ⟨d,⟨hd,by simpa using hsmall⟩,hy,hsize,(le_div_iff₀ hd).mpr (by simpa using hwin)⟩

/-- The actual signed axis, spacetime fields and the exact Einstein equation
on an open slab of regular seed histories, before choosing the cone chart. -/
theorem seedRaw_regularFields {χ : Test} {p : Param} (hχ : Completion χ) (hz : Seed c χ p z)
    {J : Set ℝ} (hReg : ∀ t ∈ J, Regular e [(z,t)]) :
    let A := J ×ˢ (univ : Set Space3)
    let U := J ×ˢ (univ : Set ℝ)
    let g := Canonical.waitMetric e [(z,0)] 0
    let f := Canonical.waitScalar e [(z,0)] 0
    let ψ := singletonPsi e z
    let α := singletonLapse e z
    let β := singletonShift e z
    let fAxis (a : ℝ × ℝ) := f (a.1,radialPoint a.2)
    ContDiffOn ℝ ∞ ψ U ∧ ContDiffOn ℝ ∞ α U ∧ ContDiffOn ℝ ∞ β U ∧
      ContDiffOn ℝ ∞ fAxis U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) A) ∧ ContDiffOn ℝ ∞ f A ∧
      (∀ a ∈ U, 0 < ψ a ∧ 0 < α a) ∧
      (∀ a ∈ U, 0 < a.2 → ∀ n : Space3, ‖n‖ = 1 →
        g (a.1,a.2 • n) = pilotRadialADM (ψ a) (α a) (β a) n ∧ f (a.1,a.2 • n) = fAxis a) ∧
      (∀ t ∈ J, β (t,0) = 0 ∧ metricPair (g (t,0)) (1,0) (1,0) = -(α (t,0))^2) ∧
      ∀ q ∈ A, (g q).IsSymm ∧ fieldEq c g f q = 0 := by
  intro A U g f ψ α β fAxis
  let w (t : ℝ) := Canonical.segment e [(z,0)] 0 t
  let line (a : ℝ × ℝ) : Four := (a.1,radialPoint a.2)
  have hLine : ContDiff ℝ ∞ line :=
    contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have hFields (t : ℝ) (ht : t ∈ J) :
      ∃ T : Set ℝ, IsOpen T ∧ t ∈ T ∧ RegularSlices.SmoothFields e.lift w T := by
    obtain ⟨d,hd,hy,hsize,hEnd⟩ := seedRaw_regularDate (hReg t ht)
    obtain ⟨T,hT,hCover,hS⟩ := (e.regularSlices _ d hy hsize hd).smooth
    exact ⟨T,hT,hCover (abs_le.mp hEnd),hS⟩
  have hData (t : ℝ) (ht : t ∈ J) : inBall e.radius (w t) ∧ SmoothEnergy (w t) := by
    obtain ⟨d,hd,hy,hsize,hEnd⟩ := seedRaw_regularDate (hReg t ht)
    exact ⟨((e.evolution _ d hy hsize hd).1.2 t (abs_le.mp hEnd)).1,
      ((e.evolution _ d hy hsize hd).1.2 t (abs_le.mp hEnd)).2.1⟩
  have hSpatial (t : ℝ) (ht : t ∈ J) (u : Space3) :
      spatialMetric c (w t) (e.lift (w t)) u = (1 + (e.lift (w t)).1.1 u) • (1 : Mat3) := by
    have hTT := (facePast_sphericalSlice_of_regular hχ hz (hReg t ht)).1.1
    ext i j
    have h : position (w t) (tt i j) u = 0 := hTT i j u
    simp [spatialMetric,h,kr,Matrix.one_apply]
  have hMargins (a : ℝ × ℝ) (ha : a ∈ U) :
      0 < singletonConformal e z a ∧ 0 < α a := by
    obtain ⟨hb,hs⟩ := hData a.1 ha.1
    have hM := ((e.constrained (w a.1) hb hs).1.margins (radialPoint a.2))
    refine ⟨?_,hM.2.1⟩
    have hP := hM.1
    rw [hSpatial _ ha.1] at hP
    simpa [singletonConformal,w] using hP.diag_pos (i := (0 : Axis))
  have hRaw (a : ℝ × ℝ) (ha : a ∈ U) :
      ContDiffAt ℝ ∞ (singletonConformal e z) a ∧
        ContDiffAt ℝ ∞ α a ∧ ContDiffAt ℝ ∞ β a ∧ ContDiffAt ℝ ∞ fAxis a := by
    obtain ⟨T,hT,ht,hS⟩ := hFields a.1 ha.1
    have hp := (hT.prod isOpen_univ).mem_nhds
      (show line a ∈ T ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
    exact ⟨contDiffAt_const.add ((hS.conformal.contDiffAt hp).comp a hLine.contDiffAt),
      contDiffAt_const.add ((hS.lapse.contDiffAt hp).comp a hLine.contDiffAt),
      ((hS.shift 0).contDiffAt hp).comp a hLine.contDiffAt,
      (hS.scalar.contDiffAt hp).comp a hLine.contDiffAt⟩
  have hConf : ContDiffOn ℝ ∞ (singletonConformal e z) U := fun a ha =>
    (hRaw a ha).1.contDiffWithinAt
  refine ⟨hConf.rpow_const_of_ne (fun a ha => (hMargins a ha).1.ne'),
    fun a ha => (hRaw a ha).2.1.contDiffWithinAt,
    fun a ha => (hRaw a ha).2.2.1.contDiffWithinAt,
    fun a ha => (hRaw a ha).2.2.2.contDiffWithinAt,?_,?_,
    fun a ha => ⟨Real.rpow_pos_of_pos (hMargins a ha).1 _,(hMargins a ha).2⟩,?_,?_,?_⟩
  · intro i j q hq
    obtain ⟨T,hT,ht,hS⟩ := hFields q.1 hq.1
    have hp := (hT.prod isOpen_univ).mem_nhds
      (show q ∈ T ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩)
    exact ((hS.metric c i j).contDiffAt hp).contDiffWithinAt
  · intro q hq
    obtain ⟨T,hT,ht,hS⟩ := hFields q.1 hq.1
    exact (hS.scalar.contDiffAt ((hT.prod isOpen_univ).mem_nhds
      (show q ∈ T ×ˢ (univ : Set Space3) from ⟨ht,mem_univ _⟩))).contDiffWithinAt
  · rintro ⟨t,r⟩ ht hr n hn
    have hR := norm_radial hn hr
    have hG : g (t,r • n) = pilotRadialADM (ψ (t,‖r • n‖))
        (α (t,‖r • n‖)) (β (t,‖r • n‖)) (grazingUnitRadius (r • n)) :=
      facePast_radialMetric_of_regular hχ hz (hReg t ht.1) (hR.symm ▸ hr)
    rw [hR,unit_radial hn hr] at hG
    refine ⟨hG,?_⟩
    let V := (ℝ ∙ (axis 0 - n))ᗮ.reflection
    have hV : V (axis 0) = n := Submodule.reflection_sub (by simp [axis,hn])
    have hU : V (radialPoint r) = r • n := by rw [radialPoint,map_smul,hV]
    simpa only [hU] using (facePast_sphericalSlice_of_regular hχ hz (hReg t ht.1)).2 V (radialPoint r)
  · intro t ht
    let a := e.lift (w t)
    let V : Space3 := WithLp.toLp 2 (fun i : Axis => a.2.2 i 0)
    have hV := (facePast_sphericalSlice_of_regular hχ hz (hReg t ht)).1.2.2.2
    have hNeg : V = -V := by
      simpa only [map_zero,LinearIsometryEquiv.coe_neg] using
        (hV (LinearIsometryEquiv.neg ℝ (E := Space3)) 0)
    have hZero : V = 0 := by
      ext i
      have h := congrArg (fun v : Space3 => v i) hNeg
      simp only [PiLp.neg_apply] at h
      change V i = 0
      linarith only [h]
    have hβ : β (t,0) = 0 := by
      simpa [β,singletonShift,radialPoint,V] using congrArg (fun v : Space3 => v 0) hZero
    refine ⟨hβ,?_⟩
    change metricPair (assemble (spatialMetric c (w t) a 0) (1 + a.2.1 0) (fun i => V i))
      (1,0) (1,0) = _
    have hα : α (t,0) = 1 + a.2.1 0 := by simp [α,singletonLapse,radialPoint,a,w]
    rw [hZero,hα]
    simp [metricPair,assemble,at4,Fin.sum_univ_succ]
  · intro q hq
    obtain ⟨d,hd,hy,hsize,hEnd⟩ := seedRaw_regularDate (hReg q.1 hq.1)
    refine ⟨?_,((e.evolution _ d hy hsize hd).2.2 q.1 hEnd).2.2.2 q.2⟩
    have hS := hSpatial q.1 hq.1 q.2
    change (assemble (spatialMetric c (w q.1) (e.lift (w q.1)) q.2)
      (1+(e.lift (w q.1)).2.1 q.2) (fun i => (e.lift (w q.1)).2.2 i q.2)).IsSymm
    rw [hS]
    apply assemble_symm
    ext i j
    simp [Matrix.one_apply,eq_comm]

end QG.Scalar.Laboratory
