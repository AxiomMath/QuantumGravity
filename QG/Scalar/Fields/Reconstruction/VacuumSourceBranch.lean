import QG.Scalar.Geometry.Dirichlet.PerturbNearby
import QG.Canonical.Evolution
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! The actual compact metric-source branch on the canonical vacuum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields.VacuumSourceBranch
open ScalarModel QG.Geometry Canonical QG.Scalar.Geometry

set_option maxHeartbeats 800000

theorem vacuum_source_zero (c : Constants) (m : Space3 → Tensor) (a : Aux) :
    Energy.source c 0 m a = 0 := by
  have hq : position (0 : Amp) sc = 0 := by
    funext r
    simp [position, inverseReal, realMate]
  have hp : velocity (0 : Amp) sc = 0 := by
    funext r
    simp [velocity, inverseReal, realMate]
  have hz (g : Tensor) (r : Space3) : scalarHamiltonian (0 : Amp) g r = 0 := by
    simp [scalarHamiltonian, hq, hp, partialD]
  funext r
  simp [Energy.source, hz]

theorem vacuum_action_source (c : Constants) (m : Space3 → Tensor) (a : Aux) :
    Energy.action c 0 m a = Energy.action c 0 0 a := by
  simp [Energy.action, vacuum_source_zero]

private theorem vacuum_spatial (c : Constants) (r : Space3) :
    spatialMetric c 0 0 r = (1 : Mat3) := by
  have hq (i j : Axis) : position (0 : Amp) (tt i j) r = 0 := by
    simp [position, inverseReal, realMate]
  ext i j
  simp [spatialMetric, hq, kr, Matrix.one_apply]

private theorem vacuum_metric_constant (c : Constants) (r : Space3) :
    liftMetric c 0 0 r = liftMetric c 0 0 0 := by
  simp only [liftMetric, vacuum_spatial, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]

/-- A single positive amplitude radius preserves both metric margins at
all times and spatial points of the actual vacuum. -/
theorem vacuum_source_margins (c : Constants) {m : Metric4} (hm : MetricSource m) :
    ∃ η > 0, ∀ (t a : ℝ), |a| < η → ∀ r,
      (spatialBlock (liftMetric c 0 0 r + a • m (t, r))).PosDef ∧
      (liftMetric c 0 0 r + a • m (t, r)).det < 0 := by
  obtain ⟨δ, hδ, hsmall⟩ := small_metric_bounds
  let g := liftMetric c 0 0 (0 : Space3)
  have hg : spatialBlock g = (1 : Mat3) := by
    simp only [g, liftMetric, Energy.spatialBlock_assemble, vacuum_spatial]
  have hd : g.det < 0 := by
    simpa only [g, Pi.zero_apply, add_zero] using
      (zeroSource_margins (c := c) (y := (0 : Amp)) (a := (0 : Aux)) (x := (0 : Space3))
        (by rw [vacuum_spatial]; exact Matrix.PosDef.one) (by norm_num)).2
  let G (q : ℝ × ScalarModel.Four) := g + q.1 • m q.2
  have hmc : Continuous m := (hm.2.1 0).continuous
  have hG : Continuous G := continuous_const.add (continuous_fst.smul (hmc.comp continuous_snd))
  let U := {q : ℝ × ScalarModel.Four | (G q).det < 0 ∧
    ∀ i j, ‖spatialBlock (G q) i j - kr i j‖ < δ}
  have hU : IsOpen U := by
    change IsOpen ({q | (G q).det < 0} ∩ {q | ∀ i j, ‖spatialBlock (G q) i j - kr i j‖ < δ})
    apply (isOpen_lt hG.matrix_det continuous_const).inter
    rw [show {q | ∀ i j, ‖spatialBlock (G q) i j - kr i j‖ < δ} =
        ⋂ i : Axis, ⋂ j : Axis, {q : ℝ × ScalarModel.Four | ‖spatialBlock (G q) i j - kr i j‖ < δ} by
      ext q
      simp]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hG.matrix_elem i.succ j.succ).sub continuous_const).norm continuous_const
  have hbase : ({0} : Set ℝ) ×ˢ tsupport m ⊆ U := by
    rintro ⟨a, p⟩ ⟨ha, _⟩
    have ha₀ : a = 0 := ha
    subst a
    change (g + (0 : ℝ) • m p).det < 0 ∧
      ∀ i j, ‖spatialBlock (g + (0 : ℝ) • m p) i j - kr i j‖ < δ
    simp [zero_smul, hd, hg, Matrix.one_apply, kr, hδ]
  obtain ⟨V, W, hV, _, h0V, hW, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hm.1 hU hbase
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton _)))
  refine ⟨η, hη, fun t a ha r => ?_⟩
  rw [vacuum_metric_constant]
  by_cases h : (t, r) ∈ tsupport m
  · have hav : a ∈ V := hball (by simpa [Metric.mem_ball, Real.dist_eq] using ha)
    have hq := huv (show (a, (t, r)) ∈ V ×ˢ W from ⟨hav, hW h⟩)
    have hs : (spatialBlock (g + a • m (t, r))).IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      have hmij := (hm.2.2 (t, r)).apply i.succ j.succ
      have he : spatialBlock (g + a • m (t, r)) =
          spatialBlock g + a • spatialBlock (m (t, r)) := rfl
      rw [he, hg]
      simp only [Matrix.add_apply, Matrix.smul_apply, spatialBlock, Matrix.submatrix_apply, hmij,
        (Matrix.isSymm_one : (1 : Mat3).IsSymm).apply i j]
    have hlo := (hsmall _ hs hq.2).1
    have hhalf : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    exact ⟨by simpa only [sub_add_cancel] using hlo.add hhalf, hq.1⟩
  · have hz : m (t, r) = 0 := Function.notMem_support.mp fun h' => h (subset_closure h')
    simp only [hz, smul_zero, add_zero]
    change (spatialBlock g).PosDef ∧ g.det < 0
    rw [hg]
    exact ⟨Matrix.PosDef.one, hd⟩

/-- The canonical auxiliary branch at vacuum persists with the actual
constant auxiliary path. The unsourced inverse bound and action are unchanged. -/
theorem vacuum_sourced_branch {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {m : Metric4} (hm : MetricSource m) :
    ∃ η > 0, e.lift 0 = 0 ∧ ∀ (t a : ℝ), |a| < η →
      let ma := fun r : Space3 => a • m (t, r)
      Energy.Stationary c 0 ma (0 : Aux) ∧
      SmallBranch.smallAux e.stationaryBranch.auxRadius (0 : Aux) ∧
      InverseBound (Energy.action c 0 ma) (0 : Aux) e.bound ∧
      Energy.action c 0 ma (0 : Aux) = e.E 0 := by
  have hs : SmoothEnergy (0 : Amp) := x_zero
  have hb : inBall e.radius 0 := ⟨hs 2, by simpa only [xNorm_zero] using e.positive.1⟩
  obtain ⟨hstat, hInv, hact, hlift⟩ := e.constrained 0 hb hs
  have he : e.lift 0 = 0 := hlift EventuallyEq.rfl
  have hsmall := e.stationaryBranch.chosen 0 hb hs
  rw [he] at hstat hInv hact hsmall
  obtain ⟨η, hη, hmargins⟩ := vacuum_source_margins c hm
  refine ⟨η, hη, he, fun t a ha => ?_⟩
  let ma (r : Space3) : Tensor := a • m (t, r)
  have heq : Energy.action c 0 ma = Energy.action c 0 0 := funext (vacuum_action_source c ma)
  have hfin (v : Aux) : Energy.finite c 0 ma v ↔ Energy.finite c 0 0 v := by
    simp [Energy.finite, vacuum_source_zero]
  refine ⟨⟨hstat.regular, hstat.dirichlet, fun r => ⟨(hstat.margins r).1,
      (hstat.margins r).2.1, hmargins t a ha r⟩, (hfin 0).mpr hstat.defined, ?_, ?_⟩,
    hsmall, heq.symm ▸ hInv, (congrFun heq 0).trans hact.symm⟩
  · intro v hv
    exact heq.symm ▸ hstat.critical v hv
  · intro v w hv hw
    obtain ⟨hf, hd⟩ := hstat.planes v w hv hw
    exact ⟨hf.mono fun _ ht => (hfin _).mpr ht, heq.symm ▸ hd⟩

end QG.Scalar.Fields.VacuumSourceBranch
