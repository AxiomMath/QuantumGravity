import QG.Scalar.Geometry.Flow.ScaleOrbit
import QG.Scalar.Geometry.Flow.SpatialChain

/-! The physical analytic gradient preserves smooth parameter families
in every weighted Fourier coordinate. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {l : ℕ∞ω}

private theorem contDiffOn_multilinear_apply {n : ℕ} {F : E → Phase [×n]→L[ℝ] Phase}
    {v : E → Fin n → Phase} (hF : ContDiffOn ℝ l F U)
    (hv : ∀ i, ContDiffOn ℝ l (fun x => v x i) U) :
    ContDiffOn ℝ l (fun x => F x (v x)) U := by
  induction n with
  | zero =>
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Phase) Phase Fin.elim0
    apply (ev.contDiff.comp_contDiffOn hF).congr
    intro x _
    exact congrArg (F x) (Subsingleton.elim (v x) Fin.elim0)
  | succ n ih =>
    let cur := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Phase)
      Phase).toContinuousLinearEquiv.toContinuousLinearMap
    have hcur := (cur.contDiff.comp_contDiffOn hF).clm_apply (hv 0)
    have htail := ih hcur (fun i => hv i.succ)
    apply htail.congr
    intro x _
    change F x (v x) = cur (F x) (v x 0) (Fin.tail (v x))
    exact (congrArg (F x) (Fin.cons_self_tail (v x))).symm

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The analytic physical gradient maps smooth families of small smooth
energy data to smooth families in every weighted Fourier coordinate. -/
theorem contDiffOn_grad {y : E → Amp}
    (hy : ∀ x ∈ U, inBall G.radius (y x) ∧ SmoothEnergy (y x))
    (hd : ∀ m : ℕ, ContDiffOn ℝ l (coordinates m ∘ y) U)
    (m : ℕ) : ContDiffOn ℝ l (fun x => coordinates m (G.grad (y x))) U := by
  classical
  have hS (x : E) (hx : x ∈ U) := G.grad_smoothEnergy (hy x hx).1 (hy x hx).2
  apply contDiffOn_coordinates_of_spatialWord hS _ m
  intro n a
  let P := physicalRiesz ∘ G.load
  have hP : AnalyticOnNhd ℝ P (Metric.ball 0 G.radius) :=
    fun x hx => (physicalRiesz.analyticAt _).comp (G.analytic x hx)
  have hmap : Set.MapsTo (coordinates 2 ∘ y) U (Metric.ball 0 G.radius) :=
    fun x hx => G.coordinates_mem (hy x hx).1
  have hterm (p : OrderedFinpartition n) :
      ContDiffOn ℝ l (fun x => coordinates 2 (G.jet (y x) (blockWords a (y x) p))) U := by
    have hJ : ContDiffOn ℝ l
        (fun x => iteratedFDeriv ℝ p.length P (coordinates 2 (y x))) U :=
      ((hP.iteratedFDeriv p.length).contDiffOn_of_completeSpace).comp (hd 2) hmap
    have hword (i : Fin p.length) :
        ContDiffOn ℝ l (fun x => coordinates 2 (blockWords a (y x) p i)) U :=
      contDiffOn_spatialWord (fun x hx => (hy x hx).2) hd 2 (a ∘ p.emb i)
    have h := contDiffOn_multilinear_apply hJ hword
    exact h.congr fun x hx => G.coordinates_jet (hy x hx).1 _
  exact (ContDiffOn.sum (s := Finset.univ) (fun p _ => hterm p)).congr
    (fun x hx => G.spatial_chain (hy x hx).1 (hy x hx).2 a)

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
