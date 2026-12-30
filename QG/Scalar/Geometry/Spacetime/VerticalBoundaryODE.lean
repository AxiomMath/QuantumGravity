import QG.Scalar.Geometry.Spacetime.VerticalTransport
import Mathlib.Analysis.ODE.ExistUnique

/-! The autonomous ODE for boundary states of an isometry. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- Source point, image point and Jacobian of vertical isometry transport. -/
abbrev VerticalState := Four × Four × Tensor

private def timeColumn : Tensor →L[ℝ] Four :=
  ({ toFun := fun M => ∑ i, M i 0 • unit4 i
     map_add' := fun M N => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
     map_smul' := fun a M => by simp only [Matrix.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply] } :
    Tensor →ₗ[ℝ] Four).toContinuousLinearMap

private theorem timeColumn_jacobian (f : Four → Four) (p : Four) :
    timeColumn (jacobian f p) = fderiv ℝ f p (unit4 0) := by
  change (∑ i, jacobian f p i 0 • unit4 i) = _
  simp only [jacobian, matrixOf_apply, unit_expansion]

/-- Vertical transport as a first-order autonomous ODE. -/
def verticalTransportField (A B : Wait) (z : VerticalState) : VerticalState :=
  (unit4 0, timeColumn z.2.2,
    z.2.2 * gamma A.metric 0 z.1 -
      gammaAlong B.metric z.2.1 (timeColumn z.2.2) * z.2.2)

/-- The state read from an open comparison at a source point. -/
def OpenComparison.verticalState {A B : Wait} (F : OpenComparison A B) (p : Four) : VerticalState :=
  (p,F.toFun p,jacobian F.toFun p)

private theorem gamma_contDiffAt_nat {c : Constants} {A : Wait} (hA : SolvedWait c A)
    (n : ℕ) (i : Index) (p : Four) (hp : p.1 ∈ A.times) :
    ContDiffAt ℝ n (gamma A.metric i) p := by
  let U := A.times ×ˢ (univ : Set Space3)
  have hU : IsOpen U := hA.times_open.prod isOpen_univ
  apply ADM.contDiffAt_metric_iff.mpr
  intro j k
  exact (connection_contDiffOn hU
    (fun a b => (hA.metric_smooth a b).of_le (by simp))
    (fun q hq => (hA.margins q hq.1).2.2.ne) j i k).contDiffAt (hU.mem_nhds ⟨hp,mem_univ _⟩)

/-- Arbitrary finite regularity of the transport field over both open strips. -/
theorem verticalTransportField_contDiffAt {c : Constants} {A B : Wait}
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (n : ℕ) {z : VerticalState} (hz₁ : z.1.1 ∈ A.times) (hz₂ : z.2.1.1 ∈ B.times) :
    ContDiffAt ℝ n (verticalTransportField A B) z := by
  have hL : ContDiffAt ℝ n (fun w : VerticalState => w.2.2) z := contDiff_snd.snd.contDiffAt
  have hV : ContDiffAt ℝ n (fun w : VerticalState => timeColumn w.2.2) z :=
    timeColumn.contDiff.contDiffAt.comp z hL
  have hΓA : ContDiffAt ℝ n (fun w : VerticalState => gamma A.metric 0 w.1) z :=
    (gamma_contDiffAt_nat hA n 0 _ hz₁).comp z contDiff_fst.contDiffAt
  have hΓB (i : Index) : ContDiffAt ℝ n (fun w : VerticalState => gamma B.metric i w.2.1) z :=
    ContDiffAt.fun_comp (g := gamma B.metric i) (f := fun w : VerticalState => w.2.1) z
      (gamma_contDiffAt_nat hB n i _ hz₂) contDiff_snd.fst.contDiffAt
  have hG : ContDiffAt ℝ n (fun w : VerticalState => gammaAlong B.metric w.2.1 (timeColumn w.2.2)) z := by
    unfold gammaAlong
    apply ContDiffAt.sum
    intro i _
    have hC : ContDiffAt ℝ n (fun w : VerticalState => at4 (timeColumn w.2.2) i) z := by
      simp only [← coordinate_apply]
      exact (coordinate i).contDiff.contDiffAt.fun_comp z hV
    exact hC.smul (hΓB i)
  exact contDiffAt_const.prodMk (hV.prodMk ((hL.mul hΓA).sub (hG.mul hL)))

/-- On its source, an open comparison's vertical states solve the transport
field ODE. -/
theorem OpenComparison.verticalState_hasDerivAt {c : Constants} {A B : Wait}
    (F : OpenComparison A B) (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hAt : ∀ p ∈ F.source, p.1 ∈ A.times)
    (hBt : ∀ q ∈ F.target, q.1 ∈ B.times)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    {r : Space3} {s : ℝ} (hs : (s,r) ∈ F.source) :
    HasDerivAt (fun t => F.verticalState (t,r))
      (verticalTransportField A B (F.verticalState (s,r))) s := by
  have hg (i j : Index) : ContDiffOn ℝ 1 (fun q => B.metric q i j) F.target :=
    ((hB.metric_smooth i j).of_le (by simp)).mono fun q hq => ⟨hBt q hq, mem_univ _⟩
  have hp : HasDerivAt (fun t : ℝ => (t,r)) (unit4 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s r)
  have hJ := F.jacobian_vertical_hasDerivAt (fun q hq => (hA.margins q (hAt q hq)).2.2.ne)
    (fun q hq => (hB.margins q (hBt q hq)).2.2.ne) hBs hg hs
  change HasDerivAt (fun t => ((t,r), F.toFun (t,r), jacobian F.toFun (t,r)))
    (unit4 0, timeColumn (jacobian F.toFun (s,r)), jacobian F.toFun (s,r) * gamma A.metric 0 (s,r) -
      gammaAlong B.metric (F.toFun (s,r)) (timeColumn (jacobian F.toFun (s,r))) *
        jacobian F.toFun (s,r)) s
  rw [timeColumn_jacobian]
  have h := hp.prodMk ((F.image_vertical_hasDerivAt hs).prodMk hJ)
  exact h

/-- The transport field admits a jointly continuous local flow at every
state over the two open strips, with a common time interval for all nearby
initial states. -/
theorem verticalTransportField_localFlow {c : Constants} {A B : Wait}
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    {z : VerticalState} (hz₁ : z.1.1 ∈ A.times) (hz₂ : z.2.1.1 ∈ B.times) :
    ∃ r > 0, ∃ τ > 0, ∃ Φ : VerticalState × ℝ → VerticalState,
      (∀ w ∈ ball z r, Φ (w,0) = w ∧ ∀ t ∈ Ioo (-τ) τ,
        HasDerivAt (fun t' => Φ (w,t')) (verticalTransportField A B (Φ (w,t))) t) ∧
      ContinuousOn Φ (ball z r ×ˢ Ioo (-τ) τ) := by
  obtain ⟨τ,hτ,_,r,_,_,hr,hPL⟩ := IsPicardLindelof.of_contDiffAt_one
    (verticalTransportField_contDiffAt hA hB 1 hz₁ hz₂)
  obtain ⟨Φ,hΦ,hC⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hΦ hC
  refine ⟨r,by exact_mod_cast hr,τ,hτ,Φ,?_,hC.mono
    (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)⟩
  intro w hw
  obtain ⟨hw₀,hwD⟩ := hΦ w (ball_subset_closedBall hw)
  exact ⟨hw₀,fun t ht => (hwD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

end QG.Scalar.Geometry
