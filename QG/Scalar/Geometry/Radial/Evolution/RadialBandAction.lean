import QG.Scalar.Geometry.MassVariation.SelectedMassSlopeChart
import QG.Canonical.CarrierLabels
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Mixed derivatives of the reduced action on the original radial stationary chart. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- At the selected radial centre one continuous symmetric bilinear form
gives the mixed derivative of the original reduced action along every
pair of smooth free directions. Both variations use the same lift. -/
theorem radial_selected_action_mixed_derivative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) :
    ∃ B : Bilinear, (∀ p q, B p q = B q p) ∧
      ∀ u v : Amp, SmoothEnergy u → SmoothEnergy v →
        HasDerivAt (fun s : ℝ => deriv (fun z : ℝ =>
          let Y := A.y a + s • u + z • v
          Energy.action units Y 0 (A.solve a Y)) 0)
          (B (coordinates 6 u) (coordinates 6 v)) 0 := by
  obtain ⟨r, hr, F, hF, hRep⟩ := continuation_selected_action_chart_germ_C3 A a
  let B : Bilinear := fderiv ℝ (fderiv ℝ F) 0
  have hSym : IsSymmSndFDerivAt ℝ F 0 :=
    hF.isSymmSndFDerivAt (by norm_num)
  refine ⟨B, hSym.eq, fun u v hu hv => ?_⟩
  let U := coordinates 6 u
  let V := coordinates 6 v
  let Y (s z : ℝ) := A.y a + s • u + z • v
  let A0 (s z : ℝ) := Energy.action units (Y s z) 0 (A.solve a (Y s z))
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hY (s z : ℝ) : SmoothEnergy (Y s z) :=
    fun m => x_add (x_add (hy m) (x_smul s (hu m))) (x_smul z (hv m))
  have hRep' (s z : ℝ) (hs : |s| * xNorm 6 u < r/2) (hz : |z| * xNorm 6 v < r/2) :
      A0 s z = F (s • U + z • V) := by
    have hbal : Y s z - A.y a = s • u + z • v := by dsimp [Y]; abel
    have hn : xNorm 6 (Y s z - A.y a) < r := by
      rw [hbal]
      apply (xNorm_add_le (x_smul s (hu 6)) (x_smul z (hv 6))).trans_lt
      rw [xNorm_smul s (hu 6), xNorm_smul z (hv 6)]
      linarith
    have hCoord : coordinates 6 (Y s z) - coordinates 6 (A.y a) = s • U + z • V := by
      dsimp only [Y, U, V]
      rw [coordinates_add (x_add (hy 6) (x_smul s (hu 6))) (x_smul z (hv 6)),
        coordinates_add (hy 6) (x_smul s (hu 6)),
        coordinates_smul s (hu 6), coordinates_smul z (hv 6)]
      abel
    change Energy.action units (Y s z) 0 _ = _
    rw [← hRep _ (hY s z) hn, hCoord]
  have hSmall (w : Amp) : ∀ᶠ s : ℝ in 𝓝 0, |s| * xNorm 6 w < r/2 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 w < r/2 by simp [hr])
  have hdiff : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ F (s • U) := by
    have hF' := hF.eventually (by norm_num)
    have ht : Tendsto (fun s : ℝ => s • U) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun s : ℝ => s • U) := continuous_id.smul continuous_const
      simpa only [zero_smul] using h.continuousAt.tendsto (x := (0 : ℝ))
    exact (ht.eventually hF').mono fun s hs => hs.differentiableAt (by norm_num)
  have he : (fun s => deriv (A0 s) 0) =ᶠ[𝓝 0]
      fun s : ℝ => fderiv ℝ F (s • U) V := by
    filter_upwards [hSmall u, hdiff] with s hs hFs
    have hl : HasDerivAt (fun z : ℝ => s • U + z • V) V 0 := by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (s • U))
    have hd := hFs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    apply (hd.congr_of_eventuallyEq ?_).deriv
    exact (hSmall v).mono fun z hz => hRep' s z hs hz
  have hGrad : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hLine : HasDerivAt (fun s : ℝ => s • U) U 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const U
  have hGradLine := hGrad.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  let ev := ContinuousLinearMap.apply ℝ ℝ V
  exact (ev.hasFDerivAt.comp_hasDerivAt 0 hGradLine).congr_of_eventuallyEq he

/-- The derivative of the actual entrance reading rate, tested on a
Schwartz label, is the same mixed Hessian on every smooth direction.
The canonical Hamilton equation is used on each nearby signed flight
and the stationary chart is the one chosen by that flight family. -/
theorem radial_selected_hamilton_reading_rate
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a : ℝ) :
    ∃ B : Bilinear, (∀ p q, B p q = B q p) ∧
      ∀ u : Amp, SmoothEnergy u → ∀ v : Label,
        HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
          ell units (amplitude 1 v) (A.flow a t (A.y a + s • u))) a)
          (B (coordinates 6 u) (coordinates 6 (energyData units v))) 0 := by
  obtain ⟨B, hSym, hB⟩ := radial_selected_action_mixed_derivative A a
  obtain ⟨I, _, _, hI, _, _, _, d, _, ε, hε, hεd, _, _, hDesc, hMotion⟩ :=
    A.moves {a} isCompact_singleton
  obtain ⟨_, _, _, hSlab, _⟩ := hMotion a (mem_singleton _)
  have haI : a ∈ I := hI (mem_singleton _)
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  refine ⟨B, hSym, fun u hu v => ?_⟩
  let w := energyData units v
  have hw : SmoothEnergy w := Canonical.CarrierLabels.smoothLabels units v
  let Y (s : ℝ) := A.y a + s • u
  have hY (s : ℝ) : SmoothEnergy (Y s) := fun m => x_add (hy m) (x_smul s (hu m))
  have hSmall (z : Amp) : ∀ᶠ s : ℝ in 𝓝 0, |s| * xNorm 6 z < ε/2 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 z < ε/2 by simp [hε])
  apply (hB u w hu hw).congr_of_eventuallyEq
  filter_upwards [hSmall u] with s hs
  have hNear : admissible (A.y a) ε (Y s) := by
    refine ⟨hY s, ?_⟩
    dsimp only [Y]
    rw [add_comm (A.y a), add_sub_cancel_right, xNorm_smul s (hu 6)]
    linarith
  obtain ⟨hEntrance, he⟩ := hSlab (Y s) hNear
  obtain ⟨D, hEnergy, hRead⟩ := ((he.2 a haI).2.2.1 v)
  have hRate : deriv (fun z : ℝ => Energy.action units (Y s + z • w) 0
        (A.solve a (Y s + z • w))) 0 = D := by
    apply HasDerivAt.deriv
    apply hEnergy.congr_of_eventuallyEq
    filter_upwards [hSmall w] with z hz
    let V := Y s + z • w
    let U := A.flow a a (Y s) + z • w
    have hEq : U =ᵐ[volume] V := hEntrance.add EventuallyEq.rfl
    have hv : admissible (A.y a) d V := by
      refine ⟨fun m => x_add (hY s m) (x_smul z (hw m)), ?_⟩
      have hbal : V - A.y a = s • u + z • w := by dsimp [V, Y]; abel
      rw [hbal]
      apply lt_of_lt_of_le _ hεd
      apply (xNorm_add_le (x_smul s (hu 6)) (x_smul z (hw 6))).trans_lt
      rw [xNorm_smul s (hu 6), xNorm_smul z (hw 6)]
      linarith
    have hsEq := hDesc a haI U V (admissible_congr hEq hv) hv hEq
    change Energy.action units V 0 (A.solve a V) = Energy.action units U 0 (A.solve a U)
    rw [hsEq, action_congr units hEq]
  exact hRead.deriv.trans hRate.symm

end QG.Scalar.Geometry.Dirichlet
