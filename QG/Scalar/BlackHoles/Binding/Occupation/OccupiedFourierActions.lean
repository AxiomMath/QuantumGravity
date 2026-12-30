import QG.Scalar.BlackHoles.Records.Release.ReleasedFourierTest
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Covariance of the installed positive release transform on its full L² domain. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.ReleasedColumn
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding.OccupiedFourierActions

open QG.Scalar.Barriers (transferCut measurableSet_transferCut tendsto_eLpNorm_transferCut_sub)
open QG.Scalar.Records (releasedFourier_test)
open MovingAttachmentRotation (restLift)

set_option maxHeartbeats 1000000

private def pullRelease (T : Front.Fine → Front.Fine) (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : ReleaseIndex) : ReleaseIndex :=
  (T p.1, p.2.1, D p.2.2)

private def pullJoint (T : Front.Fine → Front.Fine) (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : JointIndex) : JointIndex :=
  (T p.1, p.2.1, p.2.2.1, D p.2.2.2)

private theorem prod_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {T : α → α} {D : β → β}
    (hT : MeasurePreserving T μ μ) (hD : MeasurePreserving D ν ν) :
    MeasurePreserving (fun p : α × β => (T p.1, D p.2)) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (fun p : α × β => (T p.1, D p.2)) :=
    hT.measurable.prodMap hD.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs,
    ← hT.lintegral_comp (measurable_measure_prodMk_left hs)]
  apply lintegral_congr
  intro q
  change ν (D ⁻¹' ((fun y => (T q, y)) ⁻¹' s)) = ν ((fun y => (T q, y)) ⁻¹' s)
  rw [← Measure.map_apply hD.measurable (measurable_prodMk_left hs), hD.map_eq]

private theorem release_preserving {μ : Measure Front.Fine} {T : Front.Fine → Front.Fine}
    (hT : MeasurePreserving T μ μ) (D : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (pullRelease T D) (μ.prod (volume : Measure (ℝ × Space3)))
      (μ.prod (volume : Measure (ℝ × Space3))) :=
  prod_preserving hT ((MeasurePreserving.id (volume : Measure ℝ)).prod D.measurePreserving)

private theorem joint_preserving {μ : Measure Front.Fine} {T : Front.Fine → Front.Fine}
    (hT : MeasurePreserving T μ μ) (D : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (pullJoint T D) (μ.prod (volume : Measure (ℝ × ℝ × Space3)))
      (μ.prod (volume : Measure (ℝ × ℝ × Space3))) :=
  prod_preserving hT ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod D.measurePreserving))

private theorem releaseFourier_pull {H : Hilbert} (bump : ℝ → ℝ) (shear : ℝ)
    (T : Front.Fine → Front.Fine) (hT : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (v : ReleaseIndex → H.E) (p : JointIndex) :
    releaseFourier bump shear (v ∘ pullRelease T D) p =
      releaseFourier bump shear v (pullJoint T D p) := by
  let window : ℝ → ℝ := fun s => (Real.sqrt (K p.1.1))⁻¹ * bump (s / K p.1.1)
  let g (X : Space3) := shiftedWindow (H := H) window (fun u => v (T p.1, u, X))
    shear p.2.1 p.2.2.1
  have hScale : K (T p.1).1 = K p.1.1 := by unfold K; rw [hT p.1]
  unfold releaseFourier
  simp only [pullJoint, hScale]
  change momentumFourier (H := H) (g ∘ D) p.2.2.2 = momentumFourier (H := H) g (D p.2.2.2)
  unfold momentumFourier
  congr 1
  have hInt := D.symm.measurePreserving.integral_comp D.symm.toHomeomorph.measurableEmbedding
    (fun X : Space3 => cis (-⟪X, p.2.2.2⟫_ℝ) • (g ∘ D) X)
  have hInner (X : Space3) : ⟪D.symm X, p.2.2.2⟫_ℝ = ⟪X, D p.2.2.2⟫_ℝ := by
    rw [← D.inner_map_map (D.symm X) p.2.2.2, D.apply_symm_apply]
  simpa only [Function.comp_apply, hInner, D.apply_symm_apply] using hInt.symm

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (R : ℝ)

local notation "labels" => (Placement.labelMeasure (I.released.placement R))
local notation "ν" => (Measure.prod labels (volume : Measure (ℝ × Space3)))
local notation "μ" => (Measure.prod labels (volume : Measure (ℝ × ℝ × Space3)))

private theorem fourier_pull (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T labels labels) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (v : Lp x.H.E 2 ν) :
    I.released.fourier R true (Lp.compMeasurePreserving (pullRelease T D) (release_preserving hT D) v) =
      Lp.compMeasurePreserving (pullJoint T D) (joint_preserving hT D) (I.released.fourier R true v) := by
  let U := I.released.fourier R true
  let P := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullRelease T D) (release_preserving hT D)
  let Q := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullJoint T D) (joint_preserving hT D)
  let g (N : ℕ) := (transferCut N).indicator (⇑v)
  have hg (N : ℕ) : MemLp (g N) 2 ν :=
    (Lp.memLp v).indicator (measurableSet_transferCut N).nullMeasurableSet
  let vN (N : ℕ) := (hg N).toLp (g N)
  have hlim : Tendsto vN atTop (𝓝 v) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg _ (Lp.memLp v)).2
      (tendsto_eLpNorm_transferCut_sub (Lp.memLp v))
    rwa [Lp.toLp_coeFn] at h
  have hcompact (N : ℕ) : U (P (vN N)) = Q (U (vN N)) := by
    let gD := g N ∘ pullRelease T D
    have hgD : MemLp gD 2 ν := (hg N).comp_measurePreserving (release_preserving hT D)
    have hc (q : Front.Fine) (u : ℝ) (X : Space3) (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) :
        g N (q, u, X) = 0 :=
      indicator_of_notMem
        (fun hin : (q, u, X) ∈ transferCut N => h.elim (not_lt_of_ge hin.1) (not_lt_of_ge hin.2)) _
    have hcD (q : Front.Fine) (u : ℝ) (X : Space3) (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) :
        gD (q, u, X) = 0 := by
      apply hc (T q) u (D X)
      rwa [D.norm_map]
    have hP : P (vN N) = hgD.toLp gD := rfl
    rw [hP]
    apply Lp.ext
    have hout := I.released.fourierCompact R (g N) (hg N) N hc
    filter_upwards [I.released.fourierCompact R gD hgD N hcD,
      Lp.coeFn_compMeasurePreserving (U (vN N)) (joint_preserving hT D),
      (joint_preserving hT D).quasiMeasurePreserving.ae hout] with p hp hQ hU
    exact hp.trans ((releaseFourier_pull _ _ T hDyad D (g N) p).trans (hU.symm.trans hQ.symm))
  have hleft := (U.continuous.comp P.continuous).continuousAt.tendsto.comp hlim
  have hright := (Q.continuous.comp U.continuous).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (hleft.congr hcompact) hright

/-- The actual positive release Fourier transform intertwines label and
centre pullbacks with the same momentum pullback and constant fibre operator. -/
theorem fourier_covariance (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T labels labels) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (A : Op x.H) (v w : Lp x.H.E 2 ν)
    (hw : ∀ᵐ p : ReleaseIndex ∂ν, w p = A (v (T p.1, p.2.1, D p.2.2))) :
    ∀ᵐ p : JointIndex ∂μ,
      (I.released.fourier R true w) p =
        A ((I.released.fourier R true v) (T p.1, p.2.1, p.2.2.1, D p.2.2.2)) := by
  let P := Lp.compMeasurePreserving (pullRelease T D) (release_preserving hT D) v
  let U := I.released.fourier R true
  let Q := Lp.compMeasurePreserving (pullJoint T D) (joint_preserving hT D) (U v)
  have hP : w = A.compLpL 2 ν P := by
    apply Lp.ext
    filter_upwards [hw, A.coeFn_compLpL P, Lp.coeFn_compMeasurePreserving v (release_preserving hT D)]
      with p hp hA hv
    exact hp.trans ((congrArg A hv.symm).trans hA.symm)
  have hU : U w = A.compLpL 2 μ Q := by
    change I.released.fourier R true w = _
    rw [hP, releasedFourier_test I R A P]
    exact congrArg (A.compLpL 2 μ) (fourier_pull I R T hT hDyad D v)
  change ∀ᵐ p ∂μ, U w p = A (U v (pullJoint T D p))
  rw [hU]
  filter_upwards [A.coeFn_compLpL Q, Lp.coeFn_compMeasurePreserving (U v) (joint_preserving hT D)]
    with p hp hQ
  exact hp.trans (congrArg A hQ)

/-- Signed-prompt reversal commutes with the installed positive transform. -/
theorem fourier_sign (hT : MeasurePreserving Front.reverse labels labels)
    (v w : Lp x.H.E 2 ν)
    (hw : ∀ᵐ p : ReleaseIndex ∂ν, w p = x.θ.boundary.symmetry.sign (v (Front.reverse p.1, p.2))) :
    ∀ᵐ p : JointIndex ∂μ,
      (I.released.fourier R true w) p =
        x.θ.boundary.symmetry.sign ((I.released.fourier R true v) (Front.reverse p.1, p.2)) :=
  fourier_covariance I R Front.reverse hT (fun _ => rfl) (LinearIsometryEquiv.refl ℝ Space3)
    x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap v w hw

/-- Rest rotations pull back physical centres and joint momenta by the same isometry. -/
theorem fourier_rotate (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (v w : Lp x.H.E 2 ν)
    (hw : ∀ᵐ p : ReleaseIndex ∂ν,
      w p = x.F.boost L (v (p.1, p.2.1, (restLift L hL).momentum.symm p.2.2))) :
    ∀ᵐ p : JointIndex ∂μ,
      (I.released.fourier R true w) p =
        x.F.boost L ((I.released.fourier R true v)
          (p.1, p.2.1, p.2.2.1, (restLift L hL).momentum.symm p.2.2.2)) :=
  fourier_covariance I R id (MeasurePreserving.id labels) (fun _ => rfl)
    (restLift L hL).momentum.symm (x.F.boost L).toLinearIsometry.toContinuousLinearMap v w hw

end QG.Scalar.Binding.OccupiedFourierActions
