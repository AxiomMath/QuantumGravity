import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual
import QG.Scalar.Geometry.MassVariation.MassRayStrongPairingContinuity

/-! The exact canonical weak equation on all completed strong increments
of the entrance chart. -/

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

@[reducible] private local instance entrancePairingWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance entrancePairingWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- Zero residual is equivalent to the original weak equation on every
compact smooth variation. -/
theorem strongResidual_zero_iff_weakVariation {c : Constants} {y : Amp} {a : Aux}
    (F : AuxiliarySlot → ScalarCompletion 6)
    (hpair : ∀ v : TestAux, compactAux v →
      ⟪strongAuxiliaryForget F, includeWeakAux v⟫_ℝ = weakVariation c y a (testAux v)) :
    F = 0 ↔ ∀ v, QG.ScalarModel.variation v → weakVariation c y a v = 0 := by
  have hzero : strongAuxiliaryForget (0 : AuxiliarySlot → ScalarCompletion 6) = (0 : WeakAuxiliary) :=
    strongAuxiliaryForget.map_zero
  constructor
  · intro h v hv
    obtain ⟨b,rfl⟩ := exists_testAux hv
    rw [← hpair b hv, h, hzero, inner_zero_left]
  · intro h
    apply strongAuxiliaryForget_injective
    rw [hzero]
    apply ext_inner_right ℝ
    intro w
    refine dense_includeCompactWeak.induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro v
    change ⟪strongAuxiliaryForget F, includeWeakAux v.val⟫_ℝ = ⟪0, includeWeakAux v.val⟫_ℝ
    rw [inner_zero_left, hpair v.val v.property]
    exact h _ v.property

/-- On regular smooth finite inputs, the same residual is exactly the
criticality condition of the zero-source action. -/
theorem strongResidual_zero_iff_actionCritical {c : Constants} {y : Amp} {a : Aux}
    (F : AuxiliarySlot → ScalarCompletion 6)
    (hpair : ∀ v : TestAux, compactAux v →
      ⟪strongAuxiliaryForget F, includeWeakAux v⟫_ℝ = weakVariation c y a (testAux v))
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hf : Energy.finite c y 0 a) :
    F = 0 ↔ ∀ v, QG.ScalarModel.variation v →
      HasDerivAt (fun s : ℝ => Energy.action c y 0 (a + s • v)) 0 0 := by
  rw [strongResidual_zero_iff_weakVariation F hpair]
  constructor
  · intro h v hv
    simpa only [h v hv] using zeroSource_action_hasDerivAt_weakVariation hr hy ha hf hv
  · intro h v hv
    exact (zeroSource_action_hasDerivAt_weakVariation hr hy ha hf hv).unique (h v hv)

/-- On a common open strong ball the residual is Cⁿ and has the original
weak pairing on all eight completed auxiliary slots. Its exact zero
set is the weak stationary equation. -/
theorem continuationCentre_strongResidual_all
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : StrongRayParameter → (AuxiliarySlot → ScalarCompletion 6),
      ContDiffOn ℝ n F (Metric.ball 0 r) ∧ F 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : StrongRayParameter) r,
        ∀ v : TestAux, compactAux v →
          ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
            weakVariation units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) (testAux v)) ∧
      (∀ z ∈ Metric.ball (0 : StrongRayParameter) r,
        F z = 0 ↔ ∀ v, QG.ScalarModel.variation v →
          weakVariation units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) v = 0) := by
  obtain ⟨r₀,hr₀,F,hF,hzero,hpair⟩ := continuationCentre_strongResidual A t w hw n
  obtain ⟨r₁,hr₁,m,M,hm,hM,hdet⟩ := continuationStrongRay_det_range A t w hw
  let r := min r₀ r₁
  let U := Metric.ball (0 : StrongRayParameter) r
  have hsub₀ : U ⊆ Metric.ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub₁ : U ⊆ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hF' := hF.mono hsub₀
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  have hc (v : TestAux) (hv : compactAux v) :=
    weakVariation_continuousOn_strongRay hy hw (A.a t)
      (fun q => (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 2)
      ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
      (U := U) hm hM (fun z hz => hdet z
        (by simpa only [Metric.mem_ball, dist_zero_right] using hsub₁ hz)) v hv
  have hp (z : StrongRayParameter) (hz : z ∈ U) (v : TestAux) (hv : compactAux v) :=
    strongResidual_pairing_extend Metric.isOpen_ball F hF'.continuousOn _ (hc v hv) v
      (fun z hz hsz => hpair z (hsub₀ hz) hsz v hv) z hz
  exact ⟨r,lt_min hr₀ hr₁,F,hF',hzero,hp,fun z hz =>
    strongResidual_zero_iff_weakVariation (F z) (hp z hz)⟩

end QG.Scalar.Geometry.Dirichlet
