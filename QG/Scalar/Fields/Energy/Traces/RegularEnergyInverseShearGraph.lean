import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixImplicit
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntrancePhysicalGerm
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeAction

/-! Registration of the selected stationary branch in the original
completed order-six equation. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (units)

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- Retain the same eight Dirichlet representatives in the order-two
completion used by the canonical action. -/
private def regularEnergyLowerAuxiliary : StrongAux →L[ℝ] Auxiliary 2 :=
  let L (q : AuxiliarySlot) := dirichletForget (show 2 ≤ 6 by decide) ∘L
    ContinuousLinearMap.proj q
  let V (b : Bool) := assembleVector ∘L ContinuousLinearMap.pi (fun i => L (b, some i))
  ((L (false, none)).prod (V false)).prod ((L (true, none)).prod (V true))

private theorem regularEnergyLowerAuxiliary_slot (u : StrongAux) (q : AuxiliarySlot) :
    auxiliarySlot (realizeAux (regularEnergyLowerAuxiliary u)) q = ⇑(dirichletValue 4 (u q)) := by
  rw [auxiliarySlot_realizeAux]
  congr 1
  rcases q with ⟨(_ | _), (_ | i)⟩
  · rfl
  · change scalarDerivativeBCF [] (by simp)
        (vectorComponent i (assembleVector (fun j => dirichletForget _ (u (false, some j))))) = _
    rw [vectorComponent_assembleVector]
    rfl
  · rfl
  · change scalarDerivativeBCF [] (by simp)
        (vectorComponent i (assembleVector (fun j => dirichletForget _ (u (true, some j))))) = _
    rw [vectorComponent_assembleVector]
    rfl

private theorem regularEnergy_auxiliary_eq_of_slots {a b : Aux}
    (h : ∀ q : AuxiliarySlot, auxiliarySlot a q = auxiliarySlot b q) : a = b :=
  Prod.ext (Prod.ext (h (false, none)) (funext fun i => h (false, some i)))
    (Prod.ext (h (true, none)) (funext fun i => h (true, some i)))

private theorem regularEnergyLowerAuxiliary_affine {a : Aux} (U z : StrongAux) (x : Phase)
    (hU : ∀ (q : AuxiliarySlot) (p : Space3), dirichletValue 4 (U q) p = auxiliarySlot a q p) :
    realizeAux (regularEnergyLowerAuxiliary (U + z)) = phaseSixAuxiliary a (x, z) := by
  apply regularEnergy_auxiliary_eq_of_slots
  intro q
  funext p
  rw [regularEnergyLowerAuxiliary_slot, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
  change dirichletValue 4 (U q + z q) p = auxiliarySlot a q p + dirichletValue 4 (z q) p
  rw [map_add, BoundedContinuousFunction.add_apply, hU]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A physical selected solution in the uniqueness neighborhood belongs
to the entrance's smooth graph. The selected increment only has to be
represented in the strong ball. Its continuity is a conclusion when the
free coordinates vary smoothly. -/
theorem regularEnergySelectedPhaseSixGraph (A : Continuation g J) (t : ℝ)
    {C : ℝ} (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∃ lift : Phase → Auxiliary 2,
      ContDiffOn ℝ n lift (Metric.ball 0 ε) ∧
      ∀ (Y : Amp) (x : Phase), x ∈ Metric.ball 0 ε →
        SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
        ∀ {m : ℕ} {d : ℝ} {B : ℕ → ℝ},
          onBranch (A.y t) (A.a t) m d B (A.solve t) →
          xNorm m (Y - A.y t) < d →
          (∃ u : StrongAux, u ∈ Metric.ball 0 ε ∧ A.solve t Y = phaseSixAuxiliary (A.a t) (x,u)) →
          Energy.Stationary units Y 0 (A.solve t Y) ∧ realizeAux (lift x) = A.solve t Y ∧
          ∀ p : Space3, let d := (fieldValues units (coordinates 2 Y, lift x) p).metric.det
            lo ≤ d ∧ d ≤ hi := by
  obtain ⟨Z, _, hZ, hGraph⟩ := continuationCentre_phaseSixStationaryGraph A t hC n hn
  obtain ⟨U, hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  obtain ⟨ρ, hρ, hρGraph⟩ := Metric.eventually_nhds_iff_ball.mp hGraph
  obtain ⟨τ, hτ, hτZ⟩ := Metric.eventually_nhds_iff_ball.mp (hZ.eventually (by simp))
  obtain ⟨r, hr, lo, hi, hlo, hhi, hBand⟩ :=
    continuationCentre_phaseSixStrongResidual_on_compact A (K := {t}) isCompact_singleton n
  let ε := min ρ (min τ r)
  let lift (x : Phase) := regularEnergyLowerAuxiliary (U + Z x)
  have hLift : ContDiffOn ℝ n lift (Metric.ball 0 ε) := by
    intro x hx
    exact (regularEnergyLowerAuxiliary.contDiff.contDiffAt.comp x
      (contDiffAt_const.add (hτZ x (Metric.ball_subset_ball ((min_le_right _ _).trans
        (min_le_left _ _)) hx)))).contDiffWithinAt
  refine ⟨ε, lt_min hρ (lt_min hτ hr), lo, hi, hlo, hhi, lift, hLift,
    fun Y x hx hY hcoord m d B hBranch hNear hStrong => ?_⟩
  obtain ⟨u, hu, huβ⟩ := hStrong
  have hxu : (x,u) ∈ Metric.ball (0 : StrongPhaseSixParameter) ρ := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hx hu ⊢
    exact ⟨hx.trans_le (min_le_left _ _), hu.trans_le (min_le_left _ _)⟩
  have hs := (hBranch.2 _ hY hNear).1
  have hweak (v : Aux) (hv : QG.ScalarModel.variation v) :
      weakVariation units Y (A.solve t Y) v = 0 :=
    (zeroSource_action_hasDerivAt_weakVariation (Energy.regularPoint_of_stationary hs hY)
      hY (fun f hf => (hs.regular f hf).1) hs.defined hv).unique (hs.critical v hv)
  rw [huβ] at hweak
  have hzu : Z x = u := (hρGraph (x,u) hxu Y hY hcoord).mpr hweak
  have hLiftEq : realizeAux (lift x) = A.solve t Y :=
    (regularEnergyLowerAuxiliary_affine U (Z x) x hU).trans (by rw [hzu, ← huβ])
  refine ⟨hs, hLiftEq, fun p => ?_⟩
  have hxu' : (x,u) ∈ Metric.ball (0 : StrongPhaseSixParameter) r := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hx hu ⊢
    exact ⟨hx.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hb := (hBand t (mem_singleton t)).1 (x,u) hxu' p
  dsimp only at hb
  have hOf (v : DensityValues) : DensityValues.ofCoords v.coords = v := by cases v; rfl
  rw [phaseSixCompletedValue_eq (A.lift t).2.1 hY (continuation_centre_value_spatialJetMemLp A t)
    hcoord p, hOf, ← huβ] at hb
  dsimp only
  rwa [fieldValues_eq_baseDensityValues units hY, hLiftEq]

end QG.Scalar.Fields
