import QG.Scalar.Integration.ClockLines.RegisteredLineFlight
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMeasurable

/-! The guarded optical row on the travelling leg of the raw signed line. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open private fibre stopped_apply_norm_le from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
open private fibre_eq from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMeasurable

set_option autoImplicit false
set_option maxHeartbeats 1000000

section Raw

variable {c : Constants} (x : Realized c) (R : Split x.H x.H x.H) (G : Iso x.H x.H)
    (raw : ReleaseIndex → Op x.H)

/-- Lift the guarded optical row through the travelling right leg and regroup. -/
def lineFibre (e : ReleaseIndex) : Op x.H :=
  G.toContinuousLinearMap.comp (R.right.pull (raw e))

/-- The lifted, regrouped row is contractive whenever the original row is. -/
theorem lineFibre_norm_le (hcontract : ∀ e z, ‖raw e z‖ ≤ ‖z‖)
    (e : ReleaseIndex) (z : x.H.E) :
    ‖lineFibre x R G raw e z‖ ≤ ‖z‖ := by
  have hnorm : ‖raw e‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact hcontract e u
  have hpull : ‖R.right.pull (raw e)‖ ≤ 1 := (QG.Witness.pullNorm _ _).trans hnorm
  change ‖G (R.right.pull (raw e) z)‖ ≤ ‖z‖
  rw [LinearIsometry.norm_map]
  simpa only [one_mul] using (R.right.pull (raw e)).le_of_opNorm_le hpull z

variable (μ : Measure Front.Fine) (hcontract : ∀ e z, ‖raw e z‖ ≤ ‖z‖)
    (hraw : ∀ z : x.H.E, AEStronglyMeasurable (fun e => raw e z)
      (μ.prod (volume : Measure (ℝ × Space3))))

local notation "ν" => (μ.prod (volume : Measure (ℝ × Space3)))

include hcontract hraw in
private theorem lineFibre_const_measurable (v : x.H.E) :
    AEStronglyMeasurable (fun e => lineFibre x R G raw e v) ν := by
  let V : Submodule ℂ x.H.E :=
    { carrier := {z | AEStronglyMeasurable (fun e => lineFibre x R G raw e z) ν}
      zero_mem' := by simp only [mem_ofPred_eq, map_zero, aestronglyMeasurable_const]
      add_mem' := by
        intro u z hu hz
        change AEStronglyMeasurable (fun e => lineFibre x R G raw e (u + z)) ν
        simp only [map_add]
        exact (show AEStronglyMeasurable (fun e => lineFibre x R G raw e u) ν from hu).add hz
      smul_mem' := by
        intro a u hu
        change AEStronglyMeasurable (fun e => lineFibre x R G raw e (a • u)) ν
        simp only [map_smul]
        exact (show AEStronglyMeasurable (fun e => lineFibre x R G raw e u) ν from hu).const_smul a }
  have hspan : Submodule.span ℂ {v | ∃ u z, v = R.pair u z} ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, z, rfl⟩
    change AEStronglyMeasurable (fun e => lineFibre x R G raw e (R.pair u z)) ν
    let T := G.toContinuousLinearMap.comp (QG.Witness.pairWith (QG.Scalar.Records.swapLegs R) u)
    refine (T.continuous.comp_aestronglyMeasurable (hraw z)).congr (ae_of_all _ fun e => ?_)
    change T (raw e z) = G (R.right.pull (raw e) (R.pair u z))
    rw [R.second]
    rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (R.full v)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n e => lineFibre x R G raw e (s n))
    (fun n => hspan (hs n)) (ae_of_all _ fun e => ?_)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim ε hε] with n hn
  rw [dist_eq_norm, ← map_sub]
  exact (lineFibre_norm_le x R G raw hcontract e _).trans_lt (by simpa only [dist_eq_norm] using hn)

include hcontract hraw in
private theorem lineFibre_apply_measurable {u : ReleaseIndex → x.H.E} (hu : StronglyMeasurable u) :
    AEStronglyMeasurable (fun e => lineFibre x R G raw e (u e)) ν := by
  refine StronglyMeasurable.induction'
    (P := fun v _ => AEStronglyMeasurable (fun e => lineFibre x R G raw e (v e)) ν) ?_ ?_ ?_ u hu
  · exact lineFibre_const_measurable x R G raw μ hcontract hraw
  · intro v z E _ _ hE hv hz
    have heq : (fun e => lineFibre x R G raw e (E.piecewise v z e)) =
        E.piecewise (fun e => lineFibre x R G raw e (v e)) (fun e => lineFibre x R G raw e (z e)) := by
      funext e
      by_cases he : e ∈ E
      · simp only [piecewise_eq_of_mem _ _ _ he]
      · simp only [piecewise_eq_of_notMem _ _ _ he]
    rw [heq]
    exact hv.restrict.piecewise hE.nullMeasurableSet hz.restrict
  · intro v z _ _ hv hlim
    refine aestronglyMeasurable_of_tendsto_ae atTop hv (ae_of_all _ fun e => ?_)
    exact ((lineFibre x R G raw e).continuous.tendsto _).comp (hlim e)

include hcontract hraw in
/-- Fixed-vector tests of the guarded row suffice for either signed line coefficient. -/
theorem lineFlightCoefficients_measurable (K : Hilbert) (s : Schedule) (j : ℕ) (side : Bool)
    (inputMap : K.E →L[ℂ] Lp x.H.E 2 (μ.prod (volume : Measure (ℝ × Space3))))
    (blockMate : K.E →SL[starRingEnd ℂ] K.E) (v : K.E) :
    AEStronglyMeasurable (lineFlightCoefficients x μ K s j side inputMap blockMate (lineFibre x R G raw) v) ν := by
  have hw : AEStronglyMeasurable (fun e : ReleaseIndex => QG.Scalar.Binding.OccupiedTrim.w s j e.2.1) ν :=
    (((QG.Scalar.Binding.OccupiedTrim.w_smooth s j).continuous.measurable.comp
      (measurable_fst.comp measurable_snd))).aestronglyMeasurable
  have hf := lineFibre_apply_measurable x R G raw μ hcontract hraw
    (Lp.stronglyMeasurable (inputMap (if side then v else blockMate v)))
  cases side
  · exact hw.smul ((QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry).continuous.comp_aestronglyMeasurable hf)
  · exact hw.smul hf

end Raw

section Installed

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {A : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs A) (rows : StoppedRows I) (j : ℕ) (hr : 0 < r j)

/-- Specialization to the installed placement gives the original stopped fibre. -/
theorem lineFibre_installed :
    lineFibre x (I.released.placement (r j)).residual ((I.released.placement (r j)).travel j).regroup
        (QG.Scalar.Binding.OccupiedMeasurable.raw I rows j hr) = fibre I rows j hr := by
  funext e
  exact ContinuousLinearMap.ext fun z => (fibre_eq I rows j hr e z).symm

/-- The installed guarded raw row satisfies the pointwise contraction used above. -/
theorem lineRaw_installed_norm_le (e : ReleaseIndex) (z : x.H.E) :
    ‖QG.Scalar.Binding.OccupiedMeasurable.raw I rows j hr e z‖ ≤ ‖z‖ := by
  unfold QG.Scalar.Binding.OccupiedMeasurable.raw
  dsimp only
  split
  · rename_i h
    exact stopped_apply_norm_le (rows j hr e.1 e.2.2 h.2.1)
      (I.released.incident.toPorts e.2.2) e.2.1 z
  · simp only [zero_apply, norm_zero, norm_nonneg]

end Installed

end QG.Scalar.Integration.RegisteredClockBlocks
