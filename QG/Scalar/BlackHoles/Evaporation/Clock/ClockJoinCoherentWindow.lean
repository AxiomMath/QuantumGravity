import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentDeparture
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinAdmittedCount
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal

/-! The coherent comparison uses the actual seed and real-age sector as
linear maps on the whole occupied orientation space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw (Opening Feed Live)
open QG.Scalar.Scattering (finiteCount_iff)
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QG.Scalar.Evaporation.ClockJoinCoherentWindow

open PhysicalStationaryOpening (Family)
open PhysicalStrictExitContinuation (windowCost lastSector_of_native_window)
open ClockJoinAdmittedCount ClockJoinTerminalCount ClockJoinPlacedCountWindow ClockJoinCountWindow
open ClockJoinCoherentDeparture ClockJoinCountTransport ClockJoinReachedCount
open private departedFlight departedFlight_le from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTerminalCount
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {L : ℝ} {F : Barrier} {B : Canonical.BH.System w f L F}
  {b : Radius} {p : Body.Calibration b} {s : IdleLaw.Setting}
  (P : Opening B s) (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)

/-- The original admitted seed as a continuous operator on coherent
orientation inputs. Its basis columns are the installed seeds. -/
def seedMap : (Dits P.orient).E →L[ℂ] P.transport.K.E :=
  ({ toFun := QG.Canonical.PartnerEntry.seed G.admission P.transport g e
     map_add' := by
       intro u v
       simp only [QG.Canonical.PartnerEntry.seed, map_add, PiLp.add_apply, add_mul, add_div, add_smul,
         Finset.sum_add_distrib]
     map_smul' := by
       intro z v
       simp only [QG.Canonical.PartnerEntry.seed, RingHom.id_apply, map_smul, PiLp.smul_apply,
         smul_eq_mul, mul_assoc, mul_div_assoc, Finset.smul_sum, smul_smul] } :
    (Dits P.orient).E →ₗ[ℂ] P.transport.K.E).toContinuousLinearMap

@[simp]
theorem seedMap_apply (u : (Dits P.orient).E) :
    seedMap P G g e u = QG.Canonical.PartnerEntry.seed G.admission P.transport g e u := rfl

/-- For both signs the admitted seed is half an isometry throughout the
original occupied orientation space. -/
theorem seedMap_norm (hg : spinFrame g) (u : (Dits P.orient).E) :
    ‖seedMap P G g e u‖ = ‖u‖ / 2 := by
  have h := congrArg Complex.re (QG.Scalar.Evaporation.terminalSeed_inner P G hg e u u)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, P.transport.out.norm_map] at h
  have h' : ‖seedMap P G g e u‖ ^ 2 = (‖u‖ / 2) ^ 2 := by
    rw [seedMap_apply]
    norm_num [Complex.div_re, pow_two, Complex.mul_re] at h ⊢
    nlinarith only [h]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h'

/-- Use the original physical strong exit for the orientation isometry
that transports the coherent column. -/
def strongOrientationIso (hg : spinFrame g) : Iso (Dits P.orient) x.H where
  toLinearMap := ((2 : ℂ) • P.transport.outPhys.toLinearIsometry.toContinuousLinearMap.comp (seedMap P G g e)).toLinearMap
  norm_map' u := by
    change ‖(2 : ℂ) • P.transport.outPhys (seedMap P G g e u)‖ = ‖u‖
    rw [norm_smul, P.transport.outPhys.norm_map, seedMap_norm P G g e hg]
    simp only [Complex.norm_ofNat]
    ring

/-- The literal two-term real-age last sector as one continuous map. -/
def lastSectorMap (age : ℝ) (i : Fin 3) : P.transport.K.E →L[ℂ] x.H.E :=
  ∑ j : Fin 2, (P.walk.emitted.bounded (fun u => lastTurn P.turn (age / period P.d) u i j)).comp
    (P.transport.empty.toContinuousLinearMap.adjoint.comp (P.transport.turnComponent P.turn age j))

@[simp]
theorem lastSectorMap_apply (age : ℝ) (i : Fin 3) (v : P.transport.K.E) :
    lastSectorMap P age i v = P.transport.lastSector P.turn age i v := by
  simp [lastSectorMap, PartnerWalk.Data.lastSector]

/-- Quantify the real-age window test on the original logical unit
ball. The estimate is in the operator norm used by the coherent pair,
with the same selected spectrum and empty-leg difference. -/
theorem lastSector_operator_le_of_window (age : ℝ) (i : Fin 3) (Q : Finset ℤ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hg : spinFrame g)
    (hwindow : ∀ u : (Dits P.orient).E, ‖u‖ = 1 → ∀ q ∈ Q,
      let n := ⌊age / period P.d⌋ + q
      let v := seedMap P G g e u
      ‖P.transport.empty.toContinuousLinearMap.adjoint (partnerSignedIterate P.transport.U n v) -
        partnerSignedIterate P.walk.S n (P.transport.outPhys v)‖ ≤ δ) :
    let X := (lastSectorMap P age i).comp (seedMap P G g e)
    let Y := if i = 0 then P.transport.outPhys.toLinearIsometry.toContinuousLinearMap.comp (seedMap P G g e) else 0
    ‖X - Y‖ ≤ windowCost P.turn P.d age Q δ 1 := by
  intro X Y
  have hle (u : (Dits P.orient).E) (hu : ‖u‖ = 1) :
      ‖(X - Y) u‖ ≤ windowCost P.turn P.d age Q δ 1 := by
    let v := seedMap P G g e u
    have hnorm : ‖v‖ + ‖P.transport.outPhys v‖ = 1 := by
      rw [P.transport.outPhys.norm_map, show ‖v‖ = ‖u‖ / 2 from seedMap_norm P G g e hg u, hu]
      norm_num
    have hw := lastSector_of_native_window P.transport P.shape age i Q v (P.transport.outPhys v)
      δ (hwindow u hu)
    rw [hnorm] at hw
    change ‖lastSectorMap P age i v - Y u‖ ≤ _
    rw [lastSectorMap_apply]
    by_cases hi : i = 0
    · have hY : Y u = P.transport.outPhys v := by
        dsimp only [Y]
        rw [ite_eq_left hi]
        rfl
      rw [hY]
      simpa only [ite_eq_left hi] using hw
    · simpa only [Y, ite_eq_right hi, zero_apply] using hw
  have hnonneg : 0 ≤ windowCost P.turn P.d age Q δ 1 := by
    unfold windowCost
    exact Finset.sum_nonneg fun _ _ => add_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hδ)
      (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) zero_le_one)
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hnonneg hle

/-- An operator error at the real-age sector controls the whole coherent
native count defect on the actual departed wave after its measured
exit, free date and angular action. -/
theorem departedPair_coherent_cutoff (hg : spinFrame g) (age : ℝ) (i : Fin 3)
    (l : Option ℕ) {Nold Nnew cap : ℕ} (hcap : Nold + Nnew ≤ cap)
    (old : Fin P.orient → x.H.E) (hold : ∀ j, finiteCount x Nold (old j))
    (href : ∀ j : Fin P.orient, finiteCount x Nnew
      (P.transport.outPhys (QG.Canonical.BH.IdleLaw.seed G g e j))) :
    let X := (lastSectorMap P age i).comp (seedMap P G g e)
    let Y := if i = 0 then P.transport.outPhys.toLinearIsometry.toContinuousLinearMap.comp (seedMap P G g e) else 0
    let J := openingWaveCombine x B.H s
    let u := ∑ j, J.joint.pair (old j) (P.axes.rotate g e (QG.Canonical.BH.IdleLaw.moving P G.E
      (.departed i l) age none (QG.Canonical.BH.IdleLaw.seed G g e j)))
    ‖u - nativeJointCutoff x B.H s cap u‖ ≤ ‖X - Y‖ * Real.sqrt (∑ j, ‖old j‖ ^ 2) := by
  intro X Y J u
  let U := departedFlight G.E l age g e
  have hU : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa only [one_mul] using departedFlight_le G.E l age g e v
  have hY (j : Fin P.orient) : finiteCount x Nnew ((U.comp Y) (ket j)) := by
    by_cases hi : i = 0
    · change finiteCount x Nnew (U (Y (ket j)))
      simp only [Y, ite_eq_left hi, ContinuousLinearMap.comp_apply]
      exact finiteCount_controlledRotation P.axes hg e (finiteCount_free
        (finiteCount_exit G.E l (href j)) (c.length * age))
    · simp only [Y, ite_eq_right hi, ContinuousLinearMap.comp_zero, zero_apply]
      exact (finiteCount_iff _ _).mpr (fun n _ => QG.Scalar.Fields.wave_zero (sectors x) n)
  have hdiff : U.comp X - U.comp Y = U.comp (X - Y) := by ext v; simp
  have hdiffNorm : ‖U.comp X - U.comp Y‖ ≤ ‖X - Y‖ := by
    rw [hdiff]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU)
  have hx (j : Fin P.orient) : (U.comp X) (ket j) = P.axes.rotate g e
      (QG.Canonical.BH.IdleLaw.moving P G.E (.departed i l) age none (QG.Canonical.BH.IdleLaw.seed G g e j)) := by
    simp only [X, ContinuousLinearMap.comp_apply, lastSectorMap_apply]
    rfl
  have h := coherentPair_cutoff_le x B.H s (strongOrientationIso P G g e hg) old (U.comp X) (U.comp Y)
    hcap hold hY
  simp only [hx] at h
  exact h.trans (mul_le_mul_of_nonneg_right hdiffNorm (Real.sqrt_nonneg _))

end QG.Scalar.Evaporation.ClockJoinCoherentWindow
