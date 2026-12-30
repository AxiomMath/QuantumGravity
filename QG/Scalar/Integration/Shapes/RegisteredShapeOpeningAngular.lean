import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningComponent
import QG.Scalar.Integration.Shapes.RegisteredShapePrecutAction
import QG.Scalar.Integration.Shapes.RegisteredShapeSectionAction

/-! Angular action on the original opening components before free flight. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.ScalarModel.BH.IdleLaw (key)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open RegisteredEmission.ShapeGrid (sectionOld_action precut_mixed)
open private recoilTurn recoilTurn_preserving from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : Schedule}
  (P : LineFlights x s) (t : IdleLaw.Setting)
  (U : Unitary x.H x.H) (σ : Front.Fine → Front.Fine) (L : Space3 ≃ₗᵢ[ℝ] Space3)

local notation "R" => residual x
local notation "G" => (QG.Scalar.Binding.OccupiedEnlargement.travel x t.1).regroup

private theorem openingFibre_action
    (pair : ∀ y z, U ((R).pair y z) = (R).pair (U y) (U z))
    (regroup : ∀ z, G (U z) = U (G z))
    (l : Front.Fine) (q : Four) (key_preserve : key (σ l).1 = key l.1)
    (right : key l.1 = t → ∀ z : x.H.E,
      P.openingRight t.1 (σ l) (U z) = U (P.openingRight t.1 l z))
    (v : x.H.E) :
    lineFibre x R G (P.openingGuard t) (σ l,q) (U v) =
      U (lineFibre x R G (P.openingGuard t) (l,recoilTurn L q) v) := by
  have hGuard (z : x.H.E) :
      P.openingGuard t (σ l,q) (U z) = U (P.openingGuard t (l,recoilTurn L q) z) := by
    by_cases hl : key l.1 = t
    · have hσ := key_preserve.trans hl
      simpa only [openingGuard, ite_eq_left hl, ite_eq_left hσ] using right hl z
    · have hσ : key (σ l).1 ≠ t := fun he => hl (key_preserve.symm.trans he)
      simp only [openingGuard, ite_eq_right hl, ite_eq_right hσ, zero_apply, map_zero]
  let A := (lineFibre x R G (P.openingGuard t) (σ l,q)).comp (unitaryOp U)
  let B := (unitaryOp U).comp (lineFibre x R G (P.openingGuard t) (l,recoilTurn L q))
  have hAB : A = B := by
    apply onTotal (QG.Witness.pairTotal R)
    rintro ⟨y,z⟩
    change G ((R).right.pull (P.openingGuard t (σ l,q)) (U ((R).pair y z))) =
      U (G ((R).right.pull (P.openingGuard t (l,recoilTurn L q)) ((R).pair y z)))
    rw [pair, (R).second, (R).second, hGuard, ← pair, regroup]
  exact DFunLike.congr_fun hAB v

variable {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ]

local notation "release" => μ.prod (volume : Measure Four)

omit [IsSeparable μ] in
private theorem openingColumn_action_sections (h : P.openingMeasurable t μ)
    (preserve : MeasurePreserving σ μ μ) (invol : Function.Involutive σ)
    (pair : ∀ y z, U ((R).pair y z) = (R).pair (U y) (U z))
    (key_preserve : ∀ l, key (σ l).1 = key l.1)
    (regroup : ∀ z, G (U z) = U (G z))
    (right : ∀ᵐ l ∂μ, key l.1 = t → ∀ z : x.H.E,
      P.openingRight t.1 (σ l) (U z) = U (P.openingRight t.1 l z))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p = U (u (σ p.1,recoilTurn L p.2))) :
    ∀ᵐ q : Four ∂volume, ∀ᵐ l ∂μ, P.openingColumn t μ R G h v (σ l,q) =
      U (P.openingColumn t μ R G h u (l,recoilTurn L q)) := by
  let C := P.openingColumn t μ R G h
  let ν : Measure Four := volume
  have hLabel := (preserve.prod (MeasurePreserving.id ν)).quasiMeasurePreserving
  have hTurn := ((MeasurePreserving.id μ).prod (recoilTurn_preserving L)).quasiMeasurePreserving
  have hRight := (Measure.quasiMeasurePreserving_fst (ν := ν)).ae right
  have hJoint : ∀ᵐ p ∂release, C v (σ p.1,p.2) = U (C u (p.1,recoilTurn L p.2)) := by
    filter_upwards [hLabel.ae (P.openingColumn_ae t μ R G h v),
      hTurn.ae (P.openingColumn_ae t μ R G h u), hRight, hLabel.ae action] with p hv hu hr ha
    change C v (σ p.1,p.2) =
      lineFibre x R G (P.openingGuard t) (σ p.1,p.2) (v (σ p.1,p.2)) at hv
    change C u (p.1,recoilTurn L p.2) =
      lineFibre x R G (P.openingGuard t) (p.1,recoilTurn L p.2) (u (p.1,recoilTurn L p.2)) at hu
    change v (σ p.1,p.2) = U (u (σ (σ p.1),recoilTurn L p.2)) at ha
    rw [invol p.1] at ha
    rw [hv, hu, ha]
    exact openingFibre_action P t U σ L pair regroup p.1 p.2 (key_preserve p.1) hr _
  have hSwap := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
  exact Measure.ae_ae_of_ae_prod (hSwap.ae hJoint)

/-- The guarded right action, ordered label read, and opening precut
carry the conjugate orientation matrix on the original recoil measure. -/
theorem openingComponent_action (h : P.openingMeasurable t μ)
    {n : ℕ} (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    (D : Unitary (Dits n) (Dits n))
    (preserve : MeasurePreserving σ μ μ) (invol : Function.Involutive σ)
    (pair : ∀ y z, U ((R).pair y z) = (R).pair (U y) (U z))
    (kets : ∀ i, ∀ᵐ l ∂μ, rows (D (ket i)) (σ l) = U (rows (ket i) l))
    (key_preserve : ∀ l, key (σ l).1 = key l.1)
    (regroup : ∀ z, G (U z) = U (G z))
    (right : ∀ᵐ l ∂μ, key l.1 = t → ∀ z : x.H.E,
      P.openingRight t.1 (σ l) (U z) = U (P.openingRight t.1 l z))
    (fibre : Commute (P.openingPrecut t).fibre (unitaryOp U))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p = U (u (σ p.1,recoilTurn L p.2))) :
    ∀ᵐ q : Four ∂volume, ∀ j, P.openingComponent t h rows j v q =
      ∑ i, conj ⟪ket i, D.symm (ket j)⟫_ℂ • U (P.openingComponent t h rows i u (recoilTurn L q)) := by
  let C := P.openingColumn t μ R G h
  have hColumn := openingColumn_action_sections P t U σ L h preserve invol pair key_preserve
    regroup right u v action
  have hOld := sectionOld_action R rows U D σ L preserve invol pair kets (C u) (C v) hColumn
  refine ae_all_iff.mpr fun j => ?_
  have hCut := precut_mixed (P.openingPrecut t) (unitaryOp U) L fibre
    (fun i => conj ⟪ket i, D.symm (ket j)⟫_ℂ)
    (fun i => P.openingOld t h rows i u) (P.openingOld t h rows j v)
    (hOld.mono fun q hq => hq j)
  simpa only [openingComponent, ContinuousLinearMap.comp_apply, openingCut_apply, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using hCut

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
