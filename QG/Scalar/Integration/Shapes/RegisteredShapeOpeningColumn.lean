import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningRight
import QG.Scalar.Integration.ClockLines.RegisteredLineOptics

/-! The guarded opening action on the full label and spacetime carrier. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (key)
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open private lineFibre_apply_measurable from QG.Scalar.Integration.ClockLines.RegisteredLineOptics

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule}
    (P : LineFlights x s) (t : QG.ScalarModel.BH.IdleLaw.Setting)

/-- Restrict the original right optical action to the chosen release key. -/
def openingGuard (p : ReleaseIndex) : Op x.H :=
  if key p.1.1 = t then P.openingRight t.1 p.1 else 0

private theorem openingGuard_contract (p : ReleaseIndex) (z : x.H.E) :
    ‖P.openingGuard t p z‖ ≤ ‖z‖ := by
  unfold openingGuard
  split
  · exact P.openingRight_contract t.1 p.1 z
  · simp only [zero_apply, norm_zero, norm_nonneg]

variable (μ : Measure Front.Fine)

local notation "ν" => μ.prod (volume : Measure Four)

/-- Measurability of the guarded right action tested on each fixed vector. -/
def openingMeasurable : Prop :=
  ∀ z : x.H.E, AEStronglyMeasurable (fun p => P.openingGuard t p z) ν

variable (R : Split x.H x.H x.H) (G : Iso x.H x.H)
    (h : P.openingMeasurable t μ)

include h in
private theorem openingValue_memLp (u : Lp x.H.E 2 ν) :
    MemLp (fun p => lineFibre x R G (P.openingGuard t) p (u p)) 2 ν :=
  (Lp.memLp u).of_le
    (lineFibre_apply_measurable x R G (P.openingGuard t) μ
      (P.openingGuard_contract t) h (Lp.stronglyMeasurable u))
    (Eventually.of_forall fun p =>
      lineFibre_norm_le x R G (P.openingGuard t) (P.openingGuard_contract t) p (u p))

private def openingValue (u : Lp x.H.E 2 ν) : Lp x.H.E 2 ν :=
  (openingValue_memLp P t μ R G h u).toLp _

private theorem openingValue_ae (u : Lp x.H.E 2 ν) :
    ⇑(openingValue P t μ R G h u) =ᵐ[ν] fun p => lineFibre x R G (P.openingGuard t) p (u p) :=
  (openingValue_memLp P t μ R G h u).coeFn_toLp

private theorem openingValue_norm_le (u : Lp x.H.E 2 ν) :
    ‖openingValue P t μ R G h u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le ((openingValue_ae P t μ R G h u).mono fun p hp => by
    rw [hp]
    exact lineFibre_norm_le x R G (P.openingGuard t) (P.openingGuard_contract t) p (u p))

/-- Apply the guarded opening on the right leg and regroup the result in \(L^2\). -/
def openingColumn : Lp x.H.E 2 ν →L[ℂ] Lp x.H.E 2 ν :=
  let V := openingValue P t μ R G h
  let hV := openingValue_ae P t μ R G h
  LinearMap.mkContinuous
    { toFun := V
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [hV (u + v), hV u, hV v, Lp.coeFn_add u v, Lp.coeFn_add (V u) (V v)]
          with p hsum hu hv hadd hVadd
        rw [hsum, hVadd, hadd, Pi.add_apply, Pi.add_apply, map_add, hu, hv]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [hV (a • u), hV u, Lp.coeFn_smul a u, Lp.coeFn_smul a (V u)]
          with p hsmul hu harg hVsmul
        rw [RingHom.id_apply, hsmul, hVsmul, harg, Pi.smul_apply, Pi.smul_apply, map_smul, hu] }
    1 fun u => by
      change ‖V u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact openingValue_norm_le P t μ R G h u

/-- The bounded opening column has its literal regrouped fibre almost everywhere. -/
theorem openingColumn_ae (u : Lp x.H.E 2 ν) :
    ⇑(P.openingColumn t μ R G h u) =ᵐ[ν] fun p => lineFibre x R G (P.openingGuard t) p (u p) :=
  openingValue_ae P t μ R G h u

theorem openingColumn_contract (u : Lp x.H.E 2 ν) :
    ‖P.openingColumn t μ R G h u‖ ≤ ‖u‖ :=
  openingValue_norm_le P t μ R G h u

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
