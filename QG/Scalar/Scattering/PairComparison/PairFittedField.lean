import QG.Scalar.Scattering.PairComparison.PairLowerData
import QG.Scalar.Scattering.PairComparison.PairUpperInstallation
import QG.Scalar.Scattering.PairComparison.PairRadialEnds
import QG.Scalar.Scattering.AnnularFrames.FieldAfterFit
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialThreshold

/-! Transport of the fitted field output through the actual pair factors. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical RadialDelay UpperClock LogMass
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {M : Canonical.RadialDelay.UpperMesh} {d : Design c M} {V : CellReserve.Data x M ϑ} {f : Factors x}

private theorem PairLowerData.fieldFittedTail (Y : PairLowerData p A ϑ (c.mass * M.B))
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) (U : UpperClock.Data d V) (out : Bool) :
    FieldAction out (fieldFittedTarget V) (fieldFittedTarget V)
      (unitaryOp ((((Y.shift.run 1).trans (Y.insert.run 1)).trans U.frame.swap).trans
        (U.insert.run 1))) := by
  intro u hu
  change FieldFitted V u at hu
  induction hu with
  | split hu =>
    have hShift := ((Y.shiftBounds 1).2.2.2 out).1
    have hInsert := ((Y.insertBounds 1).2.2.2 out).1
    exact fieldFamilies_to_fitted V ((fieldPairUpperInsertion g hA U out 1).close
      ((fieldFrame_swap U.frame out).close (hInsert.close (hShift _ hu))))
  | @radial j T u hT hu =>
    have hShift (v : x.H.E) : Y.shift.run 1 (T v) = T v := by
      simpa only [hT.cell] using (Y.cell j (T v)).1
    have hInsert (v : x.H.E) : Y.insert.run 1 (T v) = T v := by
      simpa only [hT.cell] using (Y.cell j (T v)).2
    have hUpper (v : x.H.E) : U.insert.run 1 (T v) = T v := by
      have h := DFunLike.congr_fun (protectedSpace_reserve V U.frame j) (T v)
      rw [mul_apply_eq_comp, hT.fixed] at h
      simpa only [h] using U.fixed j (T v)
    have hLimit := ((U.insert.run 1).continuous.tendsto 0).comp (hT.swap U.frame hu)
    rw [map_zero] at hLimit
    apply fieldClose_of_sub (fieldClose_base out (P := fieldFittedTarget V) (FieldFitted.radial hT hu))
    refine (hLimit.mono_left (times_le_cocompact out)).congr fun t => ?_
    change U.insert.run 1 (U.frame.swap (T (u t)) - T (u t)) =
      U.insert.run 1 (U.frame.swap (Y.insert.run 1 (Y.shift.run 1 (T (u t))))) - T (u t)
    rw [map_sub, hUpper, hShift, hInsert]
  | add _ _ ih ik =>
    simp only [Pi.add_apply, map_add]
    exact (fieldClose out (fieldFittedTarget V)).add_mem ih ik

/-- Fitted pair outputs remain approximable after the outer regular
factor and all six factors of the registered radial comparison. -/
theorem PairLowerData.fieldOuter (Y : PairLowerData p A ϑ (c.mass * M.B))
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) (U : UpperClock.Data d V)
    (hf : f.radial = pairRadialProduct p A Y.shift Y.insert U) (Q : Unitary x.H x.H)
    (hQ : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp Q))
    (hfit : FittedFieldAction U.fit)
    (n : ℕ) (hn : 2 ≤ n) (out : Bool) (u : ℝ → x.H.E) (hu : FieldExcess x n u) :
    FieldApproximation x (FieldOutput x ϑ) out
      (fun t => Scattering.fieldOuter x f Q t (u t)) := by
  unfold Scattering.fieldOuter
  rw [hf]
  apply fieldFittedOutput (V := V)
  exact (Y.fieldFittedTail g hA U out).close ((hfit out).close
    ((fieldBeforeFit p A d ϑ out).close (hQ out u (hu.families hn))))

end QG.Scalar.Scattering
