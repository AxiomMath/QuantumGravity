import QG.Scalar.Dynamics.Einstein.Rotations.MiddleCutFloors
import QG.Scalar.Dynamics.Radiation.Profiles.BroadRemainder

/-! The unmasked zero-ray remainder vanishes on the two middle cuts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical.RadialDelay Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice occupation_spec profile ramp)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- On the two middle input cuts, each installed zero-ray shell agrees
with its pure extension after applying the same number projection. -/
theorem middle_remainder_zero {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ}
    {W : Windows} {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (P : BroadPureExtension cube Z.window) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (b : Bool) (k : ℕ) (v : completedHilbert.E),
      boundedEnergy (base c) (l^2) v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
        (Iio (C/(1+(W.stage (l^5) : ℝ)))) v = v →
      broadRemainder Y P 0 0 b false k v = 0 := by
  have hOne (i n : ℕ) (hn : (n : ℝ) < idealColourCutCount Z.window i) : Z.window.F i n = 1 := by
    have hn' : n < idealColourCutCount Z.window i := Nat.cast_lt.mp hn
    have hm := (Nat.zero_le n).trans_lt hn'
    rw [Z.scheduled.value]
    exact (occupation_spec c hm n).2.1 hn'.le
  filter_upwards [middle_shell_agrees cube (ramp c) (profile c) Z.window completedSectors
    Z.scheduled C hOne] with l hAgree b k v hv hSq
  let D := l^2 + 2*Z.window.C₁
  have hD : 0 ≤ D := by
    dsimp only [D]
    linarith only [sq_nonneg l, Z.window.energy, c.quantum]
  let M : Op completedHilbert := (base c).F.number.P (Iic (k : ℝ))
  have hEnergy : boundedEnergy (base c) (l^2) (M v) :=
    (DFunLike.congr_fun (number_energy_commute (base c) k (l^2)).eq.symm v).trans (congrArg M hv)
  let s := C/(1+(W.stage (l^5) : ℝ))
  let Q := ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iio s)
  have hSqInput : Q (M v) = M v := by
    have hComm := wickVertexDyadic_observable_event_comp completedSectors
      (relativeEntry_countSquareEnergy c.hbar) ShellObservable.number
      (measurableSet_Iio (a := s)) (measurableSet_Iic (a := (k : ℝ)))
    exact (DFunLike.congr_fun hComm v).trans (congrArg M hSq)
  have hShell (i : ℕ) : Z.window.datedShell completedSectors (Y.U D) i (M v) =
      broadReference cube Z.window hD i (M v) :=
    hAgree D i (Y.U D i) (broadReferenceRow cube Z.window hD i)
      (Y.windows D hD i) (broad_reference_row cube Z.window hD i) (M v) hEnergy hSqInput
  let g (i : ℕ) := if broadExtremeKeep Z.window.d b 0 0 i then P.V k i else 0
  have hG : Summable g := P.keep k _
  have hUnmasked := broad_unmasked_sum Y hD (show l^2+2*Z.window.C₁ ≤ D from le_rfl) b 0 k v hv
  have hSum := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hG.hasSum
  change Y.A false b k 0 v - (∑' i, g i) v = 0
  apply sub_eq_zero.mpr
  refine hUnmasked.unique (hSum.congr_fun fun i => ?_)
  by_cases hi : newtonRawKeep Z.window.d b 0 i
  · have hKeep : broadExtremeKeep Z.window.d b 0 0 i :=
      ⟨hi, zero_lt_one.trans_le (idealColourCut_radius_one Z.window i)⟩
    simp only [g, ite_eq_left hi, ite_eq_left hKeep, ContinuousLinearMap.apply_apply]
    exact (hShell i).trans
      (broad_pure_caps cube Z.window P.V P.action hD (sq_nonneg l) le_rfl k i v hv).symm
  · have hKeep : ¬broadExtremeKeep Z.window.d b 0 0 i := fun h => hi h.1
    simp only [g, ite_eq_right hi, ite_eq_right hKeep, ContinuousLinearMap.apply_apply, zero_apply]

end QG.Scalar.Dynamics.Einstein
