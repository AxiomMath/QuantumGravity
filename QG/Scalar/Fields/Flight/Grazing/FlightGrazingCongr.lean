import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotColumnGauge
import QG.Scalar.Laboratory.Controls.LabOccupationGate
import QG.Canonical.PilotSettings

/-! Returned grazing cuts are determined by the returned frame and the cap. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.StationFlags
open QG.Scalar.Laboratory (labColumnTotal)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotColumns_of_stone)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Matching the returned Weyl lines identifies both number cuts and the
compressed linear quadrature on the whole carrier. -/
theorem flight_grazing_congr {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {T T' : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U V : Unitary x.H x.H}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hV : ∀ j (t : ℝ) v, w.W (t • axis T' j) (V v) = V (x.F.D (t • g j) v))
    {P P' A A' : Op x.H} {K : ℝ} {u : ι → Bool → ℝ}
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    (hP' : ∀ a z, P' (T'.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T'.V a z else 0)
    (hA : Canonical.PilotSettings.linearCut T u K P A)
    (hA' : Canonical.PilotSettings.linearCut T' u K P' A') :
    pullOp U A = pullOp V A' := by
  let J := U.symm.trans V
  have hJ (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
      w.W (t • axis T' j) (J v) = J (w.W (t • axis T j) v) := by
    change w.W (t • axis T' j) (V (U.symm v)) = V (U.symm (w.W (t • axis T j) v))
    have he := hU j t (U.symm v)
    rw [U.apply_symm_apply] at he
    rw [hV, he, U.symm_apply_apply]
  obtain ⟨I, hI⟩ := pilotColumns_of_stone T T'.toColumns J
    (fun i => w.Φ (T'.q i)) (fun i => w.Φ (T'.p i))
    (fun i => stone_law (w.physical _ (T.skew.1 i).1) (w.physical _ (T'.skew.1 i).1) J
      (fun t v => by simpa [Canonical.StationFlags.axis] using hJ (i, false) t v))
    (fun i => stone_law (w.physical _ (T.skew.1 i).2) (w.physical _ (T'.skew.1 i).2) J
      (fun t v => by simpa [Canonical.StationFlags.axis] using hJ (i, true) t v))
    T'.numbers
  have hCut : unitaryOp J * P = P' * unitaryOp J := by
    apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨a, z⟩
    change J (P (T.V a z)) = P' (J (T.V a z))
    rw [hP a z, hI a z, hP' a (I z)]
    split
    · exact hI a z
    · exact map_zero J
  have hLadder (a : ι → ℕ) (z : T.rem.E) :
      J (Canonical.PilotSettings.ladder T u a z) =
        Canonical.PilotSettings.ladder T' u a (I z) := by
    simp only [Canonical.PilotSettings.ladder, map_sum, map_add, map_sub,
      ← Complex.coe_smul, map_smul, hI]
  have hTransport : unitaryOp J * A = A' * unitaryOp J := by
    apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨a, z⟩
    change J (A (T.V a z)) = A' (J (T.V a z))
    rw [hA a z, hI a z, hA' a (I z)]
    split
    · have hp := DFunLike.congr_fun hCut (Canonical.PilotSettings.ladder T u a z)
      change J (P (Canonical.PilotSettings.ladder T u a z)) =
        P' (J (Canonical.PilotSettings.ladder T u a z)) at hp
      rw [hp, hLadder]
    · exact map_zero J
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (A (U v)) = V.symm (A' (V v))
  apply V.injective
  rw [V.apply_symm_apply]
  change J (A (U v)) = A' (V v)
  have he := DFunLike.congr_fun hTransport (U v)
  change J (A (U v)) = A' (V (U.symm (U v))) at he
  rw [U.symm_apply_apply] at he
  exact he

end QG.Scalar.Fields
