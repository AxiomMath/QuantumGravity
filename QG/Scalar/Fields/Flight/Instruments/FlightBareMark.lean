import QG.Scalar.Measurements.Stations.Pulses.StationPredictionWriterStock
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle
import QG.Canonical.WriterAdmission
import QG.Witness.MatrixEntries

/-! The marked writer reading on the original vacuum and encoded message columns. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Stations QG.Scalar.Measurements.Stations
open Recognition Witness
open private sameProduct from QG.Canonical.WriterAdmission

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_bare_mark {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {l C : ℝ} {A : Slots P k} {E : Code k C₅}
    {θ : P.box} (W : Writer w S P A E θ l C) (t : ℝ)
    (X : Op x.H) (v u : k.Message.E) :
    let J := W.lab.split
    let E₀ := stationPrefixIdleLift J (entrance w (P.z θ.val) l)
    let V := (E₀.trans (W.U (l*(3*W.σ)))).trans (W.lab.free (l*(t-3*W.σ)))
    ⟪v,W.readAt t (J.left.pull X) u⟫_ℂ =
      ⟪J.pair x.o (W.encoded v),pullOp V (J.left.pull X) (J.pair x.o (W.encoded u))⟫_ℂ := by
  intro J E₀ V
  let o := entrance w (P.z θ.val) l x.o
  let B : Between k.Message W.lab.H :=
    (pairWith (Records.swapLegs J) o).comp W.encoded.toContinuousLinearMap
  have hStart (T : Op W.lab.H) : W.start T = sandwich B T := by
    apply operatorDiag
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rw [normalizedEntry a ha, normalizedEntry a ha]
      congr 1
      let r := NormedSpace.normalize a
      have hr : ‖r‖ = 1 := NormedSpace.norm_normalize ha
      have ho : ‖o‖ = 1 :=
        ((entrance w (P.z θ.val) l).norm_map x.o).trans (QG.Cutoffs.vacuumNorm x.D)
      have hp : ‖J.pair o (W.encoded r)‖ = 1 := by
        rw [pairNorm, W.encoded.norm_map, ho, hr, mul_one]
      let ρ : State k.Message := Density.pure r hr
      let τ : State W.lab.H := Density.pure (J.pair o (W.encoded r)) hp
      obtain ⟨σ, hσ⟩ := channelState (Canonical.WriterAdmission.startChannel W) ρ
      have hs : SameState σ τ := sameProduct J fun F G => by
        rw [← hσ, Canonical.WriterAdmission.startPull]
        change ρ.read (W.start (W.lab.split.left.pull F * W.lab.split.right.pull G)) =
          τ.read (J.left.pull F * J.right.pull G)
        rw [W.initial.2.2, readScale, W.prepared F, W.encodedPull]
        change ev o F * (Density.pure r hr).read (sandwich W.encoded.toContinuousLinearMap G) =
          (Density.pure (J.pair o (W.encoded r)) hp).read (J.left.pull F * J.right.pull G)
        rw [pureRead, sandwichEntry, pureRead, mul_apply_eq_comp, J.second, J.first, J.inner]
        rfl
      change ρ.read (W.start T) = ρ.read (sandwich B T)
      rw [← Canonical.WriterAdmission.startPull W T, hσ T, hs T]
      change (Density.pure (J.pair o (W.encoded r)) hp).read T =
        (Density.pure r hr).read (sandwich B T)
      rw [pureRead, pureRead, sandwichEntry]
      rfl
  have hLift (a : k.Message.E) : E₀ (J.pair x.o (W.encoded a)) = B a := by
    change unitaryOp (stationPrefixIdleLift J (entrance w (P.z θ.val) l))
      (J.pair x.o (W.encoded a)) = J.pair o (W.encoded a)
    rw [stationPrefixIdleLift_op, J.first]
    rfl
  have hPull (U : Unitary W.lab.H W.lab.H) (T : Op W.lab.H) (a d : W.lab.H.E) :
      ⟪a,pullOp U T d⟫_ℂ = ⟪U a,T (U d)⟫_ℂ := by
    rw [← rotationPull, rotationInner]
  change ⟪v,W.start (pullOp (W.U (3*l*W.σ))
    (pullOp (W.lab.free (l*(t-3*W.σ))) (J.left.pull X))) u⟫_ℂ = _
  rw [show 3*l*W.σ = l*(3*W.σ) by ring, hStart, sandwichEntry, hPull, hPull, hPull V]
  simp only [V, LinearIsometryEquiv.trans_apply, hLift]

end QG.Scalar.Fields
