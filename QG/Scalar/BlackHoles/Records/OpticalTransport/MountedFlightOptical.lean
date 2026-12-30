import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportEquation

/-! Ordinary occupied columns for the literal armed optical control. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private opticalPhase from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private opticalPhase_adjoint_apply from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportEquation
open private placed_diff from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightOccupationError

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t}

/-- The exact causal optical phase transports the ordinary radial
residual with norm preserved. -/
theorem opticalMovingFrame_residual_norm (B : Belt x H L δ) (hR : 0 < R)
    {v : ℝ → (Dits L.light.n).E} {e : (Dits L.light.n).E} {q : ℝ}
    (hv : HasDerivAt v ((-Complex.I) • L.light.H (v q) + e) q) :
    let u := fun s => opticalPhase L (L.m s) (v s)
    ∃ r, HasDerivAt u ((-Complex.I) • ((L.light.H + B.generator q) (u q)) + r) q ∧ ‖r‖ = ‖e‖ := by
  let V := opticalPhase L (L.m q)
  refine ⟨V e, opticalMovingFrame_hasDerivAt B hR hv, ?_⟩
  have hin : ⟪V e,V e⟫_ℂ = ⟪e,e⟫_ℂ := by
    rw [← V.adjoint_inner_right, opticalPhase_adjoint_apply L (L.m q)]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
  have hs : ‖V e‖ ^ 2 = ‖e‖ ^ 2 := by exact_mod_cast hin
  nlinarith only [hs, norm_nonneg (V e), norm_nonneg e]

/-- Transfer the exact capped belt action to an ordinary occupied field
column on the same armed stock and rotor. The scalar shift acts exactly
on both sides, so only the nonscalar compact input and output defects
are charged. -/
theorem armedBeltGenerator_ordinary_error (B : Belt x H L δ) (Z : PortBank T)
    (scalar : ℝ) (ramp : ℝ → ℝ) (q : ℝ)
    (b : Bool) (r : PortOccupations t) (z : Z.spectators.E) (y : E.frame.body.E)
    (n : BeltIndex L → ℕ) (v₀ : B.frame.rem.E) (v w : x.H.E)
    (hn : (∑ i, n i) ≤ guard d R) :
    let stock := Z.sector true b r z
    let cost := scalar * (guard d R : ℝ) * bandwidth R
    let U := fun u => placed E u stock y
    ‖armedBeltGenerator B Z scalar ramp q (U v) - ramp q • U (w + cost • v)‖ ≤
      ‖ramp q‖ * (((guard d R : ℝ) * ‖B.generator q‖) * ‖v - B.frame.V n v₀‖ +
        ‖lifted B.frame (B.entry q) n v₀ - w‖) * (‖z‖ * ‖y‖) := by
  dsimp only
  let stock := Z.sector true b r z
  let cost := scalar * (guard d R : ℝ) * bandwidth R
  let S := cappedBeltGenerator B q
  let z₀ := B.frame.V n v₀
  have hS : S z₀ = lifted B.frame (B.entry q) n v₀ := by
    simpa only [S, z₀, hn, ite_true] using cappedBeltGenerator_apply B q n v₀
  have h := armedOpticalLift_apply Z S cost (ramp q) true b r z y v
  change armedBeltGenerator B Z scalar ramp q (placed E v stock y) =
    ramp q • placed E (S v + cost • v) stock y at h
  rw [h, ← smul_sub, norm_smul, placed_diff, LinearIsometry.norm_map]
  have he : S v + cost • v - (w + cost • v) = S (v - z₀) + (S z₀ - w) := by
    rw [map_sub]
    abel
  rw [he, hS]
  calc
    _ ≤ ‖ramp q‖ * ((‖S (v - z₀)‖ + ‖lifted B.frame (B.entry q) n v₀ - w‖) * (‖z‖ * ‖y‖)) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖ramp q‖ * (((guard d R : ℝ) * ‖B.generator q‖ * ‖v - z₀‖ +
        ‖lifted B.frame (B.entry q) n v₀ - w‖) * (‖z‖ * ‖y‖)) := by
      gcongr
      exact ((S.le_opNorm _)).trans (mul_le_mul_of_nonneg_right (cappedBeltGenerator_norm_le B q) (norm_nonneg _))
    _ = _ := by ring

end QG.Scalar.Records
