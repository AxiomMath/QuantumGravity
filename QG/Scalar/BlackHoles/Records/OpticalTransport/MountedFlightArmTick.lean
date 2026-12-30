import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightClockPath
import QG.Scalar.BlackHoles.Records.OpticalTransport.PlacedArmingCommutation

/-! Keep the physical clock momentum when testing the actual armed or
blank stock and the full registered guide. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

variable {K : Hilbert}

/-- A fixed kit operation preserves the whole periodic clock derivative.
This applies to bounded read tests and to the extended exact gates. -/
def PeriodicClockColumn.map {T : ℝ} {φ p : (ClockL2 K).E}
    (A : PeriodicClockColumn T φ p) (L : Op K) :
    PeriodicClockColumn T (L.compLp φ) (L.compLp p) where
  value := fun q => L (A.value q)
  deriv := fun q => L (A.deriv q)
  representsValue := by
    filter_upwards [(L.coeFn_compLp' φ).filter_mono (ae_mono Measure.restrict_le_self),
      A.representsValue] with q hL hq
    rw [hL, hq]
  representsMomentum := by
    filter_upwards [(L.coeFn_compLp' p).filter_mono (ae_mono Measure.restrict_le_self),
      A.representsMomentum] with q hL hq
    rw [hL, hq, map_smul]
  dates := A.dates
  pieces := A.pieces
  start := A.start
  endDate := A.endDate
  continuous := L.continuous.comp A.continuous
  closes := congrArg L A.closes
  equation := fun k hk q hq =>
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q (A.equation k hk q hq)
  integrable := fun k hk => intervalIntegrable_iff.mpr (L.integrable_comp (A.integrable k hk).def')

section Engine

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- Compress a fixed bounded kit operation through the actual Fourier
coordinate. The finite clock projection acts on the other tensor factor. -/
theorem fourierAdjoint_kit_map (Y : Engine E) (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    (L : Op E.kit.H) (φ : (ClockL2 E.kit.H).E) :
    U.toContinuousLinearMap.adjoint (L.compLp φ) =
      Y.parts.left.pull L (U.toContinuousLinearMap.adjoint φ) := by
  apply eqByTotal (pairTotal Y.parts)
  rintro ⟨v, a⟩
  change ⟪Y.parts.pair v a, U.toContinuousLinearMap.adjoint (L.compLp φ)⟫_ℂ =
    ⟪Y.parts.pair v a, Y.parts.left.pull L (U.toContinuousLinearMap.adjoint φ)⟫_ℂ
  have hL : (Y.parts.left.pull L.adjoint).adjoint = Y.parts.left.pull L := by
    rw [← pullAdjoint Y.parts.left.toOperation, ContinuousLinearMap.adjoint_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right, ← hL, ContinuousLinearMap.adjoint_inner_right,
    Y.parts.first, ContinuousLinearMap.adjoint_inner_right]
  change ⟪U (Y.parts.pair v a), L.compLp φ⟫_ℂ = ⟪U (Y.parts.pair (L.adjoint v) a), φ⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU a v, hU a (L.adjoint v), L.coeFn_compLp' φ] with q hv hw hL
  rw [hv, hw, hL, ← L.adjoint.map_smul,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint]

/-- The tick identity transports through a fixed operation on the actual kit,
with the same clock and no graph-domain restriction on the test itself. -/
theorem PeriodicClockColumn.project_tick_kit_map (Y : Engine E)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : ∀ a v, (U (Y.parts.pair v a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • v)
    {φ p : (ClockL2 E.kit.H).E} (A : PeriodicClockColumn Y.dial.T φ p)
    (L : Op E.kit.H) :
    Y.parts.left.pull L (U.toContinuousLinearMap.adjoint p) =
      clockTick Y (Y.parts.left.pull L (U.toContinuousLinearMap.adjoint φ)) := by
  simpa only [fourierAdjoint_kit_map Y U hU] using (A.map L).project_tick Y U hU

end Engine

section Run

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ}
variable {w : ScalarModel.Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F} {i : Bool} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Applying the actual arm or blank test and the whole registered guide
test in either order preserves the exact tick on each ordinary column. -/
theorem PeriodicClockColumn.project_tick_installed_armed_guide (V : Run Q r)
    (U : Iso V.engine.H (ClockL2 Q.base.kit.H))
    (hU : ∀ a v, (U (V.engine.parts.pair v a) : ℝ → Q.base.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso V.engine.dial (V.engine.dial.T / 2) 0 a q • v)
    {φ p : (ClockL2 Q.base.kit.H).E} (A : PeriodicClockColumn V.engine.dial.T φ p)
    (u : Q.timing.Port) (armed : Bool) :
    let S := if armed then V.commands.armed else 1 - V.commands.armed
    let G := kitGuideCeiling V u
    V.engine.parts.left.pull (G * S) (U.toContinuousLinearMap.adjoint p) =
      clockTick V.engine (V.engine.parts.left.pull (S * G) (U.toContinuousLinearMap.adjoint φ)) := by
  dsimp only
  let S := if armed then V.commands.armed else 1 - V.commands.armed
  let G := kitGuideCeiling V u
  have h : Commute S G := by
    have h := installedArmed_commute_guideCeiling V u
    cases armed
    · change Commute (1 - V.commands.armed) G
      exact (Commute.one_left G).sub_left h
    · exact h
  change V.engine.parts.left.pull (G * S) (U.toContinuousLinearMap.adjoint p) =
    clockTick V.engine (V.engine.parts.left.pull (S * G) (U.toContinuousLinearMap.adjoint φ))
  rw [← h.eq]
  exact A.project_tick_kit_map V.engine U hU (S * G)

end Run

end QG.Scalar.Records
