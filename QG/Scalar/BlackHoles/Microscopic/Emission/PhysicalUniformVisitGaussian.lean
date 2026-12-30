import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitAsymptotic

/-! Uniform Gaussian comparison at the original visits of a fixed compact stage. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit TerminalWalkCalibration
open MainMassReference MainMassFlight PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- A comparison for the literal rounded visit, with the center and
variance computed on that visit's fitted flight. -/
structure FittedGaussianVisit (S : CompactDesign) (P : Opening B s) (R u y : ℝ)
    (domain : StationaryDomain P.d) (ε : ℝ) where
  initial_mem : P.initial ∈ stationaryUsed P.d
  mass_pos : 0 < s.2.1
  length_pos : 0 < length₂ s
  lower_pos : 0 < P.d.x₀ + S.margin
  flight : RateBand (mainMassRate P.d F) (P.d.x₀ + S.margin)
    (IdleLaw.mass s P.initial / s.2.1)
  comparison :
    let W := visitCut P R u y (visitCenter P flight (stepAt P R u y))
      domain initial_mem mass_pos length_pos lower_pos flight
    GaussianComparison W.law (Real.toNNReal W.variance) ε

/-- Read the same cut that supplies the comparison. -/
def FittedGaussianVisit.cut {S : CompactDesign} {P : Opening B s} {R u y : ℝ}
    {domain : StationaryDomain P.d} {ε : ℝ} (V : FittedGaussianVisit S P R u y domain ε) : Cut F :=
  visitCut P R u y (visitCenter P V.flight (stepAt P R u y))
    domain V.initial_mem V.mass_pos V.length_pos V.lower_pos V.flight

/-- One mass threshold works at every fitted visit of the compact
stage with the supplied positive physical duration floor. -/
theorem exists_fittedVisit_gaussian_uniform (S : CompactDesign) {T₀ ε : ℝ}
    (hT₀ : 0 < T₀) (hε : 0 < ε) :
    ∃ Mmin : ℝ, ∀ {s : IdleLaw.Setting} (P : Opening B s) (R u y : ℝ),
      Mmin ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
      CutFit S P R u y →
      T₀ ≤ (stepAt P R u y : ℝ) * physicalStep s →
      ∀ domain : StationaryDomain P.d, Nonempty (FittedGaussianVisit S P R u y domain ε) := by
  by_contra h
  push Not at h
  choose s P R u y hM hentry hfit htime domain hbad using fun n : ℕ => h (n : ℝ)
  have hlarge : Tendsto (fun n => (s n).2.1) atTop atTop :=
    tendsto_atTop_mono hM tendsto_natCast_atTop_atTop
  obtain ⟨W, _, hW, hcompare⟩ := fittedVisits_asymptotic S s P R u y domain hlarge
    (Eventually.of_forall hentry) (Eventually.of_forall hfit)
  have hgood := (hW.and (hcompare T₀ hT₀ (Eventually.of_forall htime) ε hε)).exists
  obtain ⟨n, ⟨hinit, hm, hl, hlo, flight, heq⟩, hn⟩ := hgood
  rw [heq] at hn
  exact (hbad n).false ⟨hinit, hm, hl, hlo, flight, hn⟩

end QG.Scalar.Microscopic.PhysicalCutCenter
