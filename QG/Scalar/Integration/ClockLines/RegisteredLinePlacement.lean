import QG.Scalar.Integration.ClockLines.RegisteredLineCarrier
import QG.Scalar.Integration.ClockLines.RegisteredLineShell
import QG.Scalar.Integration.ClockLines.RegisteredLineCompression
import QG.Scalar.Integration.Placement.RegisteredBlockExchange

/-! Test the original and positive added puts on the actual compression.
Reversal gives the other summand and the two shifts give the recoil.
The optical test may follow the choice of the laboratory extension. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering QG.Approximation
open Canonical.BH (bandProject)
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)
open RegisteredPrincipalVacancies

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {J : ℝ}

/-- Support tests required of the earlier placement, before either
cut is registered. Only the two input summands require shell and
inverse-carrier estimates. -/
structure PairPlacement (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c))
    (d : Canonical.BH.Compression (base c) J Z.s)
    (K : ∀ j, LineSplit c (bandProject d j)) (aux : Set completedHilbert.E)
    (M C t b : ℝ) (width : ℕ → ℝ) (start : ℕ) : Prop where
  support : ∀ v ∈ aux, ReserveGenerator (base c) M C t b width start v
  modes : ∀ n (l : Spins n), ReserveModes (base c) aux l
  rest : ∀ v, d.guard.Pg v = 0 → auxiliaryProjection (H := completedHilbert) aux v = 0 → V.map v = v
  span : ∀ j ≥ Z.s.floor, ∀ u a,
    Z.put j ((Z.join j).pair u a) ∈ closure (Submodule.span ℂ aux : Set completedHilbert.E)
  pairs : ∀ j ≥ Z.s.floor, ∀ P ∈ ({bandProject d j, (K j).positive} : Set (Op completedHilbert)),
    Z.CarrierPairSupport V j P ∧ ∀ u a,
      Supported (base c) (Z.put j ((Z.join j).pair (P u) a)) (fun _ k _ =>
        (1/4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j)
  joint : JointOrders (base c).F V.map
  forward : ∀ t, 0 < t → PowerOrderOn (base c).F.energy V.map univ t t
  inverse : ∀ t ζ, 0 < t → 0 < ζ → PowerOrderOn (base c).F.energy V.map.symm univ (t+ζ) t

theorem PairPlacement.original {Z : RegisteredClockBlocks} {V : FactorMap (elementaryBoundary c)}
    {d : Canonical.BH.Compression (base c) J Z.s}
    {K : ∀ j, LineSplit c (bandProject d j)} {aux : Set completedHilbert.E}
    {M C t b : ℝ} {width : ℕ → ℝ} {start : ℕ}
    (H : Z.PairPlacement V d K aux M C t b width start)
    (reversal : ∀ j ≥ Z.s.floor, ∀ u a, let L := (base c).θ.boundary.symmetry.mate
      L (Z.put j ((Z.join j).pair u a)) =
        Z.put j ((Z.join j).pair (L u) (lineReflection Z.line a)))
    (recoil : ∀ j ≥ Z.s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut (base c) (Metric.closedBall 0 (r j / 50))
      (Z.put j u) = Z.put j u) :
    Z.OriginalPlacement V d.guard aux M C t b width start := by
  have first (j) hj := H.pairs j hj (bandProject d j) (Or.inl rfl)
  have added (j) hj := H.pairs j hj (K j).positive (Or.inr rfl)
  exact ⟨H.support, H.modes, H.rest,
    fun j hj => (K j).shellPuts Z j aux (fun _ _ => recoil j hj _) (H.span j hj)
      (reversal j hj) (first j hj).2 (added j hj).2,
    fun j hj => (K j).carrierPairs Z j V (reversal j hj) (first j hj).1 (added j hj).1,
    H.joint, H.forward, H.inverse⟩

variable {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} {D : RegisteredClockStarts a A extra}
    {N : ℕ} {L : LineLaunch D N} {U : LineEnergy L c} {Z : LineFraction U.E}
    (C : LineCompression U Z)

def LineCompression.split (j : ℕ) : LineSplit c (bandProject C.d j) :=
  lineBandSplit C.d j (C.events .mate _ measurableSet_Icc)

variable (W : LineRows c (D.schedule N)) {H H' : Hilbert} (Y : Spectral H' Front.Fine)
    (enter : Between H H')

local notation "μ₀" => W.labels Y enter
local notation "ν" => (Measure.prod μ₀ (volume : Measure Space3))

/-- The spatial reads and complement identification precede the line
and puts. The same actions supply the earlier placement and the stopped
sources with their actual negative projections and age fibres. -/
theorem LineCompression.placed :
    let s := D.schedule N
    ∃ (R : ∀ j, s.floor ≤ j → completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
      (e : ∀ j (hj : s.floor ≤ j),
        (C.split j).positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ₀ j ⊓ (R j hj).rangeᗮ)),
      (∀ j hj, (∀ u, ‖R j hj u‖ = ‖bandProject C.d j u‖) ∧ (R j hj).range ≤ spatialSpace μ₀ j ∧
        ∀ u, R j hj u =ᵐ[ν] RegisteredLineReference.spatialRead j
          (lineBandAnalyse C.d j (lineFractionSpectrum C.d))
          ((QG.Scalar.Binding.NativeRows.residual W.S (QG.Scalar.Binding.NativeSelected.law W.σ) μ₀).full j) u) ∧
    ∀ (line : Line) (G : ℕ → Hilbert) (join : ∀ j, Split completedHilbert line.H (G j))
      (put : ∀ j, Iso (G j) completedHilbert)
      (apart : ∀ i j, i ≠ j → ∀ u v, ⟪put i u, put j v⟫_ℂ = 0),
      let B₀ : RegisteredClockBlocks := ⟨s, line, G, join, put, apart⟩
      (∀ j hj, (C.split j).PurePuts B₀ j C.d (e j hj) (W.reversal Y enter)) →
      (∀ j ≥ s.floor, ∀ u, QG.Scalar.Binding.RowMomentum.cut (base c) (Metric.closedBall 0 (r j / 50))
        (put j u) = put j u) ∧
      (∀ (V : FactorMap (elementaryBoundary c)) (aux : Set completedHilbert.E)
        (M C₀ t b : ℝ) (width : ℕ → ℝ) (start : ℕ),
        B₀.PairPlacement V C.d C.split aux M C₀ t b width start →
        B₀.OriginalPlacement V C.d.guard aux M C₀ t b width start) ∧
      ∀ P : LineFlights (base c) s, (∀ j ≥ s.floor, P.fixedBefore B₀ j (μ := μ₀)) →
        (∀ j ≥ s.floor, P.Optical μ₀ j) →
      ∃ sources : ∀ j, s.floor ≤ j → B₀.LineSource P μ₀ j,
        ∀ j hj, (sources j hj).negative = (C.split j).negative ∧
          ∀ u, ∀ᵐ t : ℝ ∂volume, (fun q : Front.Fine × Space3 => (sources j hj).fibre u (q.1,t,q.2))
            =ᵐ[ν] ⇑(lineUnwind s j C.d.C (R j hj) (lineAdditional (e j hj)) u t) := by
  intro s
  obtain ⟨R, e, read, place⟩ :=
    W.together Y enter C.d (D.timing N).2.2.2.2.2.2.1 C.late C.events C.terms C.fixed
  refine ⟨R, e, read, ?_⟩
  intro line G join put apart B₀ puts
  obtain ⟨recoil, sources⟩ := place line G join put apart puts
  refine ⟨recoil, ?_, sources⟩
  intro V aux M C₀ t b width start h
  exact h.original (fun j hj => (puts j hj).reversal) recoil

end QG.Scalar.Integration.RegisteredClockBlocks
