import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPlacement
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorkingRelease

/-! The same native placement for the release, the occupied analysis and
the full late key support, before choosing a terminal decoder. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Old WorkingRelease)
open QG.Canonical.ReleasedColumn (Placement atAge)
open QG.Scalar.Microscopic.ReleasedClockResolution (NativeKeySupport)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedNativeRelease.Reserve

open NativeAmbient (Eligible Row)
open NativeSelected (Source law)
open OccupiedPlacement (reserveNative sf dyad_pos)
open OccupiedAnalysis (Ordered)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private sfiniteLabels finiteLabels from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorkingRelease

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B) {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SigmaFinite (σ j d z))
    (Y : ∀ j d z, Eligible B j d z → Source x (law σ j d z))
    {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2
      ((NativePreplacement.measure I.read σ (sf σ hσ)).prod (volume : Measure ℝ)))
    (installed : ∀ R, I.released.placement R = reserveNative D I.read σ hσ Y entries R)

local notation "μ" => NativePreplacement.measure I.read σ (sf σ hσ)
local notation "P[" R "]" => (I.released.placement R)
local notation "G" => OccupiedOrdering.ordered D μ (NativePreplacement.reverse I.read σ (sf σ hσ))
  (dyad_pos I.read σ hσ Y) entries

include installed

theorem labels (R : ℝ) : P[R].labelMeasure = μ :=
  congrArg Placement.labelMeasure (installed R)

local notation "he[" R "]" => labels I D σ hσ Y entries installed R

theorem common (R : ℝ) : P[R].labelMeasure = P[r 0].labelMeasure :=
  (he[R]).trans (he[r 0]).symm

theorem keys {j : ℕ} (hj : B.clock.s.floor ≤ j) : NativeKeySupport I hj :=
  NativePlacement.support I.read σ (sf σ hσ) I hj
    (he[r j] ▸ Measure.AbsolutelyContinuous.refl μ)

def axes : Ordered x.H P[r 0].labelMeasure n := (he[r 0]).symm ▸ G

local notation "hcommon" => common I D σ hσ Y entries installed
local notation "A" => axes I D σ hσ Y entries installed

omit installed in
private theorem transport {α β γ : Measure Front.Fine} (e : α = β) (d : β = γ)
    (G₀ : Ordered x.H γ n) :
    (fun a hp hf hb => e.symm ▸ (show Ordered x.H β n from d.symm ▸ G₀) a hp hf hb) =
      (show Ordered x.H α n from (e.trans d).symm ▸ G₀) := by
  subst β γ
  rfl

theorem at_radius (R : ℝ) :
    OccupiedChartActual.atRadius I hcommon A R =
      (show Ordered x.H P[R].labelMeasure n from (he[R]).symm ▸ G) :=
  transport (hcommon R) he[r 0] G

variable (K : FixedCompression.Completion D.fixed f) (hC : 0 < C)
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage (FixedCompression.assignment D.fixed K) Q}
    (L : Old O (OccupiedReserve.product D K hC hτ) B.clock)

local notation "A₀" => OccupiedReserve.product D K hC hτ

/-- The installed placement supplies the common measure, working
projection, shear and both signed coefficient identifications. -/
def release
    (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)
    (hL :
      letI := sfiniteLabels I hcommon σ (sf σ hσ) he[r 0]
      ∀ a u, L.analyse a u =
        D.fromState K hC hτ a
          (OccupiedAnalysis.analyse I hcommon A b rows hm a u))
    (hfloor : 5 * ((GlobalTableSpectrum.floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (hmodulation : ∀ j (hr : 0 < r j) q X
      (hl : Canonical.BH.valid B.clock.s (atAge q 0 0 X)),
      (atAge q 0 0 X).1 = j → ∀ u,
      let G' := rows j hr q X hl
      let ports := I.released.incident.toPorts X
      (P[r j].travel j).modulates (G'.free u) (G'.stoppedBeforeModulation ports u)
        (G'.stopped ports u)) : WorkingRelease A₀ O L I := by
  refine OccupiedWorkingRelease.workingRelease I hcommon σ (sf σ hσ) he[r 0]
    A D K hC hτ L rows hm hL hfloor hmodulation ?_ ?_ ?_
  · intro R _
    rw [installed R]
    rfl
  · intro R _
    rw [installed R]
    rfl
  · intro R _ side v
    let _ := finiteLabels I hcommon σ (sf σ hσ) he[r 0] R
    rw [at_radius I D σ hσ Y entries installed R]
    exact OccupiedPlacement.native_read D I.read σ hσ Y entries R _ (installed R) he[R] side v

end QG.Scalar.Binding.OccupiedNativeRelease.Reserve

namespace QG.Scalar.Binding.OccupiedNativeRelease

open GlobalTableSpectrum (floor)
open NativeAmbient (Eligible Row)
open NativeSelected (Source law)
open OccupiedPlacement (native sf)
open OccupiedAnalysis (Ordered)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private sfiniteLabels from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorkingRelease

set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}

variable (I : Canonical.BH.Inputs B)
    (D : BindingReserveInputs.Data x p n C τ)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SigmaFinite (σ j d z))
    (Y : ∀ j d z, Eligible B j d z → Source x (law σ j d z))
    {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp x.H.E 2
      ((NativePreplacement.measure I.read σ (sf σ hσ)).prod (volume : Measure ℝ)))
    (installed : ∀ R, I.released.placement R = native D I.read σ hσ Y entries R)

local notation "P[" R "]" => (I.released.placement R)

include installed

theorem labels (R : ℝ) : P[R].labelMeasure = NativePreplacement.measure I.read σ (sf σ hσ) :=
  Reserve.labels I (OccupiedReserve.original D) σ hσ Y entries installed R

theorem common (R : ℝ) : P[R].labelMeasure = P[r 0].labelMeasure :=
  Reserve.common I (OccupiedReserve.original D) σ hσ Y entries installed R

abbrev axes : Ordered x.H P[r 0].labelMeasure n :=
  Reserve.axes I (OccupiedReserve.original D) σ hσ Y entries installed

theorem keys {j : ℕ} (hj : B.clock.s.floor ≤ j) : NativeKeySupport I hj :=
  Reserve.keys I (OccupiedReserve.original D) σ hσ Y entries installed hj

variable (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))

local notation "M₀" => FixedCompression.assignment D.fixed K
local notation "A₀" => MovingReserveInstall.assignedProduct x D.supply D.charts D.enclosure K hC hτ

local notation "hcommon" => common I D σ hσ Y entries installed
local notation "A" => axes I D σ hσ Y entries installed

/-- Install the release using the original table's coefficient read. -/
def release
    {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage M₀ Q}
    (L : Old O A₀ B.clock)
    (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)
    (hL :
      letI := sfiniteLabels I hcommon σ (sf σ hσ) (labels I D σ hσ Y entries installed (r 0))
      ∀ a u, L.analyse a u =
        MovingRowSet.fromState (M := M₀) D.supply D.charts a
          (OccupiedAnalysis.analyse I hcommon A b rows hm a u))
    (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (hmodulation : ∀ j (hr : 0 < r j) q X
      (hl : Canonical.BH.valid B.clock.s (atAge q 0 0 X)),
      (atAge q 0 0 X).1 = j → ∀ u,
      let G' := rows j hr q X hl
      let ports := I.released.incident.toPorts X
      (P[r j].travel j).modulates (G'.free u) (G'.stoppedBeforeModulation ports u)
        (G'.stopped ports u)) : WorkingRelease A₀ O L I :=
  Reserve.release I (OccupiedReserve.original D) σ hσ Y entries installed
    K hC hτ L rows hm
    (fun a u => (hL a u).trans (OccupiedReserve.original_fromState D K hC hτ a _).symm) hfloor hmodulation

end QG.Scalar.Binding.OccupiedNativeRelease
