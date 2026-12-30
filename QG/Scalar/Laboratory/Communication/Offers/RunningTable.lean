import QG.Scalar.Laboratory.Communication.Offers.RunningPreset
import QG.Scalar.Laboratory.Communication.Offers.StageTransfer
import QG.Scalar.Laboratory.Communication.Offers.RunBounds
import QG.Scalar.Laboratory.Communication.Offers.TrialShots

/-! All main and supplementary presets on one placed, monitored table. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Labels projection Aperture pricedMesh)
open AlignedReset (ordinaryReset)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {j k n d : ℕ} {δ : ℝ}

/-- Keep the original stock, reset, compression, aperture and signed
operation witnesses together. The physical programme fixes its opening
for every later guard, including the supplementary trial shots. -/
structure RunningTable (E : Equipment w (physicalS j) n)
    (U : StockBand E.modes j δ) (q : ℕ) (Z : Aperture w j d) (steps : ℕ) where
  m : ℕ
  F : Canonical.Spares.Frame U.D m
  physical : Frame U F q
  disjoint : Canonical.Spares.disjointClock F U.modes
  σ : State x.H
  state : Preset → State x.H
  mesh : pricedMesh Z n q steps U.E.ξ
  approx : Canonical.Timing.approximates Z E.modes U.modes δ
  run : ∀ s, RunningPreset E U physical Z steps (fun u => state (.inl u)) σ s (state s)

namespace RunningTable
variable {E : Equipment w (physicalS j) n} {U : StockBand E.modes j δ}
  {q steps : ℕ} {Z : Aperture w j d} (T : RunningTable E U q Z steps)

def install (s : Program) := T.state (.inl s)
def apparatus := E.apparatus T.install
def shots := E.trialShots T.install (fun z => T.state (.inr z))

end RunningTable

local notation "S" => physicalS j
local notation "stage" => linkCount k

/-- The one remainder contraction selected by the working comparison
applies to all programmes. The common spare reset is chosen before any
individual preset's trajectory. -/
theorem StageDesign.runningTable (A : StageDesign w k) (b : Budget k)
    (hBounds : RunBounds j stage (tolerance k))
    (hTransfer : A.Transferable b j (transferCost stage))
    (E : Equipment w S stage) (hj : 2 ≤ j)
    (hc : ‖carry (A.E.B.scaling S) A.K.d‖ ≤ S)
    (labels : Labels x j) (cut : Op x.H) (support : projection labels cut)
    (hA : Assigned x f) (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v)
    (fit : (A.K.request E b labels hj hc A.encoding).PriorFit c x.F.energy
      (QG.Scalar.Integration.registeredPrincipalProduct f) cut) {Z : Aperture w j d}
    (T : MonitoredTable E (A.K.placedBand E b labels hj hc A.encoding cut support hA fixed fit)
      A.K A.encoding b Z) :
    Nonempty (RunningTable E (A.K.placedBand E b labels hj hc A.encoding cut support hA fixed fit)
      (graphOrder k) Z b.steps) := by
  let U := A.K.placedBand E b labels hj hc A.encoding cut support hA fixed fit
  obtain ⟨J,hJ⟩ := QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes
  obtain ⟨R,hR,hCompare⟩ := hTransfer E U T.ordinary T.installed T.triangle T.packet T.drive
    T.Z T.correctedQ T.correctedP T.frames J hJ
  have hB : 0 ≤ 10000 * pilotTail k := mul_nonneg (by norm_num) (pilotTail_pos k).le
  have hIncrease : 10000 * pilotTail k ≤ transferCost stage :=
    le_mul_of_one_le_left hB (by norm_num : (1 : ℝ) ≤ 4)
  refine ⟨⟨A.H.m,T.F,T.Z,T.disjoint,ordinaryReset T.F A.encoding,T.state,T.mesh,T.approx,?_⟩⟩
  intro s
  exact Classical.choice (T.runningPreset hJ hR s (hCompare s) A.hM A.hκ.le A.hL (A.rate s)
    A.hη A.half (A.weight s) (A.centre_pre_allowance.trans hIncrease)
    (A.centre_post_allowance.trans hIncrease) (hB.trans hIncrease) hBounds.small hBounds.cost)

end QG.Scalar.Measurements.Laboratory
