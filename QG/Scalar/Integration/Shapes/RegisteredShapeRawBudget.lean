import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlaced
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningSignal

/-! One bound on the original release law for every finite visit
and all four signs, before the recoil transform. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open private continuation_norm_sq slotEquiv from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    {axis : ∀ j, Fin (dimension d j) → x.H.E}
    {large : ∀ j, 0 < j → threshold s < mass s j →
      BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)}
    (W : PartnerBody.Data x p d D τ C axis large)
    (unit : ∀ j, 0 < j → ∀ k, ‖axis j k‖ ≤ 1)

variable (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (high : threshold s < mass s m)
    (joint : ∀ (t : ℝ) (v : T.K.E), (∑ i : Fin 2, ‖T.ongoing openingTurn t i v‖ ^ 2) +
      (∑ i : Fin 3, ‖T.lastSector openingTurn t i v‖ ^ 2) = ‖v‖ ^ 2)

variable {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T exit hexit C axis W.axis)

theorem openingSignal_continued (z : Slot) (a : Signs) (u : Lp x.H.E 2 release) :
    ∀ᵐ q ∂ν, signal z a u q =
      rawContinued A T exit C axis W.axis q.1 a z q.2 (fun j => old j u q.2) :=
  (B.openingSignal_ae s h rows _ z a u).trans
    (rawResponse_sum A T exit C axis W.axis hexit a z (fun j => old j u))

include apart high joint unit

/-- At one sign, the occupied budget is bounded by one quarter of
the release norm squared, uniformly in the settings, count and slots. -/
theorem openingSignal_quarter (a : Signs) (u : Lp x.H.E 2 release) (U : Finset Slot) :
    (∑ z ∈ U, ‖signal z a u‖ ^ 2) ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
  let : IsProbabilityMeasure L.μ := L.uniform.1
  let V (z : Slot) := signal z a u
  let cost (q : Four) := ∑ j, ‖old j u q‖ ^ 2
  have hi (z : Slot) := (Lp.memLp (V z)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have ho (j : Fin n) := (Lp.memLp (old j u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hc : Integrable cost volume := integrable_finsetSum _ fun j _ => ho j
  have hp : Integrable (fun q : Mat3 × Four => cost q.2) ν :=
    measurePreserving_snd.integrable_comp_of_integrable hc
  calc
    _ = ∫ q, ∑ z ∈ U, ‖V z q‖ ^ 2 ∂ν := by
      rw [integral_finsetSum _ fun z _ => hi z]
      exact Finset.sum_congr rfl fun z _ => continuation_norm_sq (V z)
    _ ≤ ∫ q : Mat3 × Four, (1 / 4 : ℝ) * cost q.2 ∂ν := by
      apply integral_mono_ae (integrable_finsetSum _ fun z _ => hi z) (hp.const_mul _)
      let : Countable Slot := Countable.of_equiv _ slotEquiv
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.uniform.2.1,
        ae_all_iff.mpr (fun z => openingSignal_continued A T exit W hexit B h rows z a u)]
        with q hg hq
      simp only [V, hq]
      exact rawContinued_budget A T exit W unit hexit apart high joint hg a q.2 U _
    _ = (1 / 4 : ℝ) * ∑ j, ‖old j u‖ ^ 2 := by
      rw [integral_const_mul, integral_prod _ hp]
      simp only [integral_const, probReal_univ, one_smul, cost]
      rw [integral_finsetSum _ fun j _ => ho j]
      exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun j _ => (continuation_norm_sq _).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left (B.openingComponent_budget s h rows u) (by norm_num)

/-- The exact signal budget required for the preselected line slots.
It holds on the entire original release space. -/
theorem openingSignal_budget (u : Lp x.H.E 2 release) (U : Finset Slot) :
    (∑ z ∈ U, ∑ a, ‖signal z a u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ =>
    openingSignal_quarter A T exit W unit hexit apart high joint B h rows a u U)).trans_eq ?_
  simp [PartnerFrame.Signs]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
