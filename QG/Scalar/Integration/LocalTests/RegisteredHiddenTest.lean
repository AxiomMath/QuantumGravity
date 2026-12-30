import QG.Scalar.Integration.LocalTests.RegisteredHiddenCarrier
import QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

/-! The rightmost position test for the polarized interior on finite hidden words. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)
open RegisteredConversionWindow (narrow narrow_borel wide wide_borel)
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private decay_mul_right energyMultiplier_commutes_free from
  QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The near test decays on free orbits and, at the chosen end, on
words supported in a single visible carrier that meets the guard. -/
structure HiddenTest (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) (B : ℝ)
    (out : Bool) : Prop where
  free : ∀ j ≥ first, decaysOnFree (base c) (near j)
  onVisible : ∀ j ≥ first, ∀ i ≥ visible, (r j / 128 ≤ r i ∧ r i ≤ 16 * r j) →
    ∀ u, HiddenWord c visible stage K B i u →
    (∀ t, outerVisibleCarrierProjection completedSectors c visible i stage (u t) = u t) →
    let E : Spectrum completedHilbert := (base c).F.energy
    let P := outerSubtractionProjection completedSectors c visible (r j)
      ((stage j : ℝ)^(-(3 / 4) : ℝ))
    Tendsto (fun t => near j (P (E.bounded (wide c j) (u t)))) (times out) (𝓝 0) ∧
    Tendsto (fun t => near j (P (E.bounded (fun e => narrow c s j e * narrow c s j e) (u t))))
      (times out) (𝓝 0)

private theorem subtraction_free_commute (c : Constants) (visible : ℕ) (B price t : ℝ) :
    Commute (outerSubtractionProjection completedSectors c visible B price)
      ((base c).F.free t : Op completedHilbert) := by
  apply bounded_commutes_of_events (base c).F.energy _ _ (forwardBB c.hbar t)
  intro A hA
  rw [(base c).F.totalEnergy A hA]
  exact shell_commute completedSectors (outerSubtractionObservable c visible B price)
    (ShellObservable.charge c.hbar) (measurableSet_singleton 1) (measurable_fst hA)

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {B : ℝ} {out : Bool} {j : ℕ} {u : ℝ → completedHilbert.E}

/-- Each polarized interior tends to zero on the hidden span. On a
word supported outside the meeting range, the right guard is zero. -/
theorem HiddenTest.polarized (h : HiddenTest c s visible first stage K near B out)
    (hB : 0 < B) (hj : first ≤ j) (hu : u ∈ hiddenFamilies c visible stage K B) :
    Tendsto (fun t => polarized c s j (interior c visible stage near T j) (u t))
      (times out) (𝓝 0) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let price : ℝ := (stage j : ℝ)^(-(3 / 4) : ℝ)
  let P := outerSubtractionProjection completedSectors c visible (r j) price
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W := E.bounded (wide c j)
  have hGuarded {f : ℝ → ℂ} (hf : IsBoundedBorel f)
      (hVisible : ∀ i ≥ visible, (r j / 128 ≤ r i ∧ r i ≤ 16 * r j) →
        ∀ v, HiddenWord c visible stage K B i v →
        (∀ t, outerVisibleCarrierProjection completedSectors c visible i stage (v t) = v t) →
        Tendsto (fun t => near j (P (E.bounded f (v t)))) (times out) (𝓝 0)) :
      Tendsto (fun t => near j (P (E.bounded f (u t)))) (times out) (𝓝 0) := by
    let M : Op completedHilbert := near j * P * E.bounded f
    have hFree : decaysOnFree (base c) M :=
      decay_mul_right (x := base c) (D := near j * P) (B := E.bounded f)
        (decay_mul_right (x := base c) (D := near j) (B := P)
          (h.free j hj) (subtraction_free_commute c visible (r j) price))
        (energyMultiplier_commutes_free (base c) hf)
    have hZero : Tendsto (fun _ : ℝ => (0 : completedHilbert.E)) (times out) (𝓝 0) :=
      tendsto_const_nhds
    change Tendsto (fun t => M (u t)) (times out) (𝓝 0)
    unfold hiddenFamilies at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, hi, hWord⟩ := hv
      rcases hWord.free_or_visible hB with ⟨⟨w, rfl⟩, _⟩ | hFix
      · exact hFree out w
      by_cases hMeet : r j / 128 ≤ r i ∧ r i ≤ 16 * r j
      · exact hVisible i hi hMeet v hWord hFix
      refine hZero.congr fun t => ?_
      have hz := visible_guard_zero c visible i stage j hMeet hf (v t)
      rw [hFix t] at hz
      change 0 = near j (P (E.bounded f (v t)))
      rw [show P (E.bounded f (v t)) = 0 from hz, map_zero]
    | zero => simpa only [Pi.zero_apply, map_zero] using hZero
    | add v w _ _ hv hw => simpa only [Pi.add_apply, map_add, add_zero] using hv.add hw
    | smul z v _ hv => simpa only [Pi.smul_apply, map_smul, smul_zero] using hv.const_smul z
  have hWide := hGuarded (wide_borel c j) fun i hi hMeet v hv hFix =>
    (h.onVisible j hj i hi hMeet v hv hFix).1
  have hNarrow := hGuarded (bbMul (narrow_borel c s j) (narrow_borel c s j))
    fun i hi hMeet v hv hFix => (h.onVisible j hj i hi hMeet v hv hFix).2
  let A := P * near j * difference c visible stage T j
  have hNW := ((N * A).continuous.tendsto (0 : completedHilbert.E)).comp hWide
  have hWN := ((W * A).continuous.tendsto (0 : completedHilbert.E)).comp hNarrow
  rw [map_zero] at hNW hWN
  have hSum := (hNW.add hWN).const_smul (1 / 2 : ℂ)
  rw [add_zero, smul_zero] at hSum
  exact hSum.congr fun t => (polarized_apply c s j (interior c visible stage near T j) (u t)).symm

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
