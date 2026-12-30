import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks
import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh

/-! Scalar placements preserve wave support, so the fixed guards and
the high-frequency cap pass to the placed laboratory column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open QG.Scalar.Laboratory
open Canonical.BodyPlacement (Supported)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private narrowSquare narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Both placements are diagonal on the original sector waves. -/
theorem broad_placement_support (c : Constants) (s : Schedule) (j : ℕ)
    (e : Bool) (d : ℝ) (v : completedHilbert.E) (m : ℕ) :
    ∀ᵐ k ∂volume, completedSectors.wave m (newtonHitPlacement c s j e d v) k ≠ 0 →
      completedSectors.wave m v k ≠ 0 := by
  let B := newtonColourBand d 3
  let P : Op completedHilbert := (base c).F.energy.P B
  have hBP : MeasurableSet B := measurableSet_Icc
  have hBand : ∀ᵐ k ∂volume, completedSectors.wave m (P v) k ≠ 0 →
      completedSectors.wave m v k ≠ 0 := by
    filter_upwards [energy_wave (base c) hBP m v] with k hk hne hz
    change completedSectors.wave m (P v) k =
      (if (freeTotal c.hbar k).1 ∈ B then completedSectors.wave m v k else 0) at hk
    exact hne (by rw [hk,hz,ite_self])
  cases e
  · simpa only [newtonHitPlacement, Bool.false_eq_true, ite_false, one_mul] using hBand
  · let N : Op completedHilbert := (base c).F.energy.bounded (narrowSquare c s j)
    filter_upwards [fock_energy_bounded_wave (base c).F (narrowSquare_borel c s j) m (P v),
      hBand] with k hk hP hne
    change completedSectors.wave m (N (P v)) k =
      narrowSquare c s j (freeTotal c.hbar k).1 • completedSectors.wave m (P v) k at hk
    change completedSectors.wave m (N (P v)) k ≠ 0 at hne
    exact hP (fun hz => hne (by rw [hk,hz,smul_zero]))

/-- The total occupation cut removes entire sectors. -/
theorem broad_count_support (n : ℕ) (v : completedHilbert.E) (m : ℕ) :
    ∀ᵐ k ∂volume, completedSectors.wave m (newtonHitQ n v) k ≠ 0 →
      completedSectors.wave m v k ≠ 0 := by
  filter_upwards [ShellObservable.number.spectral_event completedSectors
    (Iic (n : ℝ)) measurableSet_Iic m v] with k hk hne hz
  change completedSectors.wave m (newtonHitQ n v) k =
    (if ShellObservable.number.value m k ∈ Iic (n : ℝ) then completedSectors.wave m v k else 0) at hk
  exact hne (by rw [hk,hz,ite_self])

private theorem broad_support_fixed
    (P : Op completedHilbert) (g : ∀ m : ℕ, Shell m → Prop)
    (hWave : ∀ m v, ∀ᵐ k ∂volume,
      (g m k → completedSectors.wave m (P v) k = completedSectors.wave m v k) ∧
      (¬ g m k → completedSectors.wave m (P v) k = 0))
    {v w : completedHilbert.E}
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      completedSectors.wave m v k ≠ 0) (hv : P v = v) : P w = w := by
  apply completedSectors.ext
  intro m
  filter_upwards [hWave m v, hWave m w, h m] with k hV hW hSupport
  by_cases hg : g m k
  · exact hW.1 hg
  · have hZero : completedSectors.wave m w k = 0 := by
      by_contra hw
      exact (hSupport hw) (by rw [← hv]; exact hV.2 hg)
    exact (hW.2 hg).trans hZero.symm

/-- Restricting the wave support preserves both exact physical guards. -/
theorem broad_support_guards {c : Constants} (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    {v w : completedHilbert.E}
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      completedSectors.wave m v k ≠ 0) :
    let M := middle c visible stage j
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
    M v = v → P v = v → M w = w ∧ P w = w := by
  intro M P hM hP
  let eligible (m : ℕ) (k : Shell m) :=
    outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) k
  refine ⟨broad_support_fixed M (fun m k =>
    eligible m k ∧ Body.energy c k ∈ Icc (r j / 16) (16 * r j)) ?_ h hM,
    broad_support_fixed P eligible ?_ h hP⟩
  · intro m u
    filter_upwards [middle_wave c visible stage j m u] with k hk
    exact ⟨fun hg => hk.trans (ite_eq_left hg), fun hg => hk.trans (ite_eq_right hg)⟩
  · intro m u
    let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ))
    filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) m u]
      with k hk
    have hA : A.value m k ∈ ({1} : Set ℝ) ↔ eligible m k := outerSubtraction_mem _ _ _ _ _
    exact ⟨fun hg => hk.trans (ite_eq_left (hA.mpr hg)),
      fun hg => hk.trans (ite_eq_right (fun hA' => hg (hA.mp hA')))⟩

/-- The high-frequency energy cap depends only on the momenta of a
nonzero shell, so shell support containment suffices. -/
theorem broad_support_cap (c : Constants) {B A : ℝ} {v w : completedHilbert.E}
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      completedSectors.wave m v k ≠ 0) (hv : BroadHighCap (base c) B A v) :
    BroadHighCap (base c) B A w := by
  unfold BroadHighCap Supported at hv ⊢
  intro m
  filter_upwards [h m, hv m] with k hSupport hCap σ hσ
  have hw : completedSectors.wave m w k ≠ 0 :=
    fun hz => hσ (congrFun hz σ)
  have hV := hSupport hw
  by_contra hBad
  apply hV
  funext τ
  by_contra hτ
  exact hBad (hCap τ hτ)

end QG.Scalar.Dynamics.Radiation
