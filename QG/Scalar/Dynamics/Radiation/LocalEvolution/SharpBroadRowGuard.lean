import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardInput

/-! The middle guard fixes the raw and common Newton rows whenever it
fixes every dated shell retained by those rows on the input band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_wave)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The global mask acts by a scalar on each sector wave. -/
theorem broad_mask_support (Y : NewtonRows Z visible Ec δ a)
    (j i : ℕ) (v : completedHilbert.E) (m : ℕ) :
    ∀ᵐ k ∂volume, completedSectors.wave m (Y.mask j i v) k ≠ 0 →
      completedSectors.wave m v k ≠ 0 := by
  filter_upwards [Y.profiles j i m v] with k hWave hne hz
  exact hne (by rw [hWave, hz, smul_zero])

private theorem broad_row_guard_of_series (w : SplittingWindows N c) (W : Windows)
    (visible : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ (l : ℝ) (j : ℕ),
      let stage := fun k => W.stage (r k)
      let M := middle c visible stage j
      ∀ {U : ℝ → ℕ → Op completedHilbert},
      (∀ i, r j^(2/3 : ℝ) ≤ r (w.d+i) → ∀ v, BroadSoftBand c W l d v →
        let S := w.datedShell completedSectors (U (2*d)) i
        M (S v) = S v) →
      ∀ {B : ℕ → Op completedHilbert} {keep : ℕ → Prop} [DecidablePred keep]
        {H : ℕ → Op completedHilbert},
      (∀ i, NewtonColourMask c (B i)) →
      (∀ i v m, ∀ᵐ k ∂volume, completedSectors.wave m (B i v) k ≠ 0 →
        completedSectors.wave m v k ≠ 0) →
      NewtonColourAt w U B keep H →
      (∀ i, keep i → r j^(2/3 : ℝ) ≤ r (w.d+i)) →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v → BroadSoftBand c W l d v →
        M (H n v) = H n v := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), newton_global_energy w] with d hd hCompress
  intro l j stage M U hShell B keep inst H hMasks hSupport row hKeep n v hv hBand
  let E : Spectrum completedHilbert := (base c).F.energy
  have hEnergy : E.P (newtonColourBand d 3) v = v := hBand.energy
  let P := E.P (Iic (2*d))
  let cut : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hCut : cut v = v := hv
  have hClip : (P * H n * P) v = H n v := (hCompress hMasks row n v hv hEnergy).2.2
  let term (i : ℕ) := if keep i then
    B i (w.datedShell completedSectors (U (2*d)) i (B i v)) else 0
  have hSum : HasSum term (H n v) := by
    have hWindow := row.window (2*d) (mul_nonneg (by norm_num) hd) n
    unfold NewtonColourWindowSum at hWindow
    have hApplied := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hWindow
    change HasSum _ ((P * H n * P) v) at hApplied
    rw [hClip] at hApplied
    refine hApplied.congr_fun fun i => ?_
    change term i =
      (if keep i then B i * w.datedShell completedSectors (U (2*d)) i * B i * cut else 0) v
    by_cases hi : keep i
    · simp only [term, ite_eq_left hi, mul_apply_eq_comp, hCut]
    · simp only [term, ite_eq_right hi, zero_apply]
  have hMaskFix (i : ℕ) (u : completedHilbert.E) (hu : M u = u) :
      M (B i u) = B i u := by
    apply completedSectors.ext
    intro m
    have hWave := middle_wave c visible stage j m u
    change ∀ᵐ k ∂volume, completedSectors.wave m (M u) k = _ at hWave
    rw [hu] at hWave
    filter_upwards [middle_wave c visible stage j m (B i u), hWave, hSupport i u m]
      with k hOut hIn hk
    by_cases hg : outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) k ∧
        Body.energy c k ∈ Icc (r j / 16) (16 * r j)
    · exact hOut.trans (ite_eq_left hg)
    · have hz : completedSectors.wave m (B i u) k = 0 := by
        by_contra hne
        exact hk hne (hIn.trans (ite_eq_right hg))
      exact (hOut.trans (ite_eq_right hg)).trans hz.symm
  have hFixed (i : ℕ) : M (term i) = term i := by
    by_cases hi : keep i
    · simpa only [term, ite_eq_left hi] using hMaskFix i _
        (hShell i (hKeep i hi) (B i v) (hBand.restrict (hSupport i v)))
    · simp only [term, ite_eq_right hi, map_zero]
  exact ((M.hasSum hSum).congr_fun fun i => (hFixed i).symm).unique hSum

/-- Single-shell guard fixation passes to both raw rows and each
common row whose hidden lower edge is above the required radius. -/
theorem broad_row_guard (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ d : ℝ in atTop, ∀ (l : ℝ) (j : ℕ),
      let stage := fun i => W.stage (r i)
      let M := middle c visible stage j
      (∀ (i : ℕ), r j^(2/3 : ℝ) ≤ r (Z.window.d+i) → ∀ v, BroadSoftBand c W l d v →
        let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
        M (S v) = S v) →
      ∀ (t b : Bool) (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
        BroadSoftBand c W l d v →
        M (Y.A t b n j v) = Y.A t b n j v ∧
          ∀ k : ℕ, r j^(2/3 : ℝ) ≤ r k ^ 16 → M (Y.K b n k v) = Y.K b n k v := by
  filter_upwards [broad_row_guard_of_series Z.window W visible] with d hSeries
  intro l j stage M hShell t b n v hv hBand
  have hOne (_ : ℕ) (u : completedHilbert.E) (m : ℕ) :
      ∀ᵐ k ∂volume, completedSectors.wave m ((1 : Op completedHilbert) u) k ≠ 0 →
        completedSectors.wave m u k ≠ 0 := by
    exact Eventually.of_forall (fun _ hne => hne)
  refine ⟨?_, ?_⟩
  · cases t
    · exact hSeries l j hShell (fun _ => NewtonColourMask.one c) hOne
        (Y.unmasked b j) (fun _ hi => hi.2) n v hv hBand
    · exact hSeries l j hShell (Y.masks j) (broad_mask_support Y j)
        (Y.masked b j) (fun _ hi => hi.2) n v hv hBand
  · intro k hk
    exact hSeries l j hShell (fun _ => NewtonColourMask.one c) hOne
      (Y.common b k) (fun _ hi => hk.trans hi.2.le) n v hv hBand

end QG.Scalar.Dynamics.Radiation
