import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! Count, energy and vacuum support of an individual dated colour shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Recognition Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Uniformly in the nonnegative energy clip, a dated shell raises the occupation
bound by at most one, maps the third energy band into the fourth, and preserves
the square-gap vacuum of its colour. -/
theorem newton_meeting_shell {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U) :
    ∀ᶠ d : ℝ in atTop, ∀ (D : ℝ), 0 ≤ D → ∀ n i k : ℕ,
      Nat.sqrt (Z.window.d + i) % 2 = k % 2 → ∀ v : completedHilbert.E,
      finiteCount (base c) n v →
      (base c).F.energy.P (newtonColourBand d 3) v = v →
      newtonLocalVacuum k v = v →
      let y := Z.window.datedShell completedSectors (U D) i v
      finiteCount (base c) (n + 1) y ∧ (base c).F.energy.P (newtonColourBand d 4) y = y ∧
        newtonLocalVacuum k y = y := by
  let w := Z.window
  let E : Spectrum completedHilbert := (base c).F.energy
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  filter_upwards [eventually_ge_atTop (2 * w.C₁ * 1000)] with d hd
  intro D hD n i k hParity v hv hBand hVac
  let r := (2 : ℝ) ^ (w.d + i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let T := w.datedShell completedSectors (U D) i
  change finiteCount (base c) (n + 1) (T v) ∧
    E.P (newtonColourBand d 4) (T v) = T v ∧ newtonLocalVacuum k (T v) = T v
  have hWindow := hU D hD i
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hrPos := zero_lt_one.trans_le hr
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice hr (w.stage i).1 (w.stage i).2).1
  refine ⟨?_, ?_, ?_⟩
  · have hCount (m : ℕ) (u : completedHilbert.E) :
        u ∈ orderedLow completedSectors m ↔ finiteCount (base c) m u :=
      field_count_iff (x := base c) (n := m) completedSectors rfl (v := u)
    exact (hCount (n + 1) (T v)).mp
      (datedColour_count cube c (ramp c) (profile c) r ℓ (w.I i) completedSectors
        (w.cap i) (w.F i) D (w.C₁ / r) (w.C₂ / r ^ 2) (U D i) hWindow ((hCount n v).mpr hv))
  · have hGap : 2 * w.C₁ ≤ d / 1000 := (le_div_iff₀ (by norm_num)).mpr hd
    have hSep : ∀ x ∈ (newtonColourBand d 4)ᶜ, ∀ z ∈ newtonColourBand d 3,
        d / 1000 ≤ |x - z| := by
      intro x hx z hz
      simp only [newtonColourBand, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx hz
      rcases hx with hx | hx
      · exact (show d / 1000 ≤ -(x - z) by linarith [hz.1]).trans (neg_le_abs _)
      · exact (show d / 1000 ≤ x - z by linarith [hz.2]).trans (le_abs_self _)
    have hWidth : 2 * (w.C₁ / r) ≤ 2 * w.C₁ :=
      mul_le_mul_of_nonneg_left (div_le_self hC₁.le hr) (by norm_num)
    have hWide : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
    have hNarrow : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
    have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
      (div_pos hC₁ hrPos) (div_pos hC₂ (sq_pos_of_pos hrPos))
      (wickVertexDyadic_physicalSymmetry completedSectors (U D i + (U D i).adjoint))).1
      hWide.compl hNarrow (fun x hx z hz => hWidth.trans (hGap.trans (hSep x hx z hz)))
    have hZero := DFunLike.congr_fun hTransfer v
    change E.P (newtonColourBand d 4)ᶜ (T (E.P (newtonColourBand d 3) v)) = 0 at hZero
    rw [show E.P (newtonColourBand d 3) v = v from hBand] at hZero
    simpa only [hZero, add_zero] using outer_projection_compl E hWide (T v)
  · let colour : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
    let B : Set ℝ := Ioi (6 / (2 : ℝ) ^ (k * k))
    have hB : MeasurableSet B := measurableSet_Ioi
    have hRadial := rareReturn_closing_colour_radial_gap w Z.start colour k rfl
    by_cases hAfter : k ≤ Nat.sqrt (w.d + i)
    · have hComm := wickVertexDyadic_projectedShell_spectator_event cube c (ramp c) (profile c)
        hrPos hℓ (w.I i) (w.meets i) completedSectors (w.cap i) (w.F i)
        D (w.C₁ / r) (w.C₂ / r ^ 2) (U D i) hWindow hB
        (hRadial.2 i hParity hAfter) (A := Iio (1 : ℝ)) measurableSet_Iio
      have h := DFunLike.congr_fun hComm v
      change T (newtonLocalVacuum k v) = newtonLocalVacuum k (T v) at h
      rw [hVac] at h
      exact h.symm
    · have hZero := (wickVertexDyadic_projectedShell_largerVacuum cube c (ramp c) (profile c)
        hrPos hℓ (w.I i) (w.meets i) completedSectors (w.cap i) (w.F i)
        (w.bounded i) (w.cutoff i) D (w.C₁ / r) (w.C₂ / r ^ 2) (U D i) hWindow
        (hB.preimage continuous_norm.measurable) (hRadial.1 i hParity (lt_of_not_ge hAfter))).1
      have h := DFunLike.congr_fun hZero v
      change T (newtonLocalVacuum k v) = 0 at h
      rw [hVac] at h
      rw [h, map_zero]

end QG.Scalar.Fields
