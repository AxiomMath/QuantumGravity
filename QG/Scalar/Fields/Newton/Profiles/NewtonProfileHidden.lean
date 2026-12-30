import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
import QG.Scalar.Integration.Splitting.RegisteredSplittingProfile

/-! The uncompressed singleton row acts on every hidden band containing its shell. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_spec profile_edges)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (ActsOnHidden)
open private hidden_projection from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenProjected
open private row_core from QG.Scalar.Fields.Newton.Profiles.NewtonHiddenSeries
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

/-- At late trial starts the row for a single installed shell is chosen
before the energy ceiling and the frequency threshold. The same row
has the literal compressed shell at every ceiling and factors over the
hidden side of every larger radial band. -/
theorem newton_profile_hidden {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows cube (ramp c) (profile c) w U →
      ∀ i : ℕ, ∃ K : ℕ → Op completedHilbert,
        NewtonColourAt w U (fun _ => 1) (· = i) K ∧
        (∀ D ≥ (0 : ℝ), ∀ n : ℕ,
          let P : Op completedHilbert := (base c).F.energy.P (Iic D)
          let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
          P * K n * P = w.datedShell completedSectors (U D) i * Q) ∧
        ∀ t : ℝ, c.length * (6 / r (w.d+i)) < t →
          ∀ hV : MeasurableSet {p : Space3 | frequency c p < t},
            ∀ n : ℕ, ActsOnHidden c hV n (K n) := by
  filter_upwards [newton_colour_rows cube c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2] with j₀ hRows
  intro W w hW hd U hU i
  obtain ⟨K, hK⟩ := hRows hW hd hU (fun _ => 1) (fun _ => NewtonColourMask.one c) (· = i)
  refine ⟨K, hK, ?_, ?_⟩
  · intro D hD n P Q
    let S := w.datedShell completedSectors (U D)
    have hSingle : HasSum (fun j => if j = i then S j * Q else 0) (S i * Q) := by
      simpa using
        (hasSum_single (f := fun j => if j = i then S j * Q else 0) i
          (fun j hj => ite_eq_right hj))
    exact (hK.identity_sum hD n).unique hSingle
  · intro t ht hV n
    let s := r (w.d+i)
    let ℓ := wickVertexDyadicStageLength (w.J i)
    have hs : 0 < s := radialDyad_pos _
    have hℓ : 1 ≤ ℓ :=
      (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
    have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆
        {p : Space3 | frequency c p < t} :=
      fun _ hk => (mul_le_mul_of_nonneg_left hk.2 (Real.sqrt_nonneg _)).trans_lt ht
    have hIso (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) :
        A p ∈ {q : Space3 | frequency c q < t} ↔ p ∈ {q : Space3 | frequency c q < t} := by
      change c.length * ‖A p‖ < t ↔ c.length * ‖p‖ < t
      rw [A.norm_map]
    have hShell (D : ℝ) (hD : 0 ≤ D) :
        NewtonHiddenPair c hV D (w.datedShell completedSectors (U D) i) := by
      have hPair : NewtonHiddenPair c hV D (U D i) :=
        newton_hidden_window cube c (ramp c) (profile c) hs hℓ (w.I i) (w.meets i)
          (w.cap i) (w.F i) D (U D i) (hU D hD i) hV hAnn
      intro u v y z hu hv hy hz
      exact hidden_projection hPair hIso (w.C₁ / s) (w.C₂ / s^2) hu hv hy hz
    have hKept (j : ℕ) (hj : j = i) (D : ℝ) (hD : 0 ≤ D) :
        NewtonHiddenPair c hV D (w.datedShell completedSectors (U D) j) := by
      subst j
      exact @hShell D hD
    have hCore := row_core (hV := hV) hK hKept n
    exact NewtonHiddenExact.acts (NewtonHiddenCore.exact_count hCore)

end QG.Scalar.Fields
