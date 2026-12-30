import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenAverage
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenHaar
import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenWindow
import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily

/-! The complete projected shell of the common Newton row only acts on
the chosen hidden band between joined finite-energy inputs. -/

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSplitting (outerHiddenBand_measurable)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem hidden_projection {c : Constants} {V : Set Space3} {hV : MeasurableSet V}
    {D : ℝ} {T : Op completedHilbert} (h : NewtonHiddenPair c hV D T)
    (hIso : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) p, R p ∈ V ↔ p ∈ V) (e q : ℝ) :
    NewtonHiddenPair c hV D
      (wickVertexDyadic_projectedShell completedSectors c.hbar e q (T + T.adjoint)) := by
  have hS : NewtonHiddenPair c hV D (T + T.adjoint) := h.signed
  have hM : NewtonHiddenPair c hV D
      (wickVertexDyadic_physicalSymmetry completedSectors (T + T.adjoint)) := hS.symmetry hIso
  intro u v w z hu hv hw hz
  exact NewtonHiddenPair.average
    (hM.average (base c).F.energy (Or.inl rfl) e wickVertexPlateauWindow_integrable)
    ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors) (Or.inr rfl)
    q wickVertexPlateauWindow_integrable hu hv hw hz

/-- The floor precedes the choice of trial, colour and energy ceiling. -/
theorem newton_hidden_projected (c : Constants) :
    ∀ᶠ j : ℕ in atTop, ∀ {N : ℕ} {C : WickVertexCubeFamily N}
      {R : WickShellRamp} {ρ : ℝ → ℝ} {w : SplittingWindows N c} {U},
    NewtonColourWindows C R ρ w U → ∀ b i, newtonHiddenKeep w.d b j i →
    ∀ D ≥ (0 : ℝ), NewtonHiddenPair c (outerHiddenBand_measurable c j) D
      (w.datedShell completedSectors (U D) i) := by
  have hGrow : Tendsto (fun j : ℕ => r j ^ 12) atTop atTop := by
    simpa only [r, ← pow_mul, Nat.mul_comm] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 12)
  filter_upwards [hGrow.eventually_gt_atTop (6 * c.length)] with j hj
  intro N C R ρ w U hU b i hi D hD
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num))
      (w.stage i).1 (w.stage i).2).1
  have hr := radialDyad_pos j
  have hs : 0 < s := radialDyad_pos _
  have hScale : 6 * c.length * r j ^ 4 < s := by
    calc
      _ < r j ^ 12 * r j ^ 4 := mul_lt_mul_of_pos_right hj (pow_pos hr 4)
      _ = r j ^ 16 := by rw [← pow_add]
      _ < s := hi.2
  have hUpper : c.length * (6 / s) < (r j ^ 4)⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div, div_lt_div_iff₀ hs (pow_pos hr 4), one_mul,
      mul_comm c.length 6]
    exact hScale
  have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24 * s * ℓ)) (6 / s)} ⊆
      {p : Space3 | frequency c p < (r j ^ 4)⁻¹} :=
    fun _ hk => (mul_le_mul_of_nonneg_left hk.2 (Real.sqrt_nonneg _)).trans_lt hUpper
  have hPair : NewtonHiddenPair c (outerHiddenBand_measurable c j) D (U D i) :=
    newton_hidden_window C c R ρ hs hℓ (w.I i) (w.meets i)
      (w.cap i) (w.F i) D (U D i) (hU D hD i) (outerHiddenBand_measurable c j) hAnn
  intro u v y z hu hv hy hz
  refine hidden_projection hPair ?_ (w.C₁ / s) (w.C₂ / s ^ 2) hu hv hy hz
  intro A p
  change c.length * ‖A p‖ < _ ↔ c.length * ‖p‖ < _
  rw [A.norm_map]

end QG.Scalar.Fields
