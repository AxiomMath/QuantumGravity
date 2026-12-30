import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellTransfer
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval

/-! Energy support of the local colour generator on an incident band. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- The diagonal strong limit of the literal colour prefixes maps the
third incident energy band into the fourth for all sufficiently large energies. -/
theorem newton_local_leak {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} (X : Choice c C q ε j₀ W)
    (U : Fin 2 → ℕ → ℕ → Op completedHilbert) :
    let w := X.window
    let r (n : ℕ) := (2 : ℝ)^(w.d+n)
    let A (i : Fin 2) (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
      wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r n) (w.C₂/(r n)^2)
        (U i j n + (U i j n).adjoint)
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ i {v y : completedHilbert.E},
      E.P (newtonColourBand d 3) v = v →
      Tendsto (fun k => A i k (k+1) v) atTop (𝓝 y) →
      E.P (newtonColourBand d 4) y = y := by
  intro w r A E
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  filter_upwards [eventually_ge_atTop (2 * w.C₁ * 1000)] with d hd
  intro i v y hv hLimit
  have hGap : 2 * w.C₁ ≤ d/1000 := (le_div_iff₀ (by norm_num)).mpr hd
  have hSep : ∀ x ∈ (newtonColourBand d 4)ᶜ, ∀ z ∈ newtonColourBand d 3,
      d/1000 ≤ |x-z| := by
    intro x hx z hz
    simp only [newtonColourBand, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx hz
    rcases hx with hx | hx
    · exact (show d/1000 ≤ -(x-z) by linarith [hz.1]).trans (neg_le_abs _)
    · exact (show d/1000 ≤ x-z by linarith [hz.2]).trans (le_abs_self _)
  have hNarrow : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hWide : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
  let T (j n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  have hShell (j n : ℕ) : E.P (newtonColourBand d 4)ᶜ (T j n v) = 0 := by
    have hr : 1 ≤ r n := one_le_pow₀ (by norm_num)
    have hrPos := zero_lt_one.trans_le hr
    have hWidth : 2 * (w.C₁/r n) ≤ 2 * w.C₁ :=
      mul_le_mul_of_nonneg_left (div_le_self hC₁.le hr) (by norm_num)
    have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
      (div_pos hC₁ hrPos) (div_pos hC₂ (sq_pos_of_pos hrPos))
      (wickVertexDyadic_physicalSymmetry completedSectors (U i j n + (U i j n).adjoint))).1
      hWide.compl hNarrow (fun x hx z hz => hWidth.trans (hGap.trans (hSep x hx z hz)))
    have hAt := DFunLike.congr_fun hTransfer v
    change E.P (newtonColourBand d 4)ᶜ (T j n (E.P (newtonColourBand d 3) v)) = 0 at hAt
    rwa [hv] at hAt
  have hPrefix (M j : ℕ) : E.P (newtonColourBand d 4)ᶜ (A i M j v) = 0 := by
    change E.P (newtonColourBand d 4)ᶜ
      ((∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, T j n) v) = 0
    rw [sum_apply, map_sum]
    exact Finset.sum_eq_zero fun n _ => hShell j n
  have hClosed : IsClosed {u | E.P (newtonColourBand d 4)ᶜ u = 0} :=
    isClosed_eq (E.P (newtonColourBand d 4)ᶜ).continuous continuous_const
  have hZero : E.P (newtonColourBand d 4)ᶜ y = 0 :=
    hClosed.mem_of_tendsto hLimit (Eventually.of_forall fun k => hPrefix k (k+1))
  simpa only [hZero, add_zero] using outer_projection_compl E hWide y

end QG.Scalar.Laboratory
