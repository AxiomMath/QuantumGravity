import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionEvents
import QG.Scalar.Scattering.Radial.RadialCorePower

/-! Weighted propagation on the actual graph cores and the two
orthogonal partitions of the installed subtraction. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private conversionBoundaryCells conversionBoundaryCells_laws conversion_patch_inverse
  conversion_commute_inverse from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch
open private spectral_partition_parseval from QG.Scalar.Integration.Splitting.RegisteredColourPartition
open private project_unitary_of_inverse_on from QG.Scalar.Integration.Splitting.RegisteredColourPartition
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

private theorem shell_subtraction_partition_weight {H : Hilbert} (E : Spectrum H)
    (I : ℕ → Set ℝ) (hI : ∀ j, MeasurableSet (I j))
    (hApart : Pairwise fun j k => Disjoint (I j) (I k)) (hCover : (⋃ j, I j) = univ)
    (U : Unitary H H) (W : Op H) (hW : ∀ j, Function.Commute (E.P (I j)) W)
    (F : ℕ → Unitary H H)
    (hOn : ∀ j v, U (E.P (I j) v) = F j (E.P (I j) v))
    (hRed : ∀ j, Function.Commute (E.P (I j)) (F j)) {L : ℝ} (hL : 0 ≤ L)
    (hBound : ∀ j v, ‖W (F j v)‖ ≤ L * ‖W v‖ ∧ ‖W ((F j).symm v)‖ ≤ L * ‖W v‖)
    (v : H.E) : ‖W (U v)‖ ≤ L * ‖W v‖ ∧ ‖W (U.symm v)‖ ≤ L * ‖W v‖ := by
  have hInv := conversion_patch_inverse hOn hRed
  have hFwd (j : ℕ) (u : H.E) : E.P (I j) (U u) = F j (E.P (I j) u) :=
    (project_unitary_of_inverse_on (E.symm (I j) (hI j)).adjoint_eq U (F j) (hInv j) u).trans (hRed j u)
  have hBack (j : ℕ) (u : H.E) : E.P (I j) (U.symm u) = (F j).symm (E.P (I j) u) :=
    (project_unitary_of_inverse_on (E.symm (I j) (hI j)).adjoint_eq U.symm (F j).symm
      (hOn j) u).trans (conversion_commute_inverse _ _ (hRed j) u)
  have hLift (G : Unitary H H) (A : ℕ → Unitary H H)
      (hG : ∀ j, E.P (I j) (G v) = A j (E.P (I j) v))
      (hA : ∀ j u, ‖W (A j u)‖ ≤ L * ‖W u‖) : ‖W (G v)‖ ≤ L * ‖W v‖ := by
    have hTerm (j : ℕ) : ‖E.P (I j) (W (G v))‖ ^ 2 ≤ L^2 * ‖E.P (I j) (W v)‖ ^ 2 := by
      rw [hW j (G v), hG j, hW j v, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA j _) 2
    have hOut := spectral_partition_parseval E I hI hApart hCover (W (G v))
    have hIn := (spectral_partition_parseval E I hI hApart hCover (W v)).mul_left (L^2)
    have hSum := hOut.summable.tsum_le_tsum hTerm hIn.summable
    rw [hOut.tsum_eq, hIn.tsum_eq, ← mul_pow] at hSum
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hSum
  exact ⟨hLift U F (fun j => hFwd j v) (fun j u => (hBound j u).1),
    hLift U.symm (fun j => (F j).symm) (fun j => hBack j v) (fun j u => (hBound j u).2)⟩

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

private theorem shell_subtraction_weight_trans (W : Op completedHilbert) {D F : ℝ}
    {U Q : Unitary completedHilbert completedHilbert} (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hU : ∀ v, ‖W (U v)‖ ≤ D * ‖W v‖ ∧ ‖W (U.symm v)‖ ≤ D * ‖W v‖)
    (hQ : ∀ v, ‖W (Q v)‖ ≤ F * ‖W v‖ ∧ ‖W (Q.symm v)‖ ≤ F * ‖W v‖)
    (v : completedHilbert.E) :
    ‖W ((U.trans Q) v)‖ ≤ (D*F) * ‖W v‖ ∧ ‖W ((U.trans Q).symm v)‖ ≤ (D*F) * ‖W v‖ := by
  constructor
  · exact ((hQ (U v)).1.trans (mul_le_mul_of_nonneg_left (hU v).1 hF)).trans_eq (by ring)
  · exact ((hU (Q.symm v)).2.trans (mul_le_mul_of_nonneg_left (hQ v).2 hD)).trans_eq (by ring)

/-- The slab, the full boundary and the two intersections in the
installed colour. -/
def ShellSubtractionInterval (B : ℝ) (I : Set ℝ) : Prop :=
  ∃ j, I = rareReturn_outerDyadicSlab B j ∨
    I = rareReturn_outerDyadicBoundaryWindow B j ∨
    I = rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j ∨
    I = rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j+1)

/-- A uniform real quadratic form bound for a bounded weight on every
actual interval graph core pays for both signs of the installed pair. -/
theorem shell_subtraction_weighted_propagation
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    (W : Op completedHilbert)
    (hW : ∀ I, MeasurableSet I → Function.Commute ((base c).F.energy.P I) W)
    {L : ℝ} (hL : 0 ≤ L)
    (hForm : ∀ i {I : Set ℝ}, ShellSubtractionInterval B I →
      ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
        ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
          |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2)
    (v : completedHilbert.E) :
    let F := (Real.exp (L * |-1 / c.hbar|))^8
    ‖W (V v)‖ ≤ F * ‖W v‖ ∧ ‖W (V.symm v)‖ ≤ F * ‖W v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let t := -1 / c.hbar
  let R := Real.exp (L * |t|)
  have hR : 1 ≤ R := Real.one_le_exp (mul_nonneg hL (abs_nonneg _))
  have hR₀ := zero_le_one.trans hR
  have hLocal (i : Bool) {I : Set ℝ} (hI : ShellSubtractionInterval B I)
      (g : Interval c s visible first stage (K i) near (T i) (2*C) I) (τ : ℝ) (hτ : |τ| = |t|)
      (u : completedHilbert.E) :
      ‖W (g.flow τ u)‖ ≤ R * ‖W u‖ ∧ ‖W ((g.flow τ).symm u)‖ ≤ R * ‖W u‖ := by
    let G : BoundedInteraction.Group completedHilbert :=
      ⟨g.flow, stone_add g.stone, fun v => by
        simp_rw [g.stone.1]
        exact continuousBoundedOrbit g.generator v (f := Recognition.wave)
          (by unfold Function.uncurry Recognition.wave; fun_prop)
          zero_le_one (fun s e => (waveNorm s e).le)⟩
    have hFlow (σ : ℝ) (hσ : |σ| = |t|) : ‖W (g.flow σ u)‖ ≤ R * ‖W u‖ := by
      have hCore (z : completedHilbert.E) (hz : z ∈ collisionCore (base c))
          (w : completedHilbert.E) (hw : HasDerivAt (fun a => G.U a z) w 0) :
          |(⟪W z, W w⟫_ℂ).re| ≤ L * ‖W z‖^2 := by
        obtain ⟨n, _, _, hn⟩ := (show z ∈ collisionCore (base c) from hz)
        obtain ⟨y, hy, _, _⟩ := g.step n z hz hn
        rw [← ((g.stone.2 z y).mpr hy).unique hw]
        exact hForm i hI g z hz y hy
      simpa only [G, hσ, R] using radialCore_norm_le G g.stone g.core W hL hCore σ u
    exact ⟨hFlow τ hτ, by rw [g.inverse]; exact hFlow (-τ) ((abs_neg _).trans hτ)⟩
  obtain ⟨hI, hIApart, hICover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hCells, hJApart, hJCover⟩ := conversionBoundaryCells_laws hB
  have hColour (i : Bool) (U : Unitary completedHilbert completedHilbert)
      (hU : Installed c s visible first stage (K i) near (T i) (2*C) B U) (u : completedHilbert.E) :
      ‖W (U u)‖ ≤ R^4 * ‖W u‖ ∧ ‖W (U.symm u)‖ ≤ R^4 * ‖W u‖ := by
    obtain ⟨D, G, S, X, hS, rfl, hGraph, hOff, hOn⟩ := hU
    let J : ℕ → Unitary completedHilbert completedHilbert
      | 0 => LinearIsometryEquiv.refl ℂ completedHilbert.E
      | j+1 => D.boundary j t
    have hSlab (w : completedHilbert.E) :=
      shell_subtraction_partition_weight E _ hI hIApart hICover (S t) W (fun j => hW _ (hI j))
        (fun j => (D.slab j).flow t) (D.slab_apply hB hS hGraph t)
        (fun j => ((D.slab j).support (hI j)).2 t) hR₀
        (fun j => hLocal i ⟨j, Or.inl rfl⟩ (D.slab j) t rfl) w
    have hXOn : ∀ j w, X (E.P (conversionBoundaryCells B j) w) = J j (E.P (conversionBoundaryCells B j) w) := by
      rintro (_ | j)
      · exact hOff
      · exact hOn j
    have hXRed : ∀ j, Function.Commute (E.P (conversionBoundaryCells B j)) (J j) := by
      rintro (_ | j)
      · exact fun _ => rfl
      · exact D.boundary_reduce hB j t
    have hJBound (j : ℕ) (w : completedHilbert.E) :
        ‖W (J j w)‖ ≤ (R*R*R) * ‖W w‖ ∧ ‖W ((J j).symm w)‖ ≤ (R*R*R) * ‖W w‖ := by
      cases j with
      | zero =>
        have hOne := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR hR) hR
        have hNorm := le_mul_of_one_le_left (norm_nonneg (W w)) hOne
        exact ⟨hNorm, hNorm⟩
      | succ j =>
        have hF := hLocal i ⟨j, Or.inr (Or.inl rfl)⟩ (D.full j) t rfl
        have hLeft := hLocal i ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩ (D.left j) (-t) (abs_neg _)
        have hRight := hLocal i ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩ (D.right j) (-t) (abs_neg _)
        have hComp := shell_subtraction_weight_trans W (mul_nonneg hR₀ hR₀) hR₀
          (shell_subtraction_weight_trans W hR₀ hR₀ hF hLeft) hRight w
        exact hComp
    have hX (w : completedHilbert.E) :=
      shell_subtraction_partition_weight E _ hCells hJApart hJCover X W (fun j => hW _ (hCells j))
        J hXOn hXRed (by positivity : 0 ≤ R*R*R) hJBound w
    simpa only [show R^4 = R*R*R*R by ring] using
      shell_subtraction_weight_trans W (by positivity : 0 ≤ R*R*R) hR₀ hX hSlab u
  obtain ⟨U₀, U₁, rfl, h₀, h₁⟩ := h.ordered
  have hAll := shell_subtraction_weight_trans W (pow_nonneg hR₀ 4) (pow_nonneg hR₀ 4)
    (hColour false U₀ h₀) (hColour true U₁ h₁) v
  simpa only [← pow_add, show (4 : ℕ) + 4 = 8 from rfl, R, t] using hAll

end QG.Scalar.Dynamics.Radiation
