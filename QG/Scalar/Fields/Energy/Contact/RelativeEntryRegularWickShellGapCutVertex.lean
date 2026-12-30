import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapNative
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapRectangular
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeNormalization

/-! The regularizer absorbs all leg-axis singularities of the vertex. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open private wickShell_unit_cutoff_flat from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapNative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The support on which vertex jets are needed. Equality at a taper
endpoint is included so the assembled kernel is checked there as well. -/
def WickShellActive (ℓ : ℝ) (q : WickShellMomenta E) : Prop :=
  q ∈ WickShellUnitShell E ∧
    relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.1‖ ∧
    relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.1‖ ∧
    relativeEntry_wickShellShellRadius q / ℓ ≤ ‖q.2.2‖

/-- Only active-shell vertex jets enter the global estimate. The cutoff
times the vertex vanishes locally at every point outside that shell. -/
theorem relativeEntry_wickShell_cutVertexJet_bound (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ : ℝ}, 0 < h → 1 ≤ ℓ →
      ∀ {V : WickShellMomenta E → F} {B : ℝ} {b : ℕ}, 0 ≤ B →
      (∀ q, WickShellActive ℓ q → ContDiffAt ℝ ∞ V q) →
      (∀ i ≤ N, ∀ q, WickShellActive ℓ q → ‖iteratedFDeriv ℝ i V q‖ ≤ B * ℓ^b) →
      let K := fun q => relativeEntry_wickShellGapCutoff R ρ h ℓ 1 q • V q
      ContDiff ℝ ∞ K ∧ ∀ i ≤ N, ∀ q, ‖iteratedFDeriv ℝ i K q‖ ≤ C * B * ℓ^(5*N+1+b) := by
  obtain ⟨A, hA, hJ⟩ := relativeEntry_wickShell_unitCutoffJet_bound (E := E) R hρ hρ₀ hρ₁ N
  refine ⟨A * 2^N, by positivity, ?_⟩
  intro h ℓ hh hℓ V B b hB hV hJV K
  let P : WickShellMomenta E → ℝ := relativeEntry_wickShellGapCutoff R ρ h ℓ 1
  change ContDiff ℝ ∞ (fun q => P q • V q) ∧ ∀ i ≤ N, ∀ q,
    ‖iteratedFDeriv ℝ i (fun q => P q • V q) q‖ ≤ A * 2^N * B * ℓ^(5*N+1+b)
  have hP : ContDiff ℝ ∞ P := relativeEntry_wickShell_cutoff_smooth R hρ hρ₀ hh (by linarith)
  have hFlat (q : WickShellMomenta E) (hq : ¬ WickShellActive ℓ q) :
      (fun y => P y • V y) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [wickShell_unit_cutoff_flat R ρ hρ₀ hρ₁ (h := h) (by linarith : 0 < ℓ) q hq]
      with y hy
    change P y = 0 at hy
    rw [hy, zero_smul]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro q
    by_cases hq : WickShellActive ℓ q
    · exact hP.contDiffAt.smul (hV q hq)
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (hFlat q hq)
  · intro i hi q
    by_cases hq : WickShellActive ℓ q
    · have hBound := relativeEntry_wickShell_smul_uniform hP.contDiffAt (hV q hq)
        (A := A * ℓ^(5*N+1)) (B := B * ℓ^b) (by positivity) (by positivity)
        (fun j hj => hJ hh hℓ j hj q) (fun j hj => hJV j hj q hq) i hi
      exact hBound.trans_eq (by rw [pow_add]; ring)
    · rw [((hFlat q hq).iteratedFDeriv ℝ i).eq_of_nhds]
      cases i with
      | zero => simp; positivity
      | succ i => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity

/-- The normalized cube coefficient inherits summable decay from the
active vertex jet. Smoothness beyond the active shell follows from
the cutoff, even when the bare component is singular on the leg axes. -/
theorem relativeEntry_wickShell_cutVertexCoeff_bound {d : ℕ}
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ : ℝ}, 0 < h → 1 ≤ ℓ →
      ∀ {V : WickShellMomenta E → ℂ} {B : ℝ} {b : ℕ}, 0 ≤ B →
      (∀ q, WickShellActive ℓ q → ContDiffAt ℝ ∞ V q) →
      (∀ i ≤ 2*d, ∀ q, WickShellActive ℓ q → ‖iteratedFDeriv ℝ i V q‖ ≤ B * ℓ^b) →
      ∀ {χ : (Fin d → ℝ) → WickShellMomenta E}, ContDiff ℝ ∞ χ →
      (∀ i, 1 ≤ i → i ≤ 2*d → ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i χ x‖ ≤ D^i) →
      ∀ (w : Fin d → ℝ), (∀ j, 0 < w j) → ∀ n : Fin d → ℕ,
        ‖relativeEntry_wickShell_normalizedCoeff w
          (fun x => relativeEntry_wickShellGapCutoff R ρ h ℓ 1 (χ x) • V (χ x)) n‖ ≤
        C * B * ℓ^(5*(2*d)+1+b) * (∏ j, Real.sqrt (w j)) *
          ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let N := 2*d
  obtain ⟨A, hA, hAssemble⟩ := relativeEntry_wickShell_cutVertexJet_bound
    (E := E) (F := ℂ) R hρ hρ₀ hρ₁ N
  refine ⟨(24 : ℝ)^d * (N.factorial * A * D^N), by positivity, ?_⟩
  intro h ℓ hh hℓ V B b hB hV hJV χ hχ hChart w hw n
  let K := fun q => relativeEntry_wickShellGapCutoff R ρ h ℓ 1 q • V q
  let M := N.factorial * (A * B * ℓ^(5*N+1+b)) * D^N
  obtain ⟨hK, hJK⟩ := hAssemble hh hℓ hB hV hJV
  have hCube (i : ℕ) (hi : i ≤ N) (x : Fin d → ℝ) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ i (K ∘ χ) x‖ ≤ M := by
    have hBound := relativeEntry_wickShell_comp_bound
      ((hχ.of_le (by simp)).contDiffAt) ((hK.of_le (by simp)).contDiffAt)
      (m := i) (fun j hj => hJK j (hj.trans hi) (χ x))
      (fun j hj hj' => hChart j hj (hj'.trans hi) x hx)
    exact hBound.trans (by dsimp only [M]; gcongr)
  refine (relativeEntry_wickShell_normalizedCoeff_bound w hw (K ∘ χ) n).trans ?_
  have hDecay := relativeEntry_wickShell_smoothCubeDecay (hK.comp hχ)
    (show 0 ≤ M by dsimp [M]; positivity) hCube n
  refine (mul_le_mul_of_nonneg_right hDecay (by positivity)).trans_eq ?_
  dsimp only [M, N]
  ring

end QG.Scalar.Fields
