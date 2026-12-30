import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Boson.Scale

/-! Pass coherent identities through the closed Stone graph on the original
dyadic cut, while retaining the full test space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral

open private config_total coherentInputs coherent_inputs_dense from QG.Boson.Removal.Extension

/-- A bounded realization of all coherent matrix elements in the inverse
energy variable identifies the closed spectral graph on that energy domain. -/
theorem faceCoherentGraph_extend {H : Hilbert} (S : Sectors H) {h : ℝ}
    {E X : Spectrum H} (hh : 0 < h) (hE : E.nonnegative)
    (hCore : S.AnnularCore h (E.power 1)) (T : Op H)
    (h : ∀ v, ∃ y, Graph X.operator (S.expVec (configuration v)) y ∧
      ∀ w, ∀ u, graphInverse E 1 w = S.expVec (configuration v) →
        ⟪S.expVec (configuration u),T w⟫_ℂ = ⟪S.expVec (configuration u),y⟫_ℂ) :
    ∀ w, Graph X.operator (graphInverse E 1 w) (T w) := by
  let B := (graphInverse E 1).prod T
  let V := X.operator.graph.comap B.toLinearMap
  have hClosed : IsClosed (V : Set H.E) := (multClosed X freqMeas).preimage B.continuous
  have hSpan : Submodule.span ℂ (coherentInputs S E) ≤ V := by
    apply Submodule.span_le.mpr
    rintro w ⟨v, hv⟩
    obtain ⟨y, hy, hPair⟩ := h v
    have he : T w = y := eqByTotal (config_total S) (fun u => hPair w u hv)
    change (graphInverse E 1 w,T w) ∈ X.operator.graph
    rw [hv, he]
    exact graphMem.mp hy
  exact fun w => graphMem.mpr
    ((hClosed.closure_subset_iff.mpr hSpan) (coherent_inputs_dense hh hE hCore w))

/-- On the original dyadic cut the first physical energy power is a
bounded input multiplier. The dyadic rounding only enlarges each energy. -/
theorem faceDyadicCut_graphInverse {H : Hilbert} {hbar R : ℝ} (F : Fock H hbar)
    (hh : 0 < hbar) (hR : 0 < R) (D : ℝ) :
    let E := (faceFockSectors F).jointEnergy hbar 0
    ∃ V : Op H, ∀ x, (faceStepEnergy F (faceDyadicSymbol_measurable hbar R)).P (Iic D) x = x →
      graphInverse E 1 (V x) = x := by
  let S := faceFockSectors F
  let E := S.jointEnergy hbar 0
  let ψ (x : ℝ) := ((1 + x : ℝ) : ℂ)
  have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
  let q := (Icc 0 D).indicator ψ
  have hq : IsBoundedBorel q := by
    refine ⟨hψ.indicator measurableSet_Icc, 1 + |D|, fun r => ?_⟩
    change ‖(Icc 0 D).indicator ψ r‖ ≤ _
    by_cases hr : r ∈ Icc 0 D
    · rw [Set.indicator_of_mem hr]
      change ‖((1 + r : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg zero_le_one hr.1)]
      exact add_le_add_right (hr.2.trans (le_abs_self _)) _
    · rw [Set.indicator_of_notMem hr, norm_zero]
      positivity
  refine ⟨E.bounded q, fun x hx => ?_⟩
  apply ((graphInverse_iff (S.joint_nonnegative hh (s := 0) le_rfl) 1 x _).mp ?_).symm
  simp only [Nat.cast_one]
  change Graph (E.power (1 : ℝ)) x (E.bounded q x)
  simp only [Spectrum.power, Real.rpow_one]
  apply ((shellEnergy hbar 0).spectral_graph S hψ _ _).mpr
  intro n
  filter_upwards [(shellEnergy hbar 0).spectral_bounded S hq n x,
    (faceStepEnergyShell _ (faceDyadicSymbol_measurable hbar R)).spectral_event S (Iic D)
      measurableSet_Iic n x] with k hqv hp
  have hsum : (shellEnergy hbar 0).value n k ≤ ∑ j, faceDyadicSymbol hbar R (k j) := by
    change (∑ j : Fin n, (hbar * ‖k j‖ + 0)) ≤ ∑ j : Fin n, faceDyadicRound R (hbar * ‖k j‖)
    exact Finset.sum_le_sum fun j _ => by
      rw [add_zero]
      exact (faceDyadicRound_bounds hR (mul_nonneg hh.le (norm_nonneg (k j)))).1
  have hpos : 0 ≤ (shellEnergy hbar 0).value n k := by
    change 0 ≤ ∑ j : Fin n, (hbar * ‖k j‖ + 0)
    exact Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg hh.le (norm_nonneg (k j))) le_rfl
  change S.wave n (E.bounded q x) k = _ at hqv
  rw [hqv]
  by_cases hd : (∑ j, faceDyadicSymbol hbar R (k j)) ≤ D
  · change (Icc 0 D).indicator ψ ((shellEnergy hbar 0).value n k) • S.wave n x k = _
    rw [Set.indicator_of_mem (show (shellEnergy hbar 0).value n k ∈ Icc 0 D from ⟨hpos, hsum.trans hd⟩)]
  · change S.wave n ((faceStepEnergy F _).P (Iic D) x) k =
      if (∑ j, faceDyadicSymbol hbar R (k j)) ≤ D then S.wave n x k else 0 at hp
    rw [hx, ite_eq_right hd] at hp
    rw [hp, smul_zero, smul_zero]

end QG.Scalar.Laboratory
