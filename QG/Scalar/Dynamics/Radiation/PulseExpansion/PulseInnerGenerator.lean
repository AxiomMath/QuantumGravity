import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerCut
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFinite

/-! Remove both finite cutoffs from the signed colour commutator.
All estimates are made on the ordinary reference group. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

variable {H : Hilbert} {c : Constants} {x : Realized c} {N : ℕ}

private abbrev wickDomain (S : Sectors H) (c : Constants) :=
  ((S.fock c.hbar).energy.power 253).domain

/-- The graph of the uncompressed contact only enters on a column and
its displacement. Both bounds here are relative to the first scaled
energy graph. They account for the quadratic and the prefix tail. -/
def PulseWickShift (S : Sectors H) (c : Constants) (T : wickDomain S c →ₗ[ℂ] H.E)
    (L : ℝ) (X g : Amp) (r Q E : ℝ) : Prop :=
  let κ := -1/c.hbar
  ∀ {v z y : H.E} (hv : v ∈ wickDomain S c) (hw : S.displacement X v ∈ wickDomain S c),
    Graph ((S.fock (L*c.hbar)).energy.power 1) v z →
    (∃ A : Spectrum H, Stone A (fun t => S.displacement (t • g)) ∧ Graph A.operator v y) →
    ∃ q e : H.E,
      T ⟨S.displacement X v,hw⟩ - S.displacement X (T ⟨v,hv⟩) -
        S.displacement X (κ⁻¹ • y + r • v) = S.displacement X (q+e) ∧
      ‖κ • q‖ ≤ Q * ‖z‖ ∧ ‖κ • e‖ ≤ E * ‖z‖

private theorem pulseWickShift_change (S : Sectors H) (c : Constants)
    (T : wickDomain S c →ₗ[ℂ] H.E) (A : Op H)
    {L : ℝ} {X g : Amp} {r Q E : ℝ} (h : PulseWickShift S c T L X g r Q E)
    {v : H.E} {F B : ℝ} (hv : v ∈ wickDomain S c) (hw : S.displacement X v ∈ wickDomain S c)
    (h₁ : ‖A v - T ⟨v,hv⟩‖ ≤ F)
    (h₂ : ‖A (S.displacement X v) - T ⟨S.displacement X v,hw⟩‖ ≤ F)
    (hGraph : (S.fock (L*c.hbar)).energy.graphBound 1 v B) (hE : 0 ≤ E) :
    IdealColourFiniteDefect S A (L*c.hbar) (-1/c.hbar) X g v r Q
      (E*B + |-1/c.hbar| * (2*F)) := by
  intro z y hz hy
  obtain ⟨q,e,hEq,hq,he⟩ := h hv hw hz hy
  obtain ⟨z',hz',hzN⟩ := hGraph
  have hn : ‖z‖ ≤ B := by rwa [graphUnique hz hz']
  let D := S.displacement X
  let a := A v - T ⟨v,hv⟩
  let b := A (D v) - T ⟨D v,hw⟩
  refine ⟨q,e+(D.symm b - a),?_,hq,?_⟩
  · rw [← add_assoc, map_add _ (q+e), ← hEq, map_sub]
    change _ = _ + (D (D.symm b) - D a)
    rw [D.apply_symm_apply]
    dsimp only [b,a,D]
    rw [map_sub]
    abel
  · rw [smul_add]
    refine (norm_add_le _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left hn hE)) ?_)
    rw [norm_smul, Real.norm_eq_abs, two_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    rw [D.symm.norm_map]
    exact add_le_add h₂ h₁

private theorem pulseCentre_zero {L : ℝ} {A : ℕ → ℝ} {y : Amp} (hL : 1 ≤ L)
    (hy : PulseCentre c L A y) : PulseCentre c L A 0 := by
  refine ⟨Geometry.x_zero, by rw [toAmp_zero]; exact zero_amplitude, ?_⟩
  intro m
  rw [Geometry.xNorm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
  exact (mul_nonneg (zero_le_one.trans hL) (sq_nonneg _)).trans (hy.small m)

/-- The same finite k controls all positions in the signed colour
step. The column v here is in the comoving, undisplaced coordinates. -/
theorem PulseColourApprox.defect {S : Sectors x.H} {w : SplittingWindows N c}
    {U : Fin 2 → ℕ → ℕ → Op x.H} {T : ℕ → Fin 2 → (wickDomain S c →ₗ[ℂ] x.H.E)}
    (h : PulseColourApprox S w U T) (A : ℕ → ℝ) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, ∀ i {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
      (S.fock c.hbar).energy.graphBound (pulseCutOrder j) v (B*(L^(181/200:ℝ))^(pulseCutOrder j)) →
      ∀ {y}, PulseCentre c L A y → ∀ {X g : Amp}, X = dilate L (L • toAmp c y) →
      ∀ {r Q E B₁ : ℝ}, 0 ≤ E →
      (S.fock (L*c.hbar)).energy.graphBound 1 (S.scaling L v) B₁ →
      PulseWickShift S c (T M i) L X g r Q E →
      IdealColourFiniteDefect S (idealColourFinitePrefix w S U i M k)
        (L*c.hbar) (-1/c.hbar) X g (S.scaling L v) r Q
        (E*B₁ + |-1/c.hbar| * (2*(L^(-(j:ℝ))*B))) := by
  filter_upwards [h A j, eventually_ge_atTop (1:ℝ)] with L hL h₁
  intro M
  filter_upwards [hL M] with k hk
  intro i v B hv hTop y hy X g hX r Q E B₁ hE hGraph hShift
  have hLeft := hk i hv hTop (pulseCentre_zero h₁ hy)
  have hRight := hk i hv hTop hy
  simp only [toAmp_zero, smul_zero, S.displacement_zero] at hLeft
  simp only [S.scaling_displacement (zero_lt_one.trans_le h₁) (line_valid hy.amplitude L), ← hX] at hRight
  obtain ⟨ha, hA⟩ := hLeft
  obtain ⟨hb, hB⟩ := hRight
  intro z u hz hu
  exact pulseWickShift_change S c _ _ hShift ha hb hA hB hGraph hE hz hu

end QG.Scalar.Dynamics.Radiation
