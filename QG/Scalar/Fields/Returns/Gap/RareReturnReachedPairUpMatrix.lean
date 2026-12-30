import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairDown

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private cartesianShellContact physicalSymmetry_matrix from
  QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph

variable {H : Hilbert}

private theorem reachedPair_activeCount (S : Sectors H) {B : Set Space3}
    (hB : MeasurableSet B) {a : H.E} (ha : ∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0) :
    ((relativeEntry_countBandNumber B hB).spectral S).P (Iio (3 : ℝ)) a = a := by
  let N := relativeEntry_countBandNumber B hB
  change (N.spectral S).P (Iio (3 : ℝ)) a = a
  apply S.ext
  intro n
  have hEvent := N.spectral_event S (Iio (3 : ℝ)) measurableSet_Iio n a
  by_cases hn : n = 2
  · subst n
    filter_upwards [hEvent] with k hk
    rw [hk]
    have hCount : N.value 2 k ∈ Iio (3 : ℝ) := by
      change (∑ j : Fin 2, if k j ∈ B then (1 : ℝ) else 0) < 3
      rw [Fin.sum_univ_two]
      split <;> split <;> norm_num
    rw [ite_eq_left hCount]
  · filter_upwards [hEvent, ha n hn] with k hk hz
    simp only [hk, hz, Pi.zero_apply, ite_self]

private theorem reachedPair_projectedShell_plane {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1) (hF₁ : F 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave 3 x) (S.wave 2 y) p ∂relativeEntry_wickShellMeasure 1
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + star (K v u))) ∧
      ∀ {a : H.E}, (∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0) →
        countNumberSector S 3 (M a) =
          countNumberSector S 3 (Q (wickVertexDyadic_physicalSymmetry S L (Q a))) := by
  intro Q M
  let e := c.hbar/(24*s*ℓ)
  have he : 0 < e := div_pos c.quantum (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (D/e)
  have hk' : D < e*((k : ℝ)+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hk.trans_le (by linarith))
  let G (a : ℕ) : ℝ := if a ≤ k then 1 else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by unfold G; split <;> norm_num
  have hCapG (a : ℕ) (ha : k < a) : G a = 0 := ite_eq_right (not_le_of_gt ha)
  have hOne (a : ℕ) (ha : (a : ℝ) < (k : ℝ)) : G a = 1 :=
    ite_eq_left (Nat.cast_le.mp ha.le)
  obtain ⟨_, _, hRef⟩ := wickVertexDyadic_windowOperator C c R hρ hρ₀ hρ₁
  obtain ⟨V, _, hV, _⟩ := hRef hs hℓ I hI hCover S hD k G hG hCapG
    (div_le_div_of_nonneg_right hC₁ hs.le) (div_le_div_of_nonneg_right hC₂ (sq_nonneg s))
  have hk₁ : 1 ≤ k := by
    have hRatio : 0 ≤ D/e := div_nonneg hD he.le
    have hk₀ : (0 : ℝ) < (k : ℝ) := hRatio.trans_lt hk
    have hkPos : 0 < k := by exact_mod_cast hk₀
    omega
  have hEq (a : ℕ) (ha : (a : ℝ) < 2) : F a = G a := by
    have ha' : a < 2 := by exact_mod_cast ha
    have hCase : a = 0 ∨ a = 1 := by omega
    rcases hCase with rfl | rfl
    · simpa [G] using hF₀
    · simpa [G, hk₁] using hF₁
  obtain ⟨hDefect, _, _, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap k
    F G hF hG hCap hCapG (threshold := 2) hEq D (C₁/s) (C₂/s^2) U V hU hV
  obtain ⟨L, hL, hBlock⟩ := wickVertexDyadic_projectedReferencePlane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S 1 k G hG hCapG (k : ℝ) hOne hC₁ hC₂ D hk' V hV
  refine ⟨L, hL, ?_⟩
  intro a ha
  have ha' : countNumberSector S 2 a = a := rareReturn_ordered_physical_pure S 2 ha
  let B := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have hB : MeasurableSet B := measurableSet_Icc.preimage continuous_norm.measurable
  have hP := reachedPair_activeCount S hB ha
  have hDefectA := DFunLike.congr_fun hDefect a
  simp only [ContinuousLinearMap.comp_apply, show (2 : ℝ) + 1 = 3 by norm_num] at hDefectA
  change (M - wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (V + V.adjoint))
    (((relativeEntry_countBandNumber B hB).spectral S).P (Iio (3 : ℝ)) a) = 0 at hDefectA
  rw [hP, sub_apply, sub_eq_zero] at hDefectA
  rw [hDefectA]
  have h := DFunLike.congr_fun (hBlock 3 2 (Or.inl ⟨rfl, rfl⟩)) a
  simp only [ContinuousLinearMap.comp_apply, ha'] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
/-- The actual upward block on a pair has the projected Cartesian
one-spectator matrix. Agreement with the reference count window uses
the first two profile values. Both spectral averages are already
included in the literal projected shell on the left. -/
theorem rareReturn_reachedPair_projectedShell_matrix {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0) (hF₀ : F 0 = 1) (hF₁ : F 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {D : ℝ} (hD : 0 ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    (a u : H.E) (ha : ∀ n, n ≠ 2 → S.wave n a =ᵐ[volume] 0) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (U + U.adjoint)
    let K (x y : H.E) := ∫ p, cartesianShellContact c R ρ ℓ s
      (S.wave 3 x) (S.wave 2 y) p ∂relativeEntry_wickShellMeasure 1
    let P (x y : H.E) := (Real.sqrt s : ℂ) * (K x y + star (K y x))
    let A (x y : H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm x)
      ((wickVertexDyadic_physicalRotation S g).symm y) ∂rotationHaar
    let B (x y : H.E) := (A x y + A (S.sign x) (S.sign y)) / 2
    let x := Q (countNumberSector S 3 u)
    let y := Q a
    ⟪countNumberSector S 3 u, M a⟫_ℂ = (B x y - star (B (S.mate x) (S.mate y))) / 2 := by
  intro Q M K P A B x y
  obtain ⟨L,hL,hEval⟩ := reachedPair_projectedShell_plane C c R hρ hρ₀ hρ₁
    hs hℓ I hI hCover S cap F hF hCap hF₀ hF₁ hC₁ hC₂ hD U hU
  have hP (u v : H.E) : ⟪u, L v⟫_ℂ = P u v := by
    have hK (x y : H.E) :
        (∫ p : RegularWickShellCoordinates 1, wickVertexShellFramedKernel (m := 1) C c R ρ ℓ s I
          (S.wave 3 x) (S.wave 2 y) p ∂relativeEntry_wickShellMeasure 1) = K x y :=
      integral_congr_ae (rareReturn_framedShell_cartesianContact (m := 1) C c R ρ hρ₀ hρ₁
        (by linarith : 0 < ℓ) hs I hCover (S.wave 3 x) (S.wave 2 y))
    simpa only [hK] using hL u v
  have hQ : Q.adjoint = Q := (S.fock c.hbar).energy.symm (Iic D) measurableSet_Iic
  let P₃ := countNumberSector S 3
  have hMove (u v : H.E) : ⟪P₃ u,v⟫_ℂ = ⟪u,P₃ v⟫_ℂ := by
    simpa only [P₃, countNumberSector_adjoint] using P₃.adjoint_inner_left v u
  calc
    _ = ⟪u, P₃ (M a)⟫_ℂ := hMove u (M a)
    _ = ⟪u, P₃ (Q (wickVertexDyadic_physicalSymmetry S L y))⟫_ℂ :=
      congrArg (fun z : H.E => ⟪u,z⟫_ℂ) (hEval ha)
    _ = ⟪x, wickVertexDyadic_physicalSymmetry S L y⟫_ℂ := by
      rw [← hMove, ← Q.adjoint_inner_left, hQ]
    _ = _ := physicalSymmetry_matrix S L P hP x y


end QG.Scalar.Fields
