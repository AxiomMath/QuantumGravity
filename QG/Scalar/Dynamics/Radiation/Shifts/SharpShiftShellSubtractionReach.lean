import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionWeight

/-! Exact support and weighted bounds on the pieces reached by a
finite total-energy interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

open private spectral_partition_parseval project_unitary_of_inverse_on
  from QG.Scalar.Integration.Splitting.RegisteredColourPartition
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private conversion_spectral_hasSum conversion_patch_inverse conversion_commute_inverse
  conversionBoundaryCells conversionBoundaryCells_laws from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch
open private outerDyadicBoundary_succ from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private shell_subtraction_weight_trans from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionWeight

private theorem shell_subtraction_partition_reach {H : Hilbert} (E : Spectrum H)
    (I : ℕ → Set ℝ) (hI : ∀ j, MeasurableSet (I j))
    (hApart : Pairwise fun j k => Disjoint (I j) (I k)) (hCover : (⋃ j, I j) = univ)
    (U : Unitary H H) (W : Op H) (hW : ∀ j, Function.Commute (E.P (I j)) W)
    (F : ℕ → Unitary H H)
    (hOn : ∀ j v, U (E.P (I j) v) = F j (E.P (I j) v))
    (hRed : ∀ j, Function.Commute (E.P (I j)) (F j))
    {J J' : Set ℝ} (hJ : MeasurableSet J) (hJ' : MeasurableSet J') (hJJ' : J ⊆ J')
    {L : ℝ} (hL : 1 ≤ L)
    (hLocal : ∀ j, (I j ∩ J).Nonempty →
      F j = LinearIsometryEquiv.refl ℂ H.E ∨
        (I j ⊆ J' ∧ ∀ v, ‖W (F j v)‖ ≤ L * ‖W v‖ ∧ ‖W ((F j).symm v)‖ ≤ L * ‖W v‖))
    (v : H.E) (hv : E.P J v = v) :
    (E.P J' (U v) = U v ∧ ‖W (U v)‖ ≤ L * ‖W v‖) ∧
      (E.P J' (U.symm v) = U.symm v ∧ ‖W (U.symm v)‖ ≤ L * ‖W v‖) := by
  have hInv := conversion_patch_inverse hOn hRed
  have hInvRed j := conversion_commute_inverse _ _ (hRed j)
  have hLift (G : Unitary H H) (A : ℕ → Unitary H H)
      (hG : ∀ j u, G (E.P (I j) u) = A j (E.P (I j) u))
      (hGInv : ∀ j u, G.symm (E.P (I j) u) = (A j).symm (E.P (I j) u))
      (hARed : ∀ j, Function.Commute (E.P (I j)) (A j))
      (hPrice : ∀ j, (I j ∩ J).Nonempty →
        A j = LinearIsometryEquiv.refl ℂ H.E ∨ (I j ⊆ J' ∧ ∀ v, ‖W (A j v)‖ ≤ L * ‖W v‖)) :
      E.P J' (G v) = G v ∧ ‖W (G v)‖ ≤ L * ‖W v‖ := by
    have hEach (j : ℕ) : E.P J' (G (E.P (I j) v)) = G (E.P (I j) v) ∧
        ‖W (G (E.P (I j) v))‖ ≤ L * ‖W (E.P (I j) v)‖ := by
      rw [hG j]
      by_cases hHit : (I j ∩ J).Nonempty
      · rcases hPrice j hHit with hId | ⟨hReach, hWeight⟩
        · rw [hId]
          change E.P J' (E.P (I j) v) = E.P (I j) v ∧
            ‖W (E.P (I j) v)‖ ≤ L * ‖W (E.P (I j) v)‖
          have hProd : E.P J' * E.P (I j) * E.P J = E.P (I j) * E.P J := by
            rw [mul_assoc, ← E.inter _ _ (hI j) hJ, ← E.inter _ _ hJ' ((hI j).inter hJ),
              inter_eq_right.mpr (inter_subset_right.trans hJJ')]
          exact ⟨by
              have he := DFunLike.congr_fun hProd v
              change E.P J' (E.P (I j) (E.P J v)) = E.P (I j) (E.P J v) at he
              rwa [hv] at he,
            le_mul_of_one_le_left (norm_nonneg _) hL⟩
        · have hFix : E.P (I j) (A j (E.P (I j) v)) = A j (E.P (I j) v) :=
            (hARed j _).trans (congrArg (A j)
              (outer_projection_of_subset E (hI j) (hI j) Subset.rfl v))
          exact ⟨by
            have hSub := outer_projection_of_subset E (hI j) hJ' hReach (A j (E.P (I j) v))
            rwa [hFix] at hSub, hWeight _⟩
      · have hZero : E.P (I j) v = 0 := by
          rw [← hv]
          change (E.P (I j) * E.P J) v = 0
          rw [← E.inter _ _ (hI j) hJ, Set.not_nonempty_iff_eq_empty.mp hHit]
          exact (lawZero E MeasurableSet.empty v).mp measure_empty
        rw [hZero, map_zero, map_zero, map_zero, norm_zero, mul_zero]
        exact ⟨rfl, le_rfl⟩
    have hs := (conversion_spectral_hasSum E I hI hApart hCover v).mapL (unitaryOp G)
    refine ⟨((hs.mapL (E.P J')).congr_fun (fun j => (hEach j).1.symm)).unique hs, ?_⟩
    have hTerm (j : ℕ) : ‖E.P (I j) (W (G v))‖ ^ 2 ≤ L^2 * ‖E.P (I j) (W v)‖ ^ 2 := by
      have hP := project_unitary_of_inverse_on (E.symm (I j) (hI j)).adjoint_eq G (A j) (hGInv j) v
      rw [hW j (G v), hP, hARed j v, ← hG j, hW j v, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hEach j).2 2
    have hOut := spectral_partition_parseval E I hI hApart hCover (W (G v))
    have hIn := (spectral_partition_parseval E I hI hApart hCover (W v)).mul_left (L^2)
    have hSum := hOut.summable.tsum_le_tsum hTerm hIn.summable
    rw [hOut.tsum_eq, hIn.tsum_eq, ← mul_pow] at hSum
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity [zero_le_one.trans hL])).mp hSum
  refine ⟨hLift U F hOn hInv hRed ?_, hLift U.symm (fun j => (F j).symm) hInv hOn hInvRed ?_⟩
  · intro j hj
    exact (hLocal j hj).imp id (fun ⟨hR, hP⟩ => ⟨hR, fun v => (hP v).1⟩)
  · intro j hj
    exact (hLocal j hj).imp (fun he => by rw [he]; rfl) (fun ⟨hR, hP⟩ => ⟨hR, fun v => (hP v).2⟩)

/-- Only intervals whose parent slab or boundary meets the specified
laboratory annulus enter the weighted form estimate. -/
def ShellSubtractionReachedInterval (B a b : ℝ) (I : Set ℝ) : Prop :=
  (∃ j, I = rareReturn_outerDyadicSlab B j ∧ (I ∩ Icc a b).Nonempty) ∨
    ∃ j, (rareReturn_outerDyadicBoundaryWindow B j ∩ Icc a b).Nonempty ∧
      (I = rareReturn_outerDyadicBoundaryWindow B j ∨
       I = rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j ∨
       I = rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j+1))

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- The weight bound for both signs tests only slabs and boundary
windows meeting the annulus enlarged by the first three applications. -/
theorem shell_subtraction_reached_weighted_propagation
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    (W : Op completedHilbert)
    (hW : ∀ I, MeasurableSet I → Function.Commute ((base c).F.energy.P I) W)
    {a b L : ℝ} (ha : 8*B < a) (hL : 0 ≤ L)
    (hForm : ∀ i {I : Set ℝ}, ShellSubtractionReachedInterval B (a/8) (8*b) I →
      ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
        ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
          |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2)
    (v : completedHilbert.E) (hv : (base c).F.energy.P (Icc a b) v = v) :
    let F := (Real.exp (L * |-1 / c.hbar|))^8
    ‖W (V v)‖ ≤ F * ‖W v‖ ∧ ‖W (V.symm v)‖ ≤ F * ‖W v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let t := -1 / c.hbar
  let R := Real.exp (L * |t|)
  have hR : 1 ≤ R := Real.one_le_exp (mul_nonneg hL (abs_nonneg _))
  have hR₀ := zero_le_one.trans hR
  have hLocal (i : Bool) {I : Set ℝ} (hI : ShellSubtractionReachedInterval B (a/8) (8*b) I)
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
          |(⟪W z,W w⟫_ℂ).re| ≤ L * ‖W z‖^2 := by
        obtain ⟨n, _, _, hn⟩ := (show z ∈ collisionCore (base c) from hz)
        obtain ⟨y, hy, _, _⟩ := g.step n z hz hn
        rw [← ((g.stone.2 z y).mpr hy).unique hw]
        exact hForm i hI g z hz y hy
      simpa only [G, hσ, R] using radialCore_norm_le G g.stone g.core W hL hCore σ u
    exact ⟨hFlow τ hτ, by rw [g.inverse]; exact hFlow (-τ) ((abs_neg _).trans hτ)⟩
  obtain ⟨hI, hIApart, hICover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hCells, hJApart, hJCover⟩ := conversionBoundaryCells_laws hB
  have hColour (i : Bool) (U : Unitary completedHilbert completedHilbert)
      (hU : Installed c s visible first stage (K i) near (T i) (2*C) B U)
      {q r : ℝ} (hq : a/4 ≤ q) (hr : r ≤ 4*b) (hr₀ : 0 ≤ r)
      (u : completedHilbert.E) (hu : E.P (Icc q r) u = u) :
      (E.P (Icc (q/4) (4*r)) (U u) = U u ∧ ‖W (U u)‖ ≤ R^4 * ‖W u‖) ∧
        (E.P (Icc (q/4) (4*r)) (U.symm u) = U.symm u ∧ ‖W (U.symm u)‖ ≤ R^4 * ‖W u‖) := by
    obtain ⟨D, G, S, X, hS, rfl, hGraph, hOff, hOn⟩ := hU
    let J : ℕ → Unitary completedHilbert completedHilbert
      | 0 => LinearIsometryEquiv.refl ℂ completedHilbert.E
      | j+1 => D.boundary j t
    have hXOn : ∀ j w, X (E.P (conversionBoundaryCells B j) w) = J j (E.P (conversionBoundaryCells B j) w) := by
      rintro (_ | j)
      · exact hOff
      · exact hOn j
    have hXRed : ∀ j, Function.Commute (E.P (conversionBoundaryCells B j)) (J j) := by
      rintro (_ | j)
      · exact fun _ => rfl
      · exact D.boundary_reduce hB j t
    have hSlab {p q : ℝ} (hp : a/8 ≤ p) (hq : q ≤ 8*b) (hq₀ : 0 ≤ q)
        (w : completedHilbert.E) (hw : E.P (Icc p q) w = w) :=
      shell_subtraction_partition_reach E _ hI hIApart hICover (S t) W (fun j => hW _ (hI j))
        (fun j => (D.slab j).flow t) (D.slab_apply hB hS hGraph t)
        (fun j => ((D.slab j).support (hI j)).2 t)
        measurableSet_Icc measurableSet_Icc
        (Icc_subset_Icc (show p/2 ≤ p by linarith [hB]) (show q ≤ 2*q by linarith)) hR
        (fun j hHit => by
          have hLarge := hHit.mono (inter_subset_inter_right _ (Icc_subset_Icc hp hq))
          refine Or.inr ⟨?_, hLocal i (Or.inl ⟨j, rfl, hLarge⟩) (D.slab j) t rfl⟩
          obtain ⟨e, he, he₀, he₁⟩ := hHit
          cases j with
          | zero =>
            have heB : e < B := he
            have hBad : B < p := by linarith
            exact (heB.not_ge (hBad.le.trans he₀)).elim
          | succ j =>
            intro z hz
            have he' : e ∈ Ico (rareReturn_outerDyadicBoundary B j)
                (rareReturn_outerDyadicBoundary B (j+1)) := he
            have hz' : z ∈ Ico (rareReturn_outerDyadicBoundary B j)
                (rareReturn_outerDyadicBoundary B (j+1)) := hz
            rw [outerDyadicBoundary_succ] at he' hz'
            exact ⟨by linarith [he'.2, hz'.1], by linarith [he'.1,hz'.2]⟩)
        w hw
    have hR3 : 1 ≤ R*R*R := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR hR) hR
    have hBoundary {p q : ℝ} (hp : a/8 ≤ p) (hq : q ≤ 8*b) (hq₀ : 0 ≤ q)
        (w : completedHilbert.E) (hw : E.P (Icc p q) w = w) :=
      shell_subtraction_partition_reach E _ hCells hJApart hJCover X W (fun j => hW _ (hCells j))
        J hXOn hXRed measurableSet_Icc measurableSet_Icc
        (Icc_subset_Icc (show p/2 ≤ p by linarith [hB]) (show q ≤ 2*q by linarith)) hR3
        (fun j hHit => by
          cases j with
          | zero => exact Or.inl rfl
          | succ j =>
            change (rareReturn_outerDyadicBoundaryWindow B j ∩ Icc p q).Nonempty at hHit
            have hLarge := hHit.mono (inter_subset_inter_right _ (Icc_subset_Icc hp hq))
            have hFull := hLocal i (Or.inr ⟨j, hLarge, Or.inl rfl⟩) (D.full j) t rfl
            have hLeft := hLocal i (Or.inr ⟨j, hLarge, Or.inr (Or.inl rfl)⟩) (D.left j) (-t) (abs_neg _)
            have hRight := hLocal i (Or.inr ⟨j, hLarge, Or.inr (Or.inr rfl)⟩) (D.right j) (-t) (abs_neg _)
            have hWeight := shell_subtraction_weight_trans W (mul_nonneg hR₀ hR₀) hR₀
              (shell_subtraction_weight_trans W hR₀ hR₀ hFull hLeft) hRight
            refine Or.inr ⟨?_, hWeight⟩
            obtain ⟨e, he, he₀, he₁⟩ := hHit
            intro z hz
            have hz' : z ∈ rareReturn_outerDyadicBoundaryWindow B j := hz
            simp only [rareReturn_outerDyadicBoundaryWindow, mem_Icc] at he hz'
            exact ⟨by linarith [he.2,hz'.1], by linarith [he.1,hz'.2]⟩)
        w hw
    have hFront := (hBoundary (by linarith [hB] : a/8 ≤ q)
      (by linarith : r ≤ 8*b) hr₀ u hu).1
    have hBack := (hSlab (by linarith [hB] : a/8 ≤ q)
      (by linarith : r ≤ 8*b) hr₀ u hu).2
    have hFront' := (hSlab (by linarith : a/8 ≤ q/2) (by linarith : 2*r ≤ 8*b) (by positivity)
      (X u) hFront.1).1
    have hBack' := (hBoundary (by linarith : a/8 ≤ q/2) (by linarith : 2*r ≤ 8*b) (by positivity)
      ((S t).symm u) hBack.1).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [show q/2/2 = q/4 by ring, show 2*(2*r) = 4*r by ring, LinearIsometryEquiv.trans_apply] using hFront'.1
    · exact (hFront'.2.trans (mul_le_mul_of_nonneg_left hFront.2 hR₀)).trans_eq (by ring)
    · simpa only [show q/2/2 = q/4 by ring, show 2*(2*r) = 4*r by ring, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply] using hBack'.1
    · exact (hBack'.2.trans (mul_le_mul_of_nonneg_left hBack.2 (by positivity))).trans_eq (by ring)
  obtain ⟨U₀, U₁, rfl, h₀, h₁⟩ := h.ordered
  have ha₀ : a/4 ≤ a := by linarith
  by_cases hb : 0 ≤ b
  · have hb₀ : b ≤ 4*b := by linarith
    have hFirst := (hColour false U₀ h₀ ha₀ hb₀ hb v hv).1
    have hSecond := (hColour true U₁ h₁ le_rfl le_rfl (by positivity) (U₀ v) hFirst.1).1
    have hLast := (hColour true U₁ h₁ ha₀ hb₀ hb v hv).2
    have hPrevious := (hColour false U₀ h₀ le_rfl le_rfl (by positivity) (U₁.symm v) hLast.1).2
    exact ⟨(hSecond.2.trans (mul_le_mul_of_nonneg_left hFirst.2 (by positivity))).trans_eq (by ring),
      (hPrevious.2.trans (mul_le_mul_of_nonneg_left hLast.2 (by positivity))).trans_eq (by ring)⟩
  · change E.P (Icc a b) v = v at hv
    rw [Icc_eq_empty (by linarith [lt_of_not_ge hb]), (lawZero E MeasurableSet.empty v).mp measure_empty] at hv
    rw [← hv]
    simp only [map_zero, norm_zero, mul_zero, le_rfl, and_self]

end QG.Scalar.Dynamics.Radiation
