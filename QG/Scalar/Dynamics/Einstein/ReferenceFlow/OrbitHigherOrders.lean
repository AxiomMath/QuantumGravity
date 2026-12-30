import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherGrowth
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherJets
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitTrackingPath

/-! Uniform higher energy orders on signed arcs. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X x_add xNorm_add_le)
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem orbit_signed_gradient_rep {r D T : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    {f : E → ℝ} {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp}
    (arc : OrbitSignedEquation r D T f x y grad) {s : ℝ} (hs : |s| ≤ T) :
    ∃ g : Amp, SmoothEnergy g ∧ newtonPoint g = newtonGradient f (newtonPoint (y s)) ∧
      xNorm 6 g ≤ D ∧ grad (y s) =ᵐ[volume] y s + g := by
  have hy := (arc.sol.2 s (abs_le.mp hs)).2.1
  obtain ⟨g, hg, hRep, hBound⟩ := (arc.jets.regular hD hr₁).gradient hy
    ((arc.size s hs).trans (half_le_self hr.le))
  have hGrad := (arc.gradient s hs).1 2
  have hSum := x_add (hy 2) (hg 2)
  refine ⟨g, hg, hRep, hBound, Canonical.SmallBranch.ae_eq_of_coordinates_eq hGrad hSum ?_⟩
  have he : newtonPoint (grad (y s)) = newtonPoint (y s + g) := by
    rw [newton_point_add (hy 2) (hg 2), hRep]
    exact (arc.gradient s hs).2
  rw [newton_point_eq hGrad, newton_point_eq hSum] at he
  exact congrArg Subtype.val he

private theorem orbit_signed_speed {r D T : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hD : 0 ≤ D)
    {f : E → ℝ} {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp}
    (arc : OrbitSignedEquation r D T f x y grad) {s : ℝ} (hs : |s| ≤ T) :
    ‖newtonPoint (vectorField (grad (y s)))‖ ≤ 3 * (r/2 + D) := by
  have hy := (arc.sol.2 s (abs_le.mp hs)).2.1
  have hGrad := (arc.gradient s hs).1
  obtain ⟨g, hg, _, hBound, hEq⟩ := orbit_signed_gradient_rep hr hr₁ hD arc hs
  have hSix : xNorm 6 (grad (y s)) ≤ r/2 + D := by
    rw [xNorm_congr hEq]
    exact (xNorm_add_le (hy 6) (hg 6)).trans (add_le_add (arc.size s hs) hBound)
  have hThree := (lower_X (by decide : 3 ≤ 6) (hGrad 6)).2.trans hSix
  obtain ⟨hv, hNorm⟩ := vectorField_bound_of_spatial 2
    (fun j => (spatialAxis_bound 2 j (hGrad 3)).1)
  calc
    _ ≤ xNorm 2 (vectorField (grad (y s))) := newton_point_norm_le hv
    _ ≤ ∑ j : Axis, xNorm 2 (spatialAxis j (grad (y s))) := hNorm
    _ ≤ ∑ _ : Axis, (r/2 + D) := Finset.sum_le_sum fun j _ =>
      (spatialAxis_bound 2 j (hGrad 3)).2.trans hThree
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, show Fintype.card Axis = 3 by rfl]
      norm_num

private theorem orbit_signed_jets {m : ℕ} {r D T C : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hC : 0 ≤ C)
    {f : E → ℝ} {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp}
    (arc : OrbitSignedEquation r D T f x y grad) {s : ℝ} (hs : |s| ≤ T)
    (hSecond : ∀ v w, NewtonJets m (newtonPoint (y s))
      (fun z => fderiv ℝ (fderiv ℝ f) z v w) (C*weakNorm v*weakNorm w)) :
    ∃ A B, NewtonKernelJets 0 (newtonPoint (y s)) f A B 1 ∧
      NewtonKernelJets m (newtonPoint (y s)) f A B C := by
  have hy := (arc.sol.2 s (abs_le.mp hs)).2.1
  have hBall := (arc.size s hs).trans (half_le_self hr.le)
  refine orbit_higher_jets hC arc.jets.pair arc.jets.smooth hSecond (fun v => ?_)
  exact ((arc.jets.estimates hy hBall).2.1 v).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hBall hD).trans hSmall) (weakNorm_nonneg _))

/-- Each fixed initial weighted bound propagates on an eventual common
signed interval with the corresponding pointwise weak Hessian price. -/
theorem orbit_higher_orders {r D T : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hT : 0 ≤ T)
    {f : ℕ → E → ℝ} {x : ℕ → Amp} {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hArc : ∀ᶠ n in atTop, OrbitSignedEquation r D T (f n) (x n) (y n) (grad n) ∧
      (∀ b z, f n (newtonTranslate b z) = f n z))
    (hInitial : ∀ m, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n 0) ≤ B)
    (hSecond : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ v w,
      NewtonJets m (newtonPoint (y n s)) (fun z => fderiv ℝ (fderiv ℝ (f n)) z v w)
        (C*weakNorm v*weakNorm w)) :
    ∀ m, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ B := by
  have hBase (m : ℕ) (hm : m ≤ 6) : ∃ B ≥ (0 : ℝ),
      ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ B := by
    refine ⟨r/2, (half_pos hr).le, hArc.mono fun n hn s hs => ?_⟩
    exact (lower_X hm ((hn.1.sol.2 s (abs_le.mp hs)).2.1 6)).2.trans (hn.1.size s hs)
  let V := 3 * (r/2 + D)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hHigh (m : ℕ) (hm : 6 ≤ m) : ∃ B ≥ (0 : ℝ),
      ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (y n s) ≤ B := by
    induction m, hm using Nat.le_induction with
    | base => exact hBase 6 le_rfl
    | succ m hm ih =>
      obtain ⟨P, hP, hPrev⟩ := ih
      obtain ⟨U, hU, hInit⟩ := hInitial (m+1)
      obtain ⟨C, hC, hPrice⟩ := hSecond (m+1)
      obtain ⟨B, hB, bound⟩ := orbit_higher_growth (m := m+1) (by omega) hC hP hU hT hV
      refine ⟨B, hB.le, ?_⟩
      filter_upwards [hArc, hPrev, hInit, hPrice] with n hn hnPrev hnInit hnPrice
      obtain ⟨arc, hInvariant⟩ := hn
      apply bound arc.jets.pair hInvariant arc.sol le_rfl hnInit
      intro s hs
      exact ⟨by simpa only [Nat.add_sub_cancel] using hnPrev s hs,
        (arc.gradient s hs).1 2, (arc.gradient s hs).2, orbit_signed_speed hr hr₁ hD arc hs,
        orbit_signed_jets hr hD hSmall hC arc hs (hnPrice s hs)⟩
  intro m
  by_cases hm : 6 ≤ m
  · exact hHigh m hm
  · exact hBase m (by omega)

private theorem orbit_higher_gradient_bound (m : ℕ) {r D T C P : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    ∃ B ≥ (0 : ℝ), ∀ {f : E → ℝ} {x : Amp} {y : ℝ → Amp} {grad : Amp → Amp},
      OrbitSignedEquation r D T f x y grad → (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {s : ℝ}, |s| ≤ T → xNorm (m + 2) (y s) ≤ P →
      (∀ v w, NewtonJets m (newtonPoint (y s))
        (fun z => fderiv ℝ (fderiv ℝ f) z v w) (C*weakNorm v*weakNorm w)) →
      xNorm m (grad (y s)) ≤ B := by
  classical
  let M := max 1 P
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let price := C * M^(m+1)
  have hPrice : 0 ≤ price := mul_nonneg hC (pow_nonneg hM₀ _)
  let count := ∑ n ∈ Finset.range (m + 1), (Fintype.card (OrderedFinpartition n) : ℝ)
  have hCount : 0 ≤ count := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let bound := D + count * price
  have hBound : 0 ≤ bound := add_nonneg hD (mul_nonneg hCount hPrice)
  refine ⟨P + 4^m * bound, add_nonneg hP (mul_nonneg (by positivity) hBound), ?_⟩
  intro f x y grad arc hInvariant s hs hInput hSecond
  have hy := (arc.sol.2 s (abs_le.mp hs)).2.1
  obtain ⟨g, hg, hRep, hG₆, hEq⟩ := orbit_signed_gradient_rep hr hr₁ hD arc hs
  obtain ⟨A, B, _, hJets⟩ := orbit_signed_jets hr hD hSmall hC arc hs hSecond
  rw [newton_point_eq (hy 2)] at hJets
  rw [newton_point_eq (hg 2), newton_point_eq (hy 2)] at hRep
  have hG : xNorm m g ≤ 4^m * bound := by
    refine (xNorm_bound_of_spatialWord m (y := g) (M := bound) ?_).2
    intro n hn a
    have hWord := (spatialWord_iteratedFDeriv (m := 2) hg a).1
    refine ⟨(lower_X (by decide : 0 ≤ 2) hWord).1, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · rw [spatialWord_zero, ← xNorm_zero_eq_normAmp]
      exact ((lower_X (by decide : 0 ≤ 6) (hg 6)).2.trans hG₆).trans
        (le_add_of_nonneg_right (mul_nonneg hCount hPrice))
    have hChain := newton_gradient_spatial_chain arc.jets.pair arc.jets.smooth hInvariant hy a
    dsimp only at hChain
    rw [← hRep, newton_translate_iteratedFDeriv hg a] at hChain
    have hPartX (p : OrderedFinpartition n) (i : Fin p.length) :
        X 2 (spatialWord (a ∘ p.emb i) (y s)) :=
      (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1
    let v (p : OrderedFinpartition n) (i : Fin p.length) := trialStrongPoint (hPartX p i)
    let term (p : OrderedFinpartition n) :=
      iteratedFDeriv ℝ p.length (newtonGradient f) (trialStrongPoint (hy 2)) (v p)
    have hTerm (p : OrderedFinpartition n) : weakNorm (term p) ≤ price := by
      have hLen := p.length_pos hn₀
      have hLenUpper := p.length_le.trans hn
      let i : Fin p.length := ⟨0, hLen⟩
      have hWordBound (j : Fin p.length) : xNorm 2 (spatialWord (a ∘ p.emb j) (y s)) ≤ M := by
        have hPart := p.partSize_le j
        have hX := spatialWord_bound 2 (a ∘ p.emb j) (hy (2 + p.partSize j))
        exact hX.2.trans (((lower_X (by omega : 2 + p.partSize j ≤ m + 2) (hy (m+2))).2.trans
          hInput).trans (le_max_right _ _))
      have hStrong (j : Fin p.length) : ‖v p j‖ ≤ M :=
        (coordinates_norm_le_xNorm (hPartX p j)).trans (hWordBound j)
      have hWeak : weakNorm (v p i) ≤ M := by
        change weakNorm (trialStrongPoint (hPartX p i)) ≤ M
        rw [weakNorm_physical (hPartX p i)]
        exact (amplitude_norm_of_X (hPartX p i)).2.trans (hWordBound i)
      have hJet := newton_weak_jet arc.jets.pair hJets hLen
        (hLenUpper.trans (Nat.le_succ m)) (v p) i hM₀ (fun j _ => hStrong j)
      calc
        _ ≤ C * M^(p.length - 1) * weakNorm (v p i) := hJet
        _ ≤ C * M^m * M := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) hC) hWeak
          (weakNorm_nonneg _) (mul_nonneg hC (pow_nonneg hM₀ _))
        _ = price := by
          dsimp only [price]
          rw [pow_succ, mul_assoc]
    have hCard : (Fintype.card (OrderedFinpartition n) : ℝ) ≤ count :=
      Finset.single_le_sum (fun k _ => Nat.cast_nonneg (Fintype.card (OrderedFinpartition k)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    rw [← weakNorm_physical hWord, hChain]
    change weakNorm (∑ p, term p) ≤ bound
    calc
      _ ≤ ∑ p, weakNorm (term p) := by unfold weakNorm; rw [map_sum]; exact norm_sum_le _ _
      _ ≤ ∑ _ : OrderedFinpartition n, price := Finset.sum_le_sum fun p _ => hTerm p
      _ = (Fintype.card (OrderedFinpartition n) : ℝ) * price := by simp
      _ ≤ count * price := mul_le_mul_of_nonneg_right hCard hPrice
      _ ≤ bound := le_add_of_nonneg_left hD
  have hYm : xNorm m (y s) ≤ P :=
    (lower_X (by omega : m ≤ m+2) (hy (m+2))).2.trans hInput
  rw [xNorm_congr hEq]
  exact (xNorm_add_le (hy m) (hg m)).trans (add_le_add hYm hG)

/-- Each fixed order of the actual gradient is uniformly bounded on a late
signed arc by applying the weak gradient jets to spatial words. -/
theorem orbit_higher_gradient_orders {r D T : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2) (hT : 0 ≤ T)
    {f : ℕ → E → ℝ} {x : ℕ → Amp} {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hArc : ∀ᶠ n in atTop, OrbitSignedEquation r D T (f n) (x n) (y n) (grad n) ∧
      (∀ b z, f n (newtonTranslate b z) = f n z))
    (hInitial : ∀ m, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (y n 0) ≤ B)
    (hSecond : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → ∀ v w,
      NewtonJets m (newtonPoint (y n s)) (fun z => fderiv ℝ (fderiv ℝ (f n)) z v w)
        (C*weakNorm v*weakNorm w)) :
    ∀ m, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → xNorm m (grad n (y n s)) ≤ B := by
  intro m
  obtain ⟨P, hP, hInput⟩ := orbit_higher_orders hr hr₁ hD hSmall hT hArc hInitial hSecond (m+2)
  obtain ⟨C, hC, hPrice⟩ := hSecond m
  obtain ⟨B, hB, bound⟩ := orbit_higher_gradient_bound m hr hr₁ hD hSmall hC hP (T := T)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hArc, hInput, hPrice] with n hn hnInput hnPrice s hs
  exact bound hn.1 hn.2 hs (hnInput s hs) (hnPrice s hs)

end QG.Scalar.Dynamics.Einstein
