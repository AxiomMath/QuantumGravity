import QG.Scalar.Fields.Newton.Angular.HighAngularFactors
import QG.Scalar.Fields.Newton.Angular.HighAngularGradient
import QG.Scalar.Fields.Newton.Angular.HighAngularWord
import QG.Scalar.Fields.Newton.Angular.HighRowEstimate
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.ReadingJetWords

/-! Spatial word bounds for the mass-weighted angular correction. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_smul lower_X x_add x_smul xNorm_add_le xNorm_nonneg xNorm_smul)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private vectorField_norm_le_xNorm_one from QG.Scalar.Fields.Newton.Angular.HighAngularWord

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private abbrev E := ↥freeSpace

private theorem angular_point_smul_add (a b : ℝ) {u v : Amp} (hu : X 2 u) (hv : X 2 v) :
    newtonPoint (a • u + b • v) = a • newtonPoint u + b • newtonPoint v := by
  rw [newton_point_add (x_smul a hu) (x_smul b hv)]
  simp only [newtonPoint, coordinates_smul a hu, coordinates_smul b hv, map_smul]

private theorem angular_point_weak {u : Amp} (hu : X 2 u) :
    weakNorm (newtonPoint u) = xNorm 0 u := by
  rw [newton_point_eq hu, weakNorm_physical, xNorm_zero_eq_normAmp]

/-- The scalar multiple of the differentiated base cancels against the principal
linearization, leaving the cutoff gradient and its derivative in the same band. -/
theorem high_angular_words {m : ℕ} (hm : 6 ≤ m) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {s K : ℝ}, 1 ≤ s → |s * K| ≤ B →
      ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ 1 → s * xNorm 0 y ^ 2 ≤ B →
      ∀ {g : E → ℝ}, NewtonKernelPair g → ContDiff ℝ ∞ (newtonGradient g) →
      ∀ N : ℕ, g ∘ newtonCut N = g →
      ∀ {q : ℝ}, 0 ≤ q → (1 + (N : ℝ)) ^ (m + 1) * q ≤ xNorm 0 y ^ 4 →
        (∀ k ≤ 3, ∀ v : Fin k → E, (∀ i, weakNorm (v i) ≤ 1) →
          |iteratedFDeriv ℝ k g (newtonPoint y) v| ≤ q) →
        HighRowWords m y C (newtonGradient (fun z => p (s * strongFree z) * (K * g z))) := by
  obtain ⟨A, hA, hPrices⟩ := high_angular_factors_bound hp hB
  refine ⟨4 * A, by positivity, ?_⟩
  intro s K hs hSK y hy hTop hScale g hg hSmooth N hCut q hq hBand hTests
  let x := newtonPoint y
  let d := xNorm 0 y
  let M := xNorm m y
  let R := 1 + (N : ℝ)
  let α (z : E) := s * K * deriv p (s * strongFree z) * g z
  let β (z : E) := K * p (s * strongFree z)
  have hd₀ : 0 ≤ d := xNorm_nonneg _ _
  have hM₀ : 0 ≤ M := xNorm_nonneg _ _
  have hdM : d ≤ M := (lower_X (Nat.zero_le m) (hy m)).2
  have hd₁ : d ≤ 1 := hdM.trans hTop
  have hR : 1 ≤ R := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hdFourth_le_sq : d ^ 4 ≤ d ^ 2 := by
    rw [show d ^ 4 = d ^ 2 * d ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg d) (pow_le_one₀ hd₀ hd₁)
  have hdMd : d ^ 4 ≤ M * d := hdFourth_le_sq.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hdM hd₀)
  have hdFourth_le_top_sq : d ^ 4 ≤ M ^ 2 := hdFourth_le_sq.trans (pow_le_pow_left₀ hd₀ hdM 2)
  have hdFourth_le_top : d ^ 4 ≤ M := hdFourth_le_top_sq.trans (by
    rw [pow_two]
    exact mul_le_of_le_one_right hM₀ hTop)
  have hBudget (k : ℕ) (hk : k ≤ m + 1) : R ^ k * q ≤ d ^ 4 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hk) hq).trans hBand
  have hq₄ : q ≤ d ^ 4 := by simpa only [pow_zero, one_mul] using hBudget 0 (Nat.zero_le _)
  have hxweak : weakNorm x = d := angular_point_weak (hy 2)
  have hTest₀ : |g x| ≤ q := by
    simpa only [iteratedFDeriv_zero_apply] using hTests 0 (by omega) Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨hWeak, hWeakD, _⟩ := high_angular_gradient_weak hg hSmooth x hq hTests
  obtain ⟨hCutW, hCutD, _⟩ := high_angular_gradient_cut hg hSmooth N hCut x
  obtain ⟨w, hw, hwPoint', hwNorm, _⟩ := high_angular_word N _ hCutW
  have hwPoint : newtonPoint w = newtonGradient g x := (newton_point_eq (hw 2)).trans hwPoint'
  have hwBand (i : ℕ) (hi : i ≤ m + 1) : xNorm i w ≤ d ^ 4 :=
    (hwNorm i).trans ((mul_le_mul_of_nonneg_left hWeak (by positivity : 0 ≤ R ^ i)).trans (hBudget i hi))
  obtain ⟨hGrad, hLin⟩ := high_angular_factors hp hg hSmooth s K
  obtain ⟨hα, hβ, hDer⟩ := hPrices hg hs hSK x
    (by rw [hxweak]; exact hd₁) (by rw [hxweak]; exact hScale)
    (by rw [hxweak]; exact hTest₀.trans hq₄) (by rw [hxweak]; exact hWeak.trans hq₄)
  have hαM : |α x| ≤ A * M := hα.trans
    (mul_le_mul_of_nonneg_left (hxweak.le.trans hdM) hA.le)
  let fRep : Amp := α x • y + β x • w
  have hfRep : SmoothEnergy fRep := fun i => x_add (x_smul _ (hy i)) (x_smul _ (hw i))
  have hfPoint : newtonPoint fRep =
      newtonGradient (fun z => p (s * strongFree z) * (K * g z)) x := by
    rw [show fRep = α x • y + β x • w from rfl,
      angular_point_smul_add _ _ (hy 2) (hw 2), hwPoint, hGrad]
  have hfNorm (i : ℕ) : xNorm i fRep ≤ |α x| * xNorm i y + |β x| * xNorm i w := by
    refine (xNorm_add_le (x_smul (α x) (hy i)) (x_smul (β x) (hw i))).trans_eq ?_
    rw [xNorm_smul _ (hy i), xNorm_smul _ (hw i)]
  refine ⟨fRep, hfRep, hfPoint, ?_, ?_, ?_⟩
  · calc
      _ ≤ |α x| * d + |β x| * xNorm 0 w := hfNorm 0
      _ ≤ (A * M) * d + A * (M * d) := add_le_add
        (mul_le_mul_of_nonneg_right hαM hd₀)
        (mul_le_mul hβ ((hwBand 0 (Nat.zero_le _)).trans hdMd) (xNorm_nonneg _ _) hA.le)
      _ = 2 * (A * M * d) := by ring
      _ ≤ 4 * (A * M * d) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ |α x| * M + |β x| * xNorm m w := hfNorm m
      _ ≤ (A * M) * M + A * M ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_right hαM hM₀)
        (mul_le_mul hβ ((hwBand m (Nat.le_succ _)).trans hdFourth_le_top_sq) (xNorm_nonneg _ _) hA.le)
      _ = 2 * (A * M ^ 2) := by ring
      _ ≤ 4 * (A * M ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · intro n hn a
    let u := spatialWord a y
    let v := newtonPoint u
    have hu : SmoothEnergy u := smooth_spatialWord hy a
    have hv : weakNorm v ≤ M := by
      rw [show weakNorm v = xNorm 0 u from angular_point_weak (hu 2)]
      exact (spatialWord_bound 0 a (hy (0 + n))).2.trans
        (lower_X (by omega : 0 + n ≤ m) (hy m)).2
    let α₁ := fderiv ℝ α x v
    let β₁ := fderiv ℝ β x v
    have hα₁ : |α₁| ≤ A * M := (hDer v).1.trans (mul_le_mul_of_nonneg_left hv hA.le)
    have hβ₁ : |β₁| ≤ A * M := (hDer v).2.trans (mul_le_mul_of_nonneg_left hv hA.le)
    obtain ⟨t, ht, htPoint', htNorm, _⟩ := high_angular_word N _ (hCutD v)
    have htPoint : newtonPoint t = fderiv ℝ (newtonGradient g) x v :=
      (newton_point_eq (ht 2)).trans htPoint'
    have ht₁ : xNorm 1 t ≤ M ^ 2 := calc
      _ ≤ R ^ 1 * weakNorm (fderiv ℝ (newtonGradient g) x v) := htNorm 1
      _ ≤ R ^ 1 * (q * weakNorm v) :=
        mul_le_mul_of_nonneg_left (hWeakD v) (by positivity)
      _ = (R ^ 1 * q) * weakNorm v := by ring
      _ ≤ d ^ 4 := (mul_le_mul_of_nonneg_left (hv.trans hTop) (by positivity)).trans
        (by rw [mul_one]; exact hBudget 1 (by omega))
      _ ≤ _ := hdFourth_le_top_sq
    let l : Amp := (α₁ • y + α x • u) + (β₁ • w + β x • t)
    have hl : SmoothEnergy l := fun i =>
      x_add (x_add (x_smul _ (hy i)) (x_smul _ (hu i)))
        (x_add (x_smul _ (hw i)) (x_smul _ (ht i)))
    refine ⟨l, hl, ?_, ?_⟩
    · rw [show l = (α₁ • y + α x • u) + (β₁ • w + β x • t) from rfl,
        newton_point_add (x_add (x_smul _ (hy 2)) (x_smul _ (hu 2)))
          (x_add (x_smul _ (hw 2)) (x_smul _ (ht 2))),
        angular_point_smul_add _ _ (hy 2) (hu 2),
        angular_point_smul_add _ _ (hw 2) (ht 2), hwPoint, htPoint, hLin]
    · let z := spatialWord a w
      have hz : SmoothEnergy z := smooth_spatialWord hw a
      have hz₁ : xNorm 1 z ≤ M ^ 2 :=
        (spatialWord_bound 1 a (hw (1 + n))).2.trans ((hwBand (1 + n) (by omega)).trans hdFourth_le_top_sq)
      have hCancel : spatialWord a fRep - l =
          β x • z - (α₁ • y + (β₁ • w + β x • t)) := by
        dsimp only [fRep, l, u, z]
        rw [spatialWord_add, spatialWord_smul, spatialWord_smul]
        abel
      rw [hCancel]
      have hZ := x_smul (β x) (hz 1)
      have hY := x_smul α₁ (hy 1)
      have hW := x_smul β₁ (hw 1)
      have hT := x_smul (β x) (ht 1)
      have hZbound : xNorm 1 (β x • z) ≤ A * M ^ 2 := by
        rw [xNorm_smul _ (hz 1)]
        exact mul_le_mul hβ hz₁ (xNorm_nonneg _ _) hA.le
      have hYbound : xNorm 1 (α₁ • y) ≤ A * M ^ 2 := by
        rw [xNorm_smul _ (hy 1)]
        exact (mul_le_mul hα₁ (lower_X (by omega : 1 ≤ m) (hy m)).2 (xNorm_nonneg _ _)
          (mul_nonneg hA.le hM₀)).trans_eq (by ring)
      have hWbound : xNorm 1 (β₁ • w) ≤ A * M ^ 2 := by
        rw [xNorm_smul _ (hw 1)]
        exact (mul_le_mul hβ₁ ((hwBand 1 (by omega)).trans hdFourth_le_top) (xNorm_nonneg _ _)
          (mul_nonneg hA.le hM₀)).trans_eq (by ring)
      have hTbound : xNorm 1 (β x • t) ≤ A * M ^ 2 := by
        rw [xNorm_smul _ (ht 1)]
        exact mul_le_mul hβ ht₁ (xNorm_nonneg _ _) hA.le
      calc
        _ ≤ xNorm 1 (β x • z - (α₁ • y + (β₁ • w + β x • t))) :=
          vectorField_norm_le_xNorm_one (x_sub hZ (x_add hY (x_add hW hT)))
        _ ≤ xNorm 1 (β x • z) + (xNorm 1 (α₁ • y) + (xNorm 1 (β₁ • w) + xNorm 1 (β x • t))) :=
          (xNorm_sub_le_add hZ (x_add hY (x_add hW hT))).trans
            (add_le_add le_rfl ((xNorm_add_le hY (x_add hW hT)).trans
              (add_le_add le_rfl (xNorm_add_le hW hT))))
        _ ≤ A * M ^ 2 + (A * M ^ 2 + (A * M ^ 2 + A * M ^ 2)) :=
          add_le_add hZbound (add_le_add hYbound (add_le_add hWbound hTbound))
        _ = _ := by ring

end QG.Scalar.Fields
