import QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorJets

/-! The original smooth number windows on the actual two-leg operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

open ScalarModel BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields NativeCountPair NativeFractionPairOperator
open NativeTranslatedPairFit NativeStageLeakage NativeCoherentPlane NativeCountJets
open private jetPrice_sum_le from QG.Scalar.Geometry.CalibrationNative.NativeFractionCutoffJets

set_option maxHeartbeats 1500000

/-- The physical smooth-window sandwich has exactly the normalized two-leg
form with the original window applied to each incoming analysis map. -/
theorem native_smooth_pair_sandwich {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} {j : ℕ} (S : Stage s j) {cap : ℝ}
    (hHeadroom : 2 * b.edge j * (r j)^2 ≤ cap) (M : Op x.H)
    {A : RegularCutPairAnalysis x.H (Fin S.count)}
    (hA : CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic cap)) (r j)
      (fun i => dilate (length c (r j)) (S.probe i)) A) :
    let F := NativeAntiWickOperator.sectors x.F
    let T := b.window x.F.number j ((r j)^2)
    let L := length c (r j)
    let U := spatialTranslation F c.hbar
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont F c.hbar) A
    T * Z * T = (L ^ 3)⁻¹ • fractionPairOperator M U (spatialTranslation_cont F c.hbar)
      (fun i k => (A i k).comp T) ∧
    CountPairRealizes F T (r j) (fun i => dilate L (S.probe i)) (fun i k => (A i k).comp T) := by
  have hr : 0 < (r j)^2 := by unfold r; positivity
  rw [← physical_countCap x.F] at hA
  obtain ⟨hEq, hLegs⟩ := smooth_cut (NativeAntiWickOperator.sectors x.F) c.hbar b j hr hHeadroom hA M
  rw [physical_plateau x.F] at hEq hLegs
  exact ⟨by rw [mul_smul_comm, smul_mul_assoc, hEq], hLegs⟩

/-- At each finite plane order, smooth input compression of the normalized
sharp operator costs the smooth-window leakage times the actual pair norm. -/
theorem native_smooth_pair_diagonal_jet {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} {R η : ℝ} {j n : ℕ} (S : Stage s j) (ha : active R j) (hη : 0 < η)
    {y : Amp} {v : Fin n → Amp} (hy : Amplitude (toAmp units y)) (hv : ∀ i, Annular (v i))
    (hMean : rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
      (r j)^2 * (b.edge j - η)) (hMargin : b.edge j ≤ r j * η^2) (he : b.edge j ≤ r j)
    (k : ℕ) (M : Op x.H) (A : RegularCutPairAnalysis x.H (Fin S.count)) :
    let u := fun p : Fin n → ℝ =>
      nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
    let F := NativeAntiWickOperator.sectors x.F
    let T := b.window x.F.number j ((r j)^2)
    let L := length c (r j)
    let Z := (L ^ 3)⁻¹ • fractionPairOperator M (spatialTranslation F c.hbar)
      (spatialTranslation_cont F c.hbar) A
    let B := fun i => jetPrice i (r j) (dirPrice v)
    ‖iteratedFDeriv ℝ k (fun p => (ev (u p) (T * Z * T)).re - (ev (u p) Z).re) 0‖ ≤
      2 * ((L ^ 3)⁻¹ * ∑ i, ∑ q, ‖M‖ * ‖A i q‖ ^ 2) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B i * B (k - i))) * Real.exp (-(R / 128)) := by
  let u := fun p : Fin n → ℝ =>
    nativeVector (x := x) j (native R j (y + ∑ i, p i • toEnergy units (v i)))
  let F := NativeAntiWickOperator.sectors x.F
  let T := b.window x.F.number j ((r j)^2)
  let L := length c (r j)
  let Z := (L ^ 3)⁻¹ • fractionPairOperator M (spatialTranslation F c.hbar)
    (spatialTranslation_cont F c.hbar) A
  let B := fun i => jetPrice i (r j) (dirPrice v)
  let e := Real.exp (-(R / 128))
  have hStage (i : ℕ) := native_stage_jets x b ha hη hy hv hMean hMargin he i
  have hA : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u 0‖ ≤ B i := fun i _ => (hStage i).2.1
  have hLeak : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun p => T (u p) - u p) 0‖ ≤ B i * e :=
    fun i _ => (hStage i).2.2
  obtain ⟨hT, _, hTnorm, _⟩ := plateauWindow_spec b x.F.number j ((r j)^2)
  have hScale : 0 ≤ (L ^ 3)⁻¹ := by
    have hr : 0 < r j := by unfold r; positivity
    have hL : 0 < L := mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
    positivity
  have hNorm : ‖Z‖ ≤ (L ^ 3)⁻¹ * ∑ i, ∑ q, ‖M‖ * ‖A i q‖ ^ 2 := by
    dsimp only [Z]
    rw [norm_smul, Real.norm_of_nonneg hScale]
    exact mul_le_mul_of_nonneg_left (fractionPairOperator_norm_le M _ _ A) hScale
  change ‖iteratedFDeriv ℝ k (fun p => (ev (u p) (T * Z * T)).re - (ev (u p) Z).re) 0‖ ≤ _
  refine (real_sandwich_iteratedFDeriv_le rfl hT.adjoint_eq hTnorm (hStage k).1 0 hA hLeak).trans ?_
  have hBinom (i : ℕ) : (k.choose i : ℝ) * (B i * (B (k-i) * e) + B i * e * B (k-i)) =
      (k.choose i : ℝ) * (B i * B (k-i)) * (2 * e) := by ring
  simp_rw [hBinom, ← Finset.sum_mul]
  have hSum : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B i * B (k-i)) := by
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_nonneg (by positivity) (mul_nonneg ((norm_nonneg _).trans (hA i hi'))
      ((norm_nonneg _).trans (hA (k-i) (Nat.sub_le _ _))))
  calc
    _ ≤ ((L ^ 3)⁻¹ * ∑ i, ∑ q, ‖M‖ * ‖A i q‖ ^ 2) *
        ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B i * B (k-i))) * (2 * e)) :=
      mul_le_mul_of_nonneg_right hNorm (mul_nonneg hSum (by dsimp [e]; positivity))
    _ = _ := by
      change _ = 2 * ((L ^ 3)⁻¹ * ∑ i, ∑ q, ‖M‖ * ‖A i q‖ ^ 2) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B i * B (k - i))) * e
      ring

/-- The exact smooth compression of the normalized sharp two-leg operator
has rapid diagonal error on every fixed original plane, uniformly over
active stages and eligible centres with a polynomial pair norm price. -/
theorem native_smooth_pair_diagonal_jet_rapid {c : Constants} (x : Realized c) (b : Plateau)
    {s : Schedule} (S : ∀ j, Stage s j) {n : ℕ} (v : Fin n → Amp) (hv : ∀ i, Annular (v i))
    (centres : ℝ → Set Amp) (M : ℕ → Op x.H)
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (S j).count))
    (hRealizes : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3))) (r j)
        (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    {C : ℝ} (hC : 0 ≤ C) (a : ℝ)
    (hPrice : ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      ((length c (r j))^3)⁻¹ * (∑ i, ∑ q, ‖M j‖ * ‖A j i q‖ ^ 2) ≤ C * R ^ a)
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (b.edge j - η) ∧ b.edge j ≤ r j * η^2)
    (k : ℕ) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j, active R j →
      let u := fun t : Fin n → ℝ =>
        nativeVector (x := x) j (native R j (y + ∑ i, t i • toEnergy units (v i)))
      let F := NativeAntiWickOperator.sectors x.F
      let T := b.window x.F.number j ((r j)^2)
      let L := length c (r j)
      let U := spatialTranslation F c.hbar
      let Z := (L ^ 3)⁻¹ • fractionPairOperator (M j) U (spatialTranslation_cont F c.hbar) (A j)
      let Zsmooth := (L ^ 3)⁻¹ • fractionPairOperator (M j) U (spatialTranslation_cont F c.hbar)
        (fun i q => (A j i q).comp T)
      T * Z * T = Zsmooth ∧
      CountPairRealizes F T (r j) (fun i => dilate L ((S j).probe i)) (fun i q => (A j i q).comp T) ∧
      ‖iteratedFDeriv ℝ k (fun t => (ev (u t) Zsmooth).re - (ev (u t) Z).re) 0‖ ≤ R ^ (-p) := by
  let D := dirPrice v
  let C' := 2 * C * (2 : ℝ)^k * Real.exp 1
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  filter_upwards [hRealizes, hPrice, hCentres, active_edge_eventually b,
    native_sharp_headroom_eventually b, jetPrice_exp_rapid hD hC' k a p]
    with R hReal hP hY hE hHeadroom hRapid y hy j ha
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j ha
  have hHead : 2 * b.edge j * (r j)^2 ≤ (r j)^3 := (hHeadroom j ha).trans (by linarith)
  obtain ⟨hSandwich, hLegs⟩ := native_smooth_pair_sandwich x b (S j) hHead (M j) (hReal j ha)
  refine ⟨hSandwich, hLegs, ?_⟩
  rw [← hSandwich]
  have hr : 0 ≤ r j := by unfold r; positivity
  have hS := jetPrice_sum_le k hr hD
  refine (native_smooth_pair_diagonal_jet x b (S j) ha hη hAmp hv hMean hMargin
    (hE j ha) k (M j) (A j)).trans ?_
  calc
    _ ≤ 2 * (C * R ^ a) * ((2 : ℝ)^k * (Real.exp 1 * jetPrice k (r j) D)) *
        Real.exp (-(R / 128)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hP j ha) (by norm_num)) hS
        (Finset.sum_nonneg fun i _ => by unfold jetPrice; positivity)
        (mul_nonneg (by norm_num) (by
          refine le_trans ?_ (hP j ha)
          have hL : 0 ≤ length c (r j) := mul_nonneg hr (Real.sqrt_nonneg _)
          positivity))
    _ = C' * R ^ a * jetPrice k (r j) D * Real.exp (-(R / 128)) := by dsimp only [C']; ring
    _ ≤ _ := hRapid j ha

end QG.Scalar.Geometry.NativeFractionSurvivorJets
