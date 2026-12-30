import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRegistered

/-! Quantitative symbols with pointwise tube conditions on the actual reads. -/

noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeRadialRatio
open QG.Scalar.Integration

variable {c : Constants} {x : Realized c} {F : Sectors x.H} {s : Schedule} {j : ℕ}

/-- The two cutoff profiles include their scaling in the coefficient
and Euclidean norms. -/
def regularHeatScheduled_profilePrice (S : Stage s j)
    (L N M D : ℕ → ℝ) (n : ℕ) : ℝ :=
  let P m := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M i * D (m - i)
  let Q m := regularHeatCutoffExtensionBound L P m * ‖regularHeatMeshProjection S‖ ^ m
  regularHeatCutoffExtensionBound N Q n

def regularHeatScheduled_cutoffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (a : ℝ) (L : ℕ → ℝ) (K : Set E) : Prop :=
  ∃ χ : E → ℝ, ContDiff ℝ k χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ cthickening (3 * a) K ∧ EqOn χ 1 (cthickening a K) ∧
    ∀ n ≤ k, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ L n

/-- A compact extension of the translated local symbol retains the literal
probe multiplier and both mesh cutoffs. The fraction and energy fits use
the same localization with different quotients. -/
theorem regularHeatScheduled_localized_symbol (S : Stage s j) (quotient : Coeff S → ℝ)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : ℕ) (L N M D : ℕ → ℝ)
    (hL₀ : ∀ n, 0 ≤ L n) (hN₀ : ∀ n, 0 ≤ N n)
    (hL : ∀ K : Set (Coeff S), IsCompact K → regularHeatScheduled_cutoffOn k a L K)
    (hN : regularHeatScheduled_cutoffOn k b N U)
    (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ k (quotient) (thickening (4 * a) V) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (quotient) p‖ ≤ D n) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatScheduled_profilePrice S L N M D n) ∧
      (∀ w ∈ U, B w = regularHeatNativeMultiplier S (projectCoefficients S w) *
        quotient (projectCoefficients S w)) ∧
      (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) ∧
      (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
        B w = regularHeatNativeMultiplier S (projectCoefficients S w) *
          quotient (projectCoefficients S w)) := by
  intro active V hRatio hM hD
  let T := regularHeatMeshProjection S
  have hProj : Continuous (projectCoefficients S) := T.continuous
  have hImage := hU.image hProj
  have hV : IsCompact V :=
    hImage.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono (fun _ h => h.1)) hImage.isClosed)
  let A := thickening (4 * a) V
  have hA : IsOpen A := isOpen_thickening
  let f (p : Coeff S) := regularHeatNativeMultiplier S p * quotient p
  have hf : ContDiffOn ℝ k f A := (regularHeatNativeMultiplier_contDiff S k).contDiffOn.mul hRatio
  let P (m : ℕ) := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M i * D (m - i)
  have hP₀ (n : ℕ) : 0 ≤ P n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM₀ i)) (hD₀ _)
  have hPrice (n : ℕ) (hn : n ≤ k) (p : Coeff S) (hp : p ∈ A) :
      ‖iteratedFDeriv ℝ n f p‖ ≤ P n := by
    have hProduct := norm_iteratedFDerivWithin_mul_le (s := A)
      (regularHeatNativeMultiplier_contDiff S k).contDiffOn hRatio hA.uniqueDiffOn hp
      (n := n) (by exact_mod_cast hn)
    have hFull (g : Coeff S → ℝ) (i : ℕ) :
        iteratedFDerivWithin ℝ i g A p = iteratedFDeriv ℝ i g p :=
      iteratedFDerivWithin_of_isOpen i hA hp
    simp only [hFull] at hProduct
    refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
    have hj' : n - i ≤ k := (Nat.sub_le _ _).trans hn
    refine mul_le_mul ?_ (hD (n - i) hj' p hp) (norm_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_left (hM i hi' p hp) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (hM₀ i)
  obtain ⟨χ, hχ, hχc, hχs, hχEq, hχD⟩ := hL V hV
  obtain ⟨C, hC, _, _, hEqC, hZeroC, hBC⟩ :=
    regularHeatCutoff_extension_of_profile ha hχ hχc hχs hχEq L hL₀ hχD hf P hP₀ hPrice
  let G := C ∘ T
  have hG : ContDiff ℝ k G := hC.comp T.contDiff
  let D' (n : ℕ) := regularHeatCutoffExtensionBound L P n * ‖T‖ ^ n
  have hD'₀ (n : ℕ) : 0 ≤ D' n := by
    unfold D' regularHeatCutoffExtensionBound
    exact mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hL₀ i))
        (hP₀ _)) (pow_nonneg (norm_nonneg _) _)
  have hPriceG (n : ℕ) (hn : n ≤ k) (w : MeshSpace S.modes) :
      ‖iteratedFDeriv ℝ n G w‖ ≤ D' n := by
    change ‖iteratedFDeriv ℝ n (C ∘ T) w‖ ≤ D' n
    rw [T.iteratedFDeriv_comp_right hC w (by exact_mod_cast hn)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n C (T w)‖ * ‖T‖ ^ n := by
        simpa using (iteratedFDeriv ℝ n C (T w)).norm_compContinuousLinearMap_le (fun _ => T)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBC n hn (T w)) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨ξ, hξ, hξc, hξs, hξEq, hξD⟩ := hN
  obtain ⟨B, hB, hCompB, _, hEqB, hZeroB, hBoundB⟩ :=
    regularHeatCutoff_extension_of_profile hb hξ hξc hξs hξEq N hN₀ hξD
      hG.contDiffOn D' hD'₀ (fun n hn w _ => hPriceG n hn w)
  have hZeroF (p : Coeff S) (hp : probePower S.probe (amplitude S p) ≤ S.edge) : f p = 0 := by
    dsimp only [f, regularHeatNativeMultiplier]
    rw [S.cutoffStep.2.2.2.1 _ hp, zero_div, zero_mul]
  have hZero (w : MeshSpace S.modes)
      (hw : probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge) : B w = 0 :=
    hZeroB w (hZeroC (T w) (hZeroF (T w) hw))
  have hPlateaux (w : MeshSpace S.modes) (hw : w ∈ cthickening b U)
      (hp : T w ∈ cthickening a V) : B w = f (T w) := by
    rw [hEqB hw]
    exact hEqC hp
  refine ⟨B, hB, hCompB, hBoundB, ?_, hZero, hPlateaux⟩
  intro w hw
  by_cases h : S.edge < probePower S.probe (amplitude S (projectCoefficients S w))
  · have hp : T w ∈ V := subset_closure ⟨w, ⟨hw, h⟩, rfl⟩
    exact hPlateaux w (self_subset_cthickening U hw) (self_subset_cthickening V hp)
  · exact (hZero w (le_of_not_gt h)).trans ((hZeroF (T w) (le_of_not_gt h)).symm)

/-- The quantitative construction uses smoothness of the ratio on the
projected collar. Exact agreement with the installed local symbol at a
covered label uses tube membership only for that active projected label. -/
theorem regularHeatScheduled_symbol_onTube_of_profiles (S : Stage s j) (hValid : S.valid)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : ℕ) (L N M D : ℕ → ℝ)
    (hL₀ : ∀ n, 0 ≤ L n) (hN₀ : ∀ n, 0 ≤ N n)
    (hL : ∀ K : Set (Coeff S), IsCompact K → regularHeatScheduled_cutoffOn k a L K)
    (hN : regularHeatScheduled_cutoffOn k b N U)
    (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ k (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatScheduled_profilePrice S L N M D n) ∧
      (∀ w ∈ U,
        (S.edge < probePower S.probe (amplitude S (projectCoefficients S w)) →
          amplitude S (projectCoefficients S w) ∈ S.tube) →
        B w = S.localSymbol (amplitude S (projectCoefficients S w))) ∧
      ∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0 := by
  intro active V hRatio hM hD
  obtain ⟨B, hB, hComp, hDeriv, hAgree, hZero, _⟩ :=
    regularHeatScheduled_localized_symbol S (ratio S) hU ha hb k L N M D hL₀ hN₀ hL hN
      hM₀ hD₀ hRatio hM hD
  refine ⟨B, hB, hComp, hDeriv, ?_, hZero⟩
  intro w hw hTube
  by_cases h : S.edge < probePower S.probe (amplitude S (projectCoefficients S w))
  · obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
    exact (hAgree w hw).trans (hLaw _ (hTube h)).2.2.2.2.2.2.2.2.symm
  · rw [hZero w (le_of_not_gt h), hValid.1 _ (le_of_not_gt h)]

/-- The quantitative construction uses smoothness of the ratio on the
projected collar. Exact agreement with the installed local symbol at a
covered label uses tube membership only for that active projected label. -/
theorem regularHeatScheduled_symbol_onTube (S : Stage s j) (hValid : S.valid)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : ℕ) (M D : ℕ → ℝ)
    (hM₀ : ∀ n, 0 ≤ M n) (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ k (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ regularHeatNativeDerivativePrice S a b M D n) ∧
      (∀ w ∈ U,
        (S.edge < probePower S.probe (amplitude S (projectCoefficients S w)) →
          amplitude S (projectCoefficients S w) ∈ S.tube) →
        B w = S.localSymbol (amplitude S (projectCoefficients S w))) ∧
      ∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0 := by
  intro active V hRatio hM hD
  let L n := a⁻¹ ^ n * regularHeatCutoffKernelPrice (Coeff S) n
  let N n := b⁻¹ ^ n * regularHeatCutoffKernelPrice (MeshSpace S.modes) n
  have hL₀ (n : ℕ) : 0 ≤ L n :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (regularHeatCutoffKernelPrice_nonneg _ _)
  have hN₀ (n : ℕ) : 0 ≤ N n :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hb.le) _) (regularHeatCutoffKernelPrice_nonneg _ _)
  have hL (K : Set (Coeff S)) (hK : IsCompact K) : regularHeatScheduled_cutoffOn k a L K := by
    obtain ⟨χ, hs, hc, hSupport, hEq, hDeriv⟩ := regularHeatCutoff_quantitative hK ha
    exact ⟨χ, hs k, hc, hSupport, hEq, fun n _ x => hDeriv n x⟩
  obtain ⟨χ, hs, hc, hSupport, hEq, hDeriv⟩ := regularHeatCutoff_quantitative hU hb
  exact regularHeatScheduled_symbol_onTube_of_profiles S hValid hU ha hb k L N M D hL₀ hN₀
    hL ⟨χ, hs k, hc, hSupport, hEq, fun n _ x => hDeriv n x⟩ hM₀ hD₀ hRatio hM hD

/-- The registered stage inherits the exact fourth profile and uses
only the pointwise installed tube implication on its covered reads. -/
theorem regularHeatScheduled_registeredStage_onTube (S : Stage s j) (hValid : S.valid)
    (W : ScheduledHeatRows x F S) {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M D : ℕ → ℝ) (hM₀ : ∀ n, 0 ≤ M n)
    (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ 4 (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    ∃ H : RegisteredPreparedHeatStage x F S,
      (H.fourth : ℝ) = regularHeatNativeDerivativePrice S a b M D 4 ∧
      (∀ w ∈ U,
        (S.edge < probePower S.probe (amplitude S (projectCoefficients S w)) →
          amplitude S (projectCoefficients S w) ∈ S.tube) →
        H.symbol w = S.localSymbol (amplitude S (projectCoefficients S w))) ∧
      H.wide = W.wide ∧ H.taper = W.taper ∧ H.rows = W.rows := by
  intro active V hRatio hM hD
  obtain ⟨B, hB, hBC, hBound, hEq, _⟩ :=
    regularHeatScheduled_symbol_onTube S hValid hU ha hb 4 M D hM₀ hD₀ hRatio hM hD
  let H : RegisteredPreparedHeatStage x F S :=
    { symbol := B
      smooth := hB
      compact := hBC
      fourth := ⟨_, (norm_nonneg _).trans (hBound 4 le_rfl 0)⟩
      fourth_bound := hBound 4 le_rfl
      wide := W.wide
      taper := W.taper
      measurable_taper := W.measurable_taper
      rows := W.rows
      lower := W.lower
      support := W.support
      realizes := W.realizes }
  exact ⟨H, rfl, hEq, rfl, rfl, rfl⟩

/-- The registered stage inherits the exact fourth profile and uses
only the pointwise installed tube implication on its covered reads. -/
theorem regularHeatScheduled_registeredStage_onTube_of_profiles (S : Stage s j) (hValid : S.valid)
    (W : ScheduledHeatRows x F S) {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L N M D : ℕ → ℝ)
    (hL₀ : ∀ n, 0 ≤ L n) (hN₀ : ∀ n, 0 ≤ N n)
    (hL : ∀ K : Set (Coeff S), IsCompact K → regularHeatScheduled_cutoffOn 4 a L K)
    (hN : regularHeatScheduled_cutoffOn 4 b N U) (hM₀ : ∀ n, 0 ≤ M n)
    (hD₀ : ∀ n, 0 ≤ D n) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    ContDiffOn ℝ 4 (ratio S) (thickening (4 * a) V) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V,
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
    (∀ n ≤ 4, ∀ p ∈ thickening (4 * a) V, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ D n) →
    ∃ H : RegisteredPreparedHeatStage x F S,
      (H.fourth : ℝ) = regularHeatScheduled_profilePrice S L N M D 4 ∧
      (∀ w ∈ U,
        (S.edge < probePower S.probe (amplitude S (projectCoefficients S w)) →
          amplitude S (projectCoefficients S w) ∈ S.tube) →
        H.symbol w = S.localSymbol (amplitude S (projectCoefficients S w))) ∧
      H.wide = W.wide ∧ H.taper = W.taper ∧ H.rows = W.rows := by
  intro active V hRatio hM hD
  obtain ⟨B, hB, hBC, hBound, hEq, _⟩ :=
    regularHeatScheduled_symbol_onTube_of_profiles S hValid hU ha hb 4 L N M D
      hL₀ hN₀ hL hN hM₀ hD₀ hRatio hM hD
  let H : RegisteredPreparedHeatStage x F S :=
    { symbol := B
      smooth := hB
      compact := hBC
      fourth := ⟨_, (norm_nonneg _).trans (hBound 4 le_rfl 0)⟩
      fourth_bound := hBound 4 le_rfl
      wide := W.wide
      taper := W.taper
      measurable_taper := W.measurable_taper
      rows := W.rows
      lower := W.lower
      support := W.support
      realizes := W.realizes }
  exact ⟨H, rfl, hEq, rfl, rfl, rfl⟩


end QG.Scalar.Fields
