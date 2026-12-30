import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Scattering.DatedPackets.DatedColourPrice
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Finite-count norm estimates for late projected colour sums. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem newton_colour_count_bessel (c : Constants) (d : ℕ) (ℓ : ℕ → ℝ)
    (hℓ : ∀ n, 0 < ℓ n) (s : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    {m : ℕ} (v : completedHilbert.E) (hv : finiteCount (base c) m v) :
    let r (n : ℕ) := (2 : ℝ) ^ (d + n)
    let B (n : ℕ) := wickVertexDyadic_clippedCountWeight completedSectors c.hbar (r n) (ℓ n) D
    ∑ n ∈ s, ((Real.sqrt (ℓ n))⁻¹ * ‖B n v‖) ^ 2 ≤ 288 * (m : ℝ) * ‖v‖ ^ 2 := by
  intro r B
  let Q : Op completedHilbert := (completedSectors.fock c.hbar).energy.P (Iic D)
  let e (n : ℕ) := c.hbar / (24 * r n * ℓ n)
  let C (n : ℕ) := relativeEntry_countBandNumber (wickVertexDyadic_annulus (r n) (ℓ n))
    (wickVertexDyadic_annulus_measurable _ _)
  let A (n : ℕ) := wickVertexDyadic_countAndCharge (r n) (ℓ n) ShellObservable.number
  let χ (n : ℕ) := wickVertexDyadic_annularWeightSymbol (D / e n)
  let α (n : ℕ) : ℂ := (↑(Real.sqrt (ℓ n)) : ℂ)⁻¹
  let φ (n : ℕ) (x : ℝ × ℝ) : ℂ := α n * χ n x.1 * ind (Iic (m : ℝ)) x.2
  have hQ : finiteCount (base c) m (Q v) := outer_energy_project_finiteCount measurableSet_Iic hv
  have he (n : ℕ) : 0 < e n :=
    div_pos c.quantum (mul_pos (mul_pos (by norm_num) (by dsimp [r]; positivity)) (hℓ n))
  have hχ (n : ℕ) : IsBoundedBorel (χ n) := wickVertexDyadic_annularWeightSymbol_borel _
  have hφ (n : ℕ) : IsBoundedBorel (φ n) := by
    have hComp {f : ℝ → ℂ} (hf : IsBoundedBorel f) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
        IsBoundedBorel (f ∘ g) := by
      obtain ⟨hMeas, M, hM⟩ := hf
      exact ⟨hMeas.comp hg, M, fun x => hM (g x)⟩
    exact bbMul (bbMul (bbConst (α n)) (hComp (hχ n) measurable_fst))
      (hComp (indBB measurableSet_Iic) measurable_snd)
  have hValue (n j : ℕ) (k : Shell j) :
      (A n).value j k = ((C n).value j k, (j : ℝ)) := rfl
  have hScalar (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
      ‖α n * χ n a‖ ^ 2 ≤ a / ℓ n := by
    have hMin := le_min (div_nonneg hD (he n).le) ha
    dsimp only [α, χ, wickVertexDyadic_annularWeightSymbol]
    rw [max_eq_right ha, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hℓ n).le,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hMin,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (hℓ n).le
  have hPoint (j : ℕ) (k : Shell j) :
      ∑ n ∈ s, ‖φ n ((A n).value j k)‖ ^ 2 ≤ 288 * (m : ℝ) := by
    simp_rw [hValue]
    by_cases hj : (j : ℝ) ≤ m
    · calc
        _ ≤ ∑ n ∈ s, (C n).value j k / ℓ n := by
          apply Finset.sum_le_sum
          intro n _
          have hAnn : 0 ≤ (C n).value j k := by
            simp only [C, relativeEntry_countBandNumber]
            exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
          simpa only [φ, ind, Set.indicator_of_mem (show (j : ℝ) ∈ Iic (m : ℝ) from hj),
            Pi.one_apply, mul_one] using hScalar n hAnn
        _ ≤ 288 * (j : ℝ) := wickVertexDyadic_annulus_count_sum d ℓ hℓ s j k
        _ ≤ _ := mul_le_mul_of_nonneg_left hj (by norm_num)
    · simp only [φ, ind, Set.indicator_of_notMem (show (j : ℝ) ∉ Iic (m : ℝ) from hj),
        mul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
      positivity
  have hEq (n : ℕ) :
      ((A n).spectral completedSectors).bounded (φ n) (Q v) = α n • B n v := by
    apply completedSectors.ext
    intro j
    have hA := (A n).spectral_bounded completedSectors (hφ n) j (Q v)
    have hC := (C n).spectral_bounded completedSectors (hχ n) j (Q v)
    change completedSectors.wave j (B n v) =ᵐ[volume] _ at hC
    have hS := completedSectors.wave_smul j (α n) (B n v)
    by_cases hj : (j : ℝ) ≤ m
    · filter_upwards [hA, hC, hS] with k ha hc hs
      change completedSectors.wave j (α n • B n v) k = α n • completedSectors.wave j (B n v) k at hs
      rw [ha, hs, hc, hValue]
      simp only [φ, ind, Set.indicator_of_mem (show (j : ℝ) ∈ Iic (m : ℝ) from hj),
        Pi.one_apply, mul_one, mul_smul]
    · have hZ := (finiteCount_iff (x := base c) m (Q v)).mp hQ j (by exact_mod_cast lt_of_not_ge hj)
      change completedSectors.wave j (Q v) =ᵐ[volume] 0 at hZ
      filter_upwards [hA, hC, hS, hZ] with k ha hc hs hz
      change completedSectors.wave j (α n • B n v) k = α n • completedSectors.wave j (B n v) k at hs
      rw [ha, hs, hc, hz]
      simp
  have hBessel := wickVertexDyadic_fockBessel completedSectors s A hφ hPoint (Q v)
  have hα (n : ℕ) : ‖α n‖ = (Real.sqrt (ℓ n))⁻¹ := by
    simp only [α, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hEq, norm_smul, hα] at hBessel
  have hContract : ‖Q v‖ ≤ ‖v‖ :=
    (fromSpectral (base c).F.energy).contract measurableSet_Iic v
  exact hBessel.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hContract 2)
    (by positivity))

/-- Raise the stage floor before selecting the windows. Every finite
subset of the chosen splitting now has the same linear count price,
including the first retained shell. -/
theorem newton_colour_count_price {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1 / 4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    : ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
    QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
    ∀ s : Finset ℕ, ∀ D ≥ (0 : ℝ),
    let r (n : ℕ) := (2 : ℝ) ^ (w.d + n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
    ∀ U : ℕ → Op completedHilbert,
      (∀ n u v, ⟪u, U n v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n)
        (w.I n) completedSectors (w.cap n) (w.F n) D u v) →
      ∀ (P : ℕ → Op completedHilbert), (∀ i, NewtonColourMask c (P i)) →
      ∀ m (v : completedHilbert.E), finiteCount (base c) m v →
        let A := ∑ n ∈ s, P n * wickVertexDyadic_projectedShell completedSectors c.hbar
          (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (U n + (U n).adjoint) * P n
        ‖A v‖ ≤ ((m : ℝ) + 1) * ‖v‖ := by
  obtain ⟨K, hK, hForm⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  let η := (288 * (K + 1))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  have hPriceConst : K * η * 288 ≤ 1 := by
    have hK₁ : 0 < K + 1 := by positivity
    change K * (288 * (K + 1))⁻¹ * 288 ≤ 1
    rw [show K * (288 * (K + 1))⁻¹ * 288 = K / (K + 1) by field_simp]
    exact (div_le_one hK₁).mpr (by linarith)
  obtain ⟨jmin, _, hStage⟩ := wickVertexDyadic_graphStage_uniform 121 hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop jmin] with j₀ hj₀
  intro W w hW hd s D hD r ℓ U hU P hP m v hv A
  let T (n : ℕ) := wickVertexDyadic_projectedShell completedSectors c.hbar
    (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (U n + (U n).adjoint)
  have hAct (z : completedHilbert.E) : A z = ∑ n ∈ s, P n (T n (P n z)) := by
    change (∑ n ∈ s, P n * T n * P n) z = _
    simp only [_root_.sum_apply, mul_apply_eq_comp]
  have hr₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  have hℓ₀ (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have hcap (n : ℕ) : (w.cap n : ℝ) ≤ 2 * (r n) ^ 2 * (w.J n) ^ (-1 / 8 : ℝ) := by
    rw [hW.cap n, QG.Scalar.Integration.RegisteredSplitting.occupation, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hJ₀ : 0 ≤ w.J n := (by norm_num : (0 : ℝ) ≤ 3).trans (w.stage n).1
    exact mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hJ₀ _))) (by norm_num)
  have hPrice (n : ℕ) : ℓ n ^ 121 * Real.sqrt ((w.cap n : ℝ) + 1) / r n ≤ η := by
    have hj : jmin ≤ w.J n := by
      rw [hW.index]
      exact hj₀.trans (Nat.cast_le.mpr (((hW.start _).mp (Nat.le_add_right _ _)).2))
    have hrad : 2 ≤ r n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ w.d+n by omega)
    exact hStage hrad hj (w.stage n).2 (hcap n)
  have hAv : finiteCount (base c) (m + 1) (A v) := by
    let N : Spectrum completedHilbert := (base c).F.number
    change N.P (Iic ((m + 1 : ℕ) : ℝ)) (A v) = A v
    rw [hAct, map_sum]
    refine Finset.sum_congr rfl fun n _ => (hP n).count ?_
    apply (field_count_iff (x := base c) (n := m + 1) completedSectors rfl).mp
    exact datedColour_count C c R ρ (r n) (ℓ n) (w.I n) completedSectors (w.cap n)
      (w.F n) D (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (U n) (hU n)
      ((field_count_iff (x := base c) (n := m) completedSectors rfl).mpr ((hP n).count hv))
  let B (n : ℕ) := wickVertexDyadic_clippedCountWeight completedSectors c.hbar (r n) (ℓ n) D
  let Y (n : ℕ) (u : completedHilbert.E) := (Real.sqrt (ℓ n))⁻¹ * ‖B n u‖
  have hEntry (n : ℕ) (x y : completedHilbert.E) :
      ‖⟪x, P n (T n (P n y))⟫_ℂ‖ ≤ (K * η) * (Y n x * Y n y) := by
    rw [← (P n).adjoint_inner_left, (hP n).self.adjoint_eq]
    have hb : ‖⟪P n x, T n (P n y)⟫_ℂ‖ ≤
        K * ℓ n ^ 120 * (r n)⁻¹ * Real.sqrt ((w.cap n : ℝ) + 1) *
          (‖B n (P n x)‖ * ‖B n (P n y)‖) := by
      dsimp only [B]
      rw [wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (hr₀ n) (hℓ₀ n),
        wickVertexDyadic_clippedCountWeight_norm completedSectors c.quantum (hr₀ n) (hℓ₀ n)]
      exact hForm (hr₀ n) (hℓ n) (w.I n) (w.meets n) completedSectors hD
        (w.cap n) (w.F n) (w.bounded n) (U n) (hU n) (w.C₁ / r n) (w.C₂ / (r n) ^ 2) (P n x) (P n y)
    have hWeight (u : completedHilbert.E) : ‖B n (P n u)‖ ≤ ‖B n u‖ := by
      have h := DFunLike.congr_fun ((hP n).halfCount (hr₀ n) (hℓ₀ n) D).eq.symm u
      change B n (P n u) = P n (B n u) at h
      rw [h]
      exact (hP n).contract _
    have hScale : ‖B n x‖ * ‖B n y‖ = ℓ n * (Y n x * Y n y) := by
      rw [← Real.sq_sqrt (hℓ₀ n).le]
      dsimp only [Y]
      field_simp [ne_of_gt (Real.sqrt_pos.2 (hℓ₀ n))]
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (hWeight x) (hWeight y) (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans ?_
    rw [hScale]
    have hp := hPrice n
    rw [show (121 : ℕ) = 120 + 1 by norm_num, pow_succ] at hp
    calc
      _ = (K * (ℓ n ^ 120 * ℓ n * Real.sqrt ((w.cap n : ℝ) + 1) / r n)) *
          (Y n x * Y n y) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK)
        (by dsimp [Y]; positivity)
  have hBessel {j : ℕ} (u : completedHilbert.E) (hu : finiteCount (base c) j u)
      (hj : j ≤ m + 1) :
      Real.sqrt (∑ n ∈ s, (Y n u) ^ 2) ≤ Real.sqrt (288 * ((m : ℝ) + 1)) * ‖u‖ := by
    have h := newton_colour_count_bessel c w.d ℓ hℓ₀ s hD u hu
    have hj' : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj
    have h' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by norm_num)) (sq_nonneg _))
    exact (Real.sqrt_le_sqrt h').trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
  have hNorm : ‖A v‖ ^ 2 ≤ (((m : ℝ) + 1) * ‖v‖) * ‖A v‖ := by
    calc
      ‖A v‖ ^ 2 = ‖⟪A v, A v⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ ≤ ∑ n ∈ s, (K * η) * (Y n (A v) * Y n v) := by
        have hPair (x : completedHilbert.E) : ‖⟪x, A v⟫_ℂ‖ ≤
            ∑ n ∈ s, (K * η) * (Y n x * Y n v) := by
          rw [hAct v, inner_sum]
          exact norm_sum_le_of_le _ fun n _ => hEntry n x v
        exact hPair (A v)
      _ = (K * η) * ∑ n ∈ s, Y n (A v) * Y n v := (Finset.mul_sum ..).symm
      _ ≤ (K * η) * (Real.sqrt (∑ n ∈ s, (Y n (A v)) ^ 2) *
          Real.sqrt (∑ n ∈ s, (Y n v) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt s _ _) (by positivity)
      _ ≤ (K * η) * ((Real.sqrt (288 * ((m : ℝ) + 1)) * ‖A v‖) *
          (Real.sqrt (288 * ((m : ℝ) + 1)) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hBessel _ hAv le_rfl) (hBessel _ hv (by omega))
          (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = (K * η * 288) * ((((m : ℝ) + 1) * ‖v‖) * ‖A v‖) := by
        rw [show (Real.sqrt (288 * ((m : ℝ) + 1)) * ‖A v‖) *
          (Real.sqrt (288 * ((m : ℝ) + 1)) * ‖v‖) =
          (Real.sqrt (288 * ((m : ℝ) + 1))) ^ 2 * (‖v‖ * ‖A v‖) by ring,
          Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPriceConst (by positivity :
        0 ≤ (((m : ℝ) + 1) * ‖v‖) * ‖A v‖)
  by_cases hz : ‖A v‖ = 0
  · rw [hz]
    positivity
  · rw [pow_two] at hNorm
    exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hNorm

end QG.Scalar.Fields
