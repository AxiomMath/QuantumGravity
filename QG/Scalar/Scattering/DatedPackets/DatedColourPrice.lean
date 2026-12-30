import QG.Scalar.Scattering.Products.PoleShell
import QG.Scalar.Scattering.Products.OrderedFinite

/-! Cap-independent prices for a projected colour shell on bounded occupations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower

/-- The directed projected shell raises the occupation bound by at most one. -/
theorem datedColour_count {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {m : ℕ} {v : H.E} (hv : v ∈ orderedLow S m) :
    wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v ∈ orderedLow S (m+1) := by
  let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  intro a ha
  change orderedCount S a (T v) = 0
  rw [← orderedLow_sum S hv]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hbm : b ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have hNonadjacent : ¬∃ l : ℕ, (a = 2+l ∧ b = 1+l) ∨ (a = 1+l ∧ b = 2+l) := by
    rintro ⟨l, hl | hl⟩ <;> omega
  exact DFunLike.congr_fun
    (wickVertexDyadic_projectedWindow_nonadjacent C c R ρ s ℓ I S cap F D wE wSq U hU hNonadjacent) v

private theorem datedColour_eventfixed {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) {m : ℕ} {r : ℝ} (hr : (m : ℝ) < r)
    {v : H.E} (hv : v ∈ orderedLow S m) :
    ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio r) v = v := by
  let A := relativeEntry_countBandNumber ann ha
  let P := (A.spectral S).P (Iio r)
  have hFixed (b : ℕ) (hb : b ≤ m) : P (orderedCount S b v) = orderedCount S b v := by
    apply S.ext
    intro n
    filter_upwards [A.spectral_event S (Iio r) measurableSet_Iio n (orderedCount S b v),
      orderedCount_wave S b n v] with k hk hWave
    change S.wave n (P (orderedCount S b v)) k =
      (if A.value n k ∈ Iio r then S.wave n (orderedCount S b v) k else 0) at hk
    rw [hk, hWave]
    by_cases hn : n = b
    · have hCount : A.value n k ≤ (n : ℝ) := by
        change (∑ i : Fin n, if k i ∈ ann then (1 : ℝ) else 0) ≤ (n : ℝ)
        calc
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
          _ = _ := by simp
      have hr' : A.value n k ∈ Iio r :=
        hCount.trans_lt ((by exact_mod_cast (hn ▸ hb) : (n : ℝ) ≤ m).trans_lt hr)
      rw [ite_eq_left hr']
    · rw [ite_eq_right hn, ite_self]
  change P v = v
  calc
    _ = P (∑ b ∈ Finset.range (m+1), orderedCount S b v) := by rw [orderedLow_sum S hv]
    _ = ∑ b ∈ Finset.range (m+1), orderedCount S b v := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun b hb => hFixed b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
    _ = _ := orderedLow_sum S hv

private theorem datedColour_mass {H : Hilbert} (S : Sectors H)
    {ħ e D : ℝ} (hħ : 0 ≤ ħ) (he : 0 < e) {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ k ∈ ann, e ≤ ħ * ‖k‖) {m : ℕ} {v : H.E} (hv : v ∈ orderedLow S m) :
    Real.sqrt (wickVertexDyadic_annularMass S ha ((S.fock ħ).energy.P (Iic D) v)) ≤
      ((m : ℝ)+1) * Real.sqrt (m : ℝ) * ‖v‖ := by
  let W := ((relativeEntry_countBandNumber ann ha).spectral S).bounded
    (wickVertexDyadic_annularWeightSymbol (D/e)) ∘L (S.fock ħ).energy.P (Iic D)
  have hW (u : H.E) : ‖W u‖ =
      Real.sqrt (wickVertexDyadic_annularMass S ha ((S.fock ħ).energy.P (Iic D) u)) :=
    wickVertexDyadic_annularWeight_norm S hħ he ha hAnn u
  have hSector (b : ℕ) (hb : b ≤ m) :
      ‖W (orderedCount S b v)‖ ≤ Real.sqrt (m : ℝ) * ‖v‖ := by
    have hbFixed : (S.fock ħ).number.P {(b : ℝ)} (orderedCount S b v) = orderedCount S b v := by
      change orderedCount S b (orderedCount S b v) = orderedCount S b v
      rw [orderedCount_count, ite_eq_left rfl]
    have hbNorm : ‖orderedCount S b v‖ ≤ ‖v‖ :=
      (fromSpectral (S.fock ħ).number).toEvents.contract (measurableSet_singleton _) v
    rw [hW]
    exact (poleShellMass S ħ D ha b _ hbFixed).trans
      (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hb)) hbNorm (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [← hW]
  calc
    _ = ‖∑ b ∈ Finset.range (m+1), W (orderedCount S b v)‖ := by
      rw [← map_sum, orderedLow_sum S hv]
    _ ≤ ∑ b ∈ Finset.range (m+1), ‖W (orderedCount S b v)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ Finset.range (m+1), Real.sqrt (m : ℝ) * ‖v‖ :=
      Finset.sum_le_sum fun b hb => hSector b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_assoc]

/-- A fixed input occupation bound gives an applied shell price independent
of the actual cap and energy cutoff, uniformly in both directed windows. -/
theorem datedColour_price {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ U : Op H, (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) →
    ∀ wE wSq (v : H.E), v ∈ orderedLow S m →
      ‖wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v‖ ≤
        K * ℓ ^ 120 / s * ‖v‖ := by
  obtain ⟨K, hK, hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  obtain ⟨_, _, hReference⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  let A (n : ℕ) := ((n : ℝ)+1) * Real.sqrt (n : ℝ)
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  refine ⟨K * Real.sqrt ((m : ℝ)+1) * A (m+1) * A m, by positivity, ?_⟩
  intro s ℓ hs hℓ I hI hCover H S D hD cap F hF hCap U hU wE wSq v hv
  let G (a : ℕ) := if a ≤ m then F a else 0
  have hG (a : ℕ) : |G a| ≤ 1 := by
    dsimp only [G]
    split
    · exact hF a
    · norm_num
  have hGCap (a : ℕ) (ha : m < a) : G a = 0 := ite_eq_right (not_le.mpr ha)
  have hEqual (a : ℕ) (ha : (a : ℝ) < (m : ℝ)+1) : F a = G a := by
    have ha' : a < m+1 := by exact_mod_cast ha
    exact (ite_eq_left (Nat.le_of_lt_succ ha')).symm
  obtain ⟨V, -, hV, -⟩ := hReference hs hℓ I hI hCover S hD m G hG hGCap le_rfl le_rfl
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  have ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (((m : ℝ)+1)+1))
  let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
  let W := wickVertexDyadic_projectedShell S c.hbar wE wSq (V + V.adjoint)
  have hComp : (T - W).comp P = 0 :=
    (wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI S cap m F G hF hG hCap hGCap
      hEqual D wE wSq U V hU hV).1
  have hAgree : T v = W v := by
    have h := DFunLike.congr_fun hComp v
    change (T - W) (P v) = 0 at h
    have hFix : P v = v := datedColour_eventfixed S ha (by linarith) hv
    rw [hFix, sub_apply, sub_eq_zero] at h
    exact h
  let z := W v
  change ‖T v‖ ≤ _
  rw [hAgree]
  change ‖z‖ ≤ _
  have hzLow : z ∈ orderedLow S (m+1) :=
    datedColour_count C c R ρ s ℓ I S m G D wE wSq V hV hv
  let e := c.hbar / (24*s*ℓ)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by have := c.quantum; dsimp [e]; positivity
  have hAnn (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    calc
      e = c.hbar * (1 / (24*s*ℓ)) := by dsimp [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk.1 c.quantum.le
  let B (u : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha ((S.fock c.hbar).energy.P (Iic D) u))
  have hIn : B v ≤ A m * ‖v‖ := datedColour_mass S c.quantum.le he ha hAnn hv
  have hOut : B z ≤ A (m+1) * ‖z‖ := datedColour_mass S c.quantum.le he ha hAnn hzLow
  have h := hBound hs hℓ I hI S hD m G hG V hV wE wSq z v
  change ‖⟪z, z⟫_ℂ‖ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * (B z * B v) at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  calc
    ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (pow_two _).symm
    _ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * (B z * B v) := h
    _ ≤ K * ℓ^120 * s⁻¹ * Real.sqrt ((m : ℝ)+1) * ((A (m+1) * ‖z‖) * (A m * ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hOut hIn (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end QG.Scalar.Scattering
