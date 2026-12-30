import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReliableAlphabet
import QG.Scalar.Measurements.NullFaces.SingleDate.OneDateAssembly

/-! Pass from the fixed off-critical cutoff and exact alphabet to the
coefficient required at the flat equator. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm

def equatorCoefficientAt (r y : ℝ) : ℝ :=
  4 * Real.pi * (2 * r) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ)

private theorem equatorCoefficientAt_continuous (r : ℝ) :
    Continuous (equatorCoefficientAt r) :=
  continuous_const.mul (Real.continuous_rpow_const (by norm_num))

private theorem equatorCoefficientAt_reliable {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) (r : ℝ) :
    equatorCoefficientAt r (1 - ε / 2)⁻¹ = Comm.coefficient r ε := by
  have hq : 0 ≤ 1 - ε / 2 := by linarith [hε.2]
  unfold equatorCoefficientAt Comm.coefficient
  rw [Real.inv_rpow hq, show (-5 / 4 : ℝ) = -(5 / 4) by ring, Real.rpow_neg hq]

private theorem equatorCoefficientAt_choose_right {r ε δ : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ y > (1 - ε / 2)⁻¹, equatorCoefficientAt r y < Comm.coefficient r ε + δ := by
  have h := (equatorCoefficientAt_continuous r).continuousAt (x := (1 - ε / 2)⁻¹)
    (Iio_mem_nhds (by rw [equatorCoefficientAt_reliable hε]; linarith :
      equatorCoefficientAt r (1 - ε / 2)⁻¹ < Comm.coefficient r ε + δ))
  have hSide : ∀ᶠ y in 𝓝[>] (1 - ε / 2)⁻¹, (1 - ε / 2)⁻¹ < y := self_mem_nhdsWithin
  have hNear : ∀ᶠ y in 𝓝[>] (1 - ε / 2)⁻¹, equatorCoefficientAt r y < Comm.coefficient r ε + δ :=
    nhdsWithin_le_nhds h
  exact (hSide.and hNear).exists

private theorem equatorCoefficientAt_choose_left {r ε δ : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ y, 0 < y ∧ y < (1 - ε / 2)⁻¹ ∧ Comm.coefficient r ε - δ < equatorCoefficientAt r y := by
  have hpos : 0 < (1 - ε / 2)⁻¹ := inv_pos.mpr (by linarith [hε.2])
  have h := (equatorCoefficientAt_continuous r).continuousAt (x := (1 - ε / 2)⁻¹)
    (Ioi_mem_nhds (by rw [equatorCoefficientAt_reliable hε]; linarith :
      Comm.coefficient r ε - δ < equatorCoefficientAt r (1 - ε / 2)⁻¹))
  have hPos : ∀ᶠ y in 𝓝[<] (1 - ε / 2)⁻¹, 0 < y :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hpos)
  have hSide : ∀ᶠ y in 𝓝[<] (1 - ε / 2)⁻¹, y < (1 - ε / 2)⁻¹ := self_mem_nhdsWithin
  have hNear : ∀ᶠ y in 𝓝[<] (1 - ε / 2)⁻¹, Comm.coefficient r ε - δ < equatorCoefficientAt r y :=
    nhdsWithin_le_nhds h
  obtain ⟨y, h₁, h₂, h₃⟩ := (hPos.and (hSide.and hNear)).exists
  exact ⟨y, h₁, h₂, h₃⟩

/-- A containing projection at every fixed (y>1/q) with the original
mean-rejection bound supplies the sharp canonical converse. -/
theorem sharpUpper_of_equatorRank {c : Constants} (x : Realized c) (M : ℝ → Algebra x.H)
    (hCut : ∀ r > (0 : ℝ), ∀ B : ℝ → ℝ, Tendsto (fun m => B m/m) atTop (𝓝 r) →
      ∀ y > (0 : ℝ), ∀ ξ > (0 : ℝ), ∀ᶠ m in atTop,
        ∃ (A : Hilbert) (G : Channel x.H A) (d : ℕ) (V : Iso (Dits d) A),
          (∀ {k : ℕ} (D : Measurement x.H (M (B m)) k),
            ∃ E : Measurement A Set.univ k, ∀ i, G.pull (E.effect i) = D.effect i) ∧
          Real.log d ≤ (equatorCoefficientAt r y + ξ) * m^2 ∧
          ∀ state : State x.H, MeanBound state x.D.energy (m * c.mass) →
            probability (ReferenceCompression.pushed G state) (1 - projector V) ≤ y⁻¹ + ξ) :
    SharpUpper (x := x) M := by
  intro ε hε r hr B hB δ hδ
  let q := 1 - ε / 2
  have hq : 0 < q := by dsimp [q]; linarith [hε.2]
  obtain ⟨y, hy, hCoeff⟩ := equatorCoefficientAt_choose_right (r := r) hε (show 0 < δ / 3 by positivity)
  have hy₀ : 0 < y := (inv_pos.mpr hq).trans hy
  have hReject : y⁻¹ < q := by
    simpa only [inv_inv] using inv_lt_inv₀ hy₀ (inv_pos.mpr hq) |>.mpr hy
  let ξ := min (δ / 3) ((q - y⁻¹) / 2)
  have hξ : 0 < ξ := lt_min (by positivity) (by linarith)
  have hξδ : ξ ≤ δ / 3 := min_le_left _ _
  have hgap : y⁻¹ + ξ < q := by have := min_le_right (δ / 3) ((q - y⁻¹) / 2); linarith
  let P := -2 * Real.log (Real.sqrt q - Real.sqrt (y⁻¹ + ξ))
  have hLarge : ∀ᶠ m : ℝ in atTop, P ≤ (δ/3) * m^2 := by
    have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0) :
      Tendsto (fun m : ℝ => m^2) atTop atTop).eventually (eventually_ge_atTop (P / (δ/3)))
    exact h.mono fun m hm => by linarith [(div_le_iff₀ (show 0 < δ / 3 by positivity)).mp hm]
  filter_upwards [hCut r hr B hB y hy₀ ξ hξ, hLarge] with m hM hM₁
  obtain ⟨A, G, d, V, ha, hD, ht⟩ := hM
  intro qu s hs
  have hBound := oneDatePaid_log_le_of_factorRank x hs G ha V
    (show 0 ≤ y⁻¹ + ξ by positivity) hgap ht
  calc
    s ≤ Real.log d + P := by
      dsimp only [P, q]
      linarith only [hBound]
    _ ≤ (equatorCoefficientAt r y + ξ) * m^2 + (δ / 3) * m^2 := add_le_add hD hM₁
    _ ≤ (Comm.coefficient r ε + δ) * m^2 := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
      linarith

/-- Exact letters at each fixed subcritical price give the sharp canonical
lower bound after mixing with the original zero-price blank. -/
theorem sharpLower_of_equatorAlphabet {c : Constants} (x : Realized c) (M : ℝ → Algebra x.H)
    (hAlphabet : ∀ ε ∈ Set.Ico (0 : ℝ) 1, ∀ r > (0 : ℝ), ∀ B : ℝ → ℝ,
      Tendsto (fun m => B m/m) atTop (𝓝 r) →
      ∀ y ∈ Set.Ioo (0 : ℝ) (1 - ε / 2)⁻¹, ∀ ξ > (0 : ℝ), ∀ᶠ m in atTop,
        ∃ (n : ℕ) (C : Channel (Dits n) x.H) (D : Channel x.H (Dits n))
          (vacuum : State x.H) (U : ℝ),
          0 < n ∧ Accessible (M (B m)) D.pull ∧ (∀ T, C.pull (D.pull T) = T) ∧
          MeanBound vacuum x.D.energy 0 ∧
          (∀ ρ : State (Dits n), MeanBound (ReferenceCompression.pushed C ρ) x.D.energy U) ∧
          (1 - ε / 2) * U ≤ m * c.mass ∧
          (equatorCoefficientAt r y - ξ) * m^2 ≤ Real.log n) :
    SharpLower (x := x) M := by
  intro ε hε r hr B hB δ hδ
  obtain ⟨y, hy₀, hy, hCoeff⟩ := equatorCoefficientAt_choose_left (r := r) hε (show 0 < δ / 2 by positivity)
  filter_upwards [hAlphabet ε hε r hr B hB y ⟨hy₀, hy⟩ (δ / 2) (by positivity)] with m hM
  obtain ⟨n, C, D, vacuum, U, hn, hD, hExact, hZero, hInput, hBudget, hSize⟩ := hM
  intro qu
  refine ⟨Real.log n, ?_, oneDateEncoderMix_paid x C D hD hExact vacuum hZero hε hn hInput hBudget qu _⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : Comm.coefficient r ε - δ ≤ equatorCoefficientAt r y - δ/2)
    (sq_nonneg m)).trans hSize

end QG.Scalar.Laboratory
