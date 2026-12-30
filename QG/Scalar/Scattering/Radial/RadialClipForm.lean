import QG.Scalar.Scattering.Radial.RadialClip
import QG.Scalar.Scattering.Radial.RadialClipSum
import QG.Spectral.Weights

/-! The clipped occupation commutator form on finite spectral slices. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

/-- An exponential bound on the off-diagonal occupation matrix elements
controls the commutator form uniformly in the clipping levels. -/
theorem radialClip_commutator (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (F : Spectral H ℕ) (K L : ℕ) (T : PartialOp H) (D : ℝ), 0 ≤ D →
        ∀ (v w y z : H.E) (N M : ℕ),
          F.P (Set.Iic N) v = v → F.P (Set.Iic M) w = w →
          (∀ i : ℕ, F.P {i} v ∈ T.domain) →
          (∀ i j : ℕ, i ≠ j → ∀ q, Graph T (F.P {i} v) q →
            ‖⟪F.P {j} w, q⟫_ℂ‖ ≤ D * ((1+max K i : ℕ) : ℝ) * Real.exp (-|(i : ℝ)-j|) *
              ‖F.P {i} v‖ * ‖F.P {j} w‖) →
          Graph T v y → Graph T (radialClip F K L r v) z →
          ‖⟪radialClip F K L r w, y⟫_ℂ - ⟪w, z⟫_ℂ‖ ≤
            C * D * ‖radialClip F K L r v‖ * ‖w‖ := by
  obtain ⟨C, hC, hclip⟩ := radialClip_sum_le r
  refine ⟨C, hC, ?_⟩
  intro H F K L T D hD v w y z N M hv hw hdom hoff hy hz
  let s := Finset.range (N+1)
  let t := Finset.range (M+1)
  let vSlice (i : ℕ) := F.P {i} v
  let wSlice (j : ℕ) := F.P {j} w
  let a (i : ℕ) := ‖vSlice i‖
  let b (j : ℕ) := ‖wSlice j‖
  let symbol := radialClipSymbol K L r
  let weight (i : ℕ) := ((1 + max K (min L i) : ℕ) : ℝ)^r
  let q (i : ℕ) := (graphExists.mp (hdom i)).choose
  have hq (i : ℕ) : Graph T (vSlice i) (q i) := (graphExists.mp (hdom i)).choose_spec
  have hySum : y = ∑ i ∈ s, q i := by
    have hg := graphSum s (fun _ => (1 : ℂ)) hq
    simp only [one_smul] at hg
    have he : v = ∑ i ∈ s, vSlice i := radialNat_eq_sum_singletons F N v hv
    rw [← he] at hg
    exact graphUnique hy hg
  have hzSum : z = ∑ i ∈ s, symbol i • q i := by
    have hg := graphSum s symbol hq
    have he : radialClip F K L r v = ∑ i ∈ s, symbol i • vSlice i :=
      radialClip_sum F K L r N v hv
    rw [← he] at hg
    exact graphUnique hz hg
  have hsymbol (i : ℕ) : symbol i = (weight i : ℂ) := by
    change radialClipSymbol K L r i = ↑(((1 + max K (min L i) : ℕ) : ℝ)^r)
    rw [radialClipSymbol, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hconj (i : ℕ) : conj (symbol i) = symbol i := by
    rw [hsymbol, Complex.conj_ofReal]
  have hleft : ⟪radialClip F K L r w, y⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ t, symbol j * ⟪wSlice j, q i⟫_ℂ := by
    have he : radialClip F K L r w = ∑ j ∈ t, symbol j • wSlice j :=
      radialClip_sum F K L r M w hw
    rw [he, hySum]
    simp only [inner_sum]
    simp only [sum_inner, inner_smul_left, hconj]
  have hright : ⟪w, z⟫_ℂ = ∑ i ∈ s, ∑ j ∈ t, symbol i * ⟪wSlice j, q i⟫_ℂ := by
    have he : w = ∑ j ∈ t, wSlice j := radialNat_eq_sum_singletons F M w hw
    rw [he, hzSum]
    simp only [inner_sum, inner_smul_right]
    simp only [sum_inner, Finset.mul_sum]
  have hform : ⟪radialClip F K L r w, y⟫_ℂ - ⟪w, z⟫_ℂ =
      ∑ i ∈ s, ∑ j ∈ t, (symbol j - symbol i) * ⟪wSlice j, q i⟫_ℂ := by
    rw [hleft, hright, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hmajorant :
      (∑ i ∈ s, ∑ j ∈ t, ‖(symbol j - symbol i) * ⟪wSlice j, q i⟫_ℂ‖) ≤
        D * (∑ i ∈ s, ∑ j ∈ t, |weight j - weight i| * ((1+max K i : ℕ) : ℝ) *
          Real.exp (-|(i : ℝ)-j|) * a i * b j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp
    · rw [norm_mul, hsymbol, hsymbol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |weight j - weight i| *
          (D * ((1+max K i : ℕ) : ℝ) * Real.exp (-|(i : ℝ)-j|) * a i * b j) :=
          mul_le_mul_of_nonneg_left (hoff i j hij (q i) (hq i)) (abs_nonneg _)
        _ = _ := by ring
  have hsums := hclip K L s t a b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  change (∑ i ∈ s, ∑ j ∈ t, |weight j - weight i| * ((1+max K i : ℕ) : ℝ) *
      Real.exp (-|(i : ℝ)-j|) * a i * b j) ≤
    C * Real.sqrt (∑ i ∈ s, (weight i * a i)^2) * Real.sqrt (∑ j ∈ t, (b j)^2) at hsums
  have hnormV : (∑ i ∈ s, (weight i * a i)^2) = ‖radialClip F K L r v‖^2 := by
    rw [radialClip_norm_sq_sum F K L r N v hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [weight, a, vSlice]
    rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
  have hnormW : (∑ j ∈ t, (b j)^2) = ‖w‖^2 :=
    (radialNat_norm_sq_sum F M w hw).symm
  rw [hnormV, hnormW, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsums
  rw [hform]
  calc
    _ ≤ ∑ i ∈ s, ‖∑ j ∈ t, (symbol j - symbol i) * ⟪wSlice j, q i⟫_ℂ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ‖(symbol j - symbol i) * ⟪wSlice j, q i⟫_ℂ‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := hmajorant
    _ ≤ D * (C * ‖radialClip F K L r v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hsums hD
    _ = _ := by ring

theorem radialClip_commutator_bounded (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (F : Spectral H ℕ) (K L : ℕ) (T : Op H) (D : ℝ), 0 ≤ D →
        ∀ (v w : H.E) (N M : ℕ),
          F.P (Set.Iic N) v = v → F.P (Set.Iic M) w = w →
          (∀ i j : ℕ, i ≠ j →
            ‖⟪F.P {j} w, T (F.P {i} v)⟫_ℂ‖ ≤
              D * ((1+max K i : ℕ) : ℝ) * Real.exp (-|(i : ℝ)-j|) *
                ‖F.P {i} v‖ * ‖F.P {j} w‖) →
          ‖⟪radialClip F K L r w, T v⟫_ℂ - ⟪w, T (radialClip F K L r v)⟫_ℂ‖ ≤
            C * D * ‖radialClip F K L r v‖ * ‖w‖ := by
  obtain ⟨C, hC, h⟩ := radialClip_commutator r
  refine ⟨C, hC, ?_⟩
  intro H F K L T D hD v w N M hv hw hoff
  refine h F K L (everywhere T) D hD v w (T v) (T (radialClip F K L r v)) N M hv hw
    (fun _ => Submodule.mem_top) ?_ ((everywhereGraph T).mpr rfl) ((everywhereGraph T).mpr rfl)
  intro i j hij q hq
  rw [← (everywhereGraph T).mp hq]
  exact hoff i j hij

end QG.Scalar.Scattering
