import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorDescendant

/-! Both possible splits of the first tensor daughter, with the scalar
spectator carried through the original completed symmetric carrier. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private scalarDescendantWave scalarDescendantWeight tensorScalarDescendantFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorDescendantWave from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorDescendant
open private tensorScalarVertexConstant tensorScalarVertexConstant_nonneg
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

private theorem ordered_weighted_wave_sum {H : Hilbert} (S : Sectors H) (c : Constants)
    {ι : Type} [Countable ι] (I : Finset ι) {L p : ℝ} {n : ℕ}
    (F : ι → Sector n) (y : ι → H.E)
    (hy : ∀ i ∈ I, S.wave n (y i) =ᵐ[volume] fun k s =>
      (((1+L*c.hbar*(∑ j, ‖k j‖))^p : ℝ) : ℂ) * F i k s)
    (hy₀ : ∀ i ∈ I, ∀ m, m ≠ n → S.wave m (y i) =ᵐ[volume] 0) :
    S.wave n (∑ i ∈ I, y i) =ᵐ[volume] (fun k s =>
      (((1+L*c.hbar*(∑ j, ‖k j‖))^p : ℝ) : ℂ) * (∑ i ∈ I, F i) k s) ∧
    ∀ m, m ≠ n → S.wave m (∑ i ∈ I, y i) =ᵐ[volume] 0 := by
  constructor
  · filter_upwards [wave_sum S I y n, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hy i))]
      with k hk hall
    funext s
    rw [hk]
    simp only [Finset.sum_apply]
    rw [Finset.mul_sum I (fun i => F i k s) _]
    exact Finset.sum_congr rfl fun i hi => congrFun (hall i hi) s
  · intro m hm
    filter_upwards [wave_sum S I y m, ae_all_iff.mpr
      (fun i => ae_all_iff.mpr fun hi => hy₀ i hi m hm)] with k hk hall
    rw [hk]
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => hall i hi

private theorem ordered_sqrt_fourth_div (x : ℝ) {L : ℝ} (hL : 0 < L) :
    Real.sqrt (x / L^4) = Real.sqrt x / L^2 := by
  rw [Real.sqrt_div' x (by positivity : 0 ≤ L^4), show L^4 = (L^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg L)]

def rareReturn_ordered_tensorShellWave (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (f : Lp ℂ 2 (volume : Measure Space3)) : Sector 3 :=
  symmetrize (scalarDescendantWave c cut D a b f) +
    symmetrize (tensorDescendantWave c cut D a b f)

/-- On one pair of chronological shells the weighted sum of the
three-scalar and two-tensor outputs gains two inverse laboratory scales. -/
private theorem ordered_tensorShell_weighted (c : Constants) :
    ∃ A₀ A₁ C₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ C₁ ∧
      ∀ {H : Hilbert} (S : Sectors H) (cut : ShearCut) (D : RareGapCut)
        (a b : ℕ) {L R W p : ℝ}, 0 < L → 0 < R → 0 ≤ p →
        gapStageWidth D (cutDyad D.first a) ≤ W →
        gapStageWidth D (cutDyad D.first b) ≤ W →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        let B := 4*c.hbar*R*W*(1+8*W)
        let K := ‖tensorScalarDescendantFactor‖ * 9 * (1+B)^p *
          (Real.sqrt (A₀ * tensorScalarVertexConstant c ^ 2 * R^4 * W^14) +
            Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (A₁ * C₁^2 * R^4 * W^14)) * ‖f‖
        ∃ y : H.E, (S.wave 3 y =ᵐ[volume] fun k s =>
          scalarDescendantWeight c L p k * rareReturn_ordered_tensorShellWave c cut D a b f k s) ∧
          (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧ ‖y‖ ≤ K/L^2 := by
  obtain ⟨A₀, hA₀, h₀⟩ := rareReturn_tensorScalarDescendant_weighted c
  obtain ⟨A₁, C₁, hA₁, hC₁, h₁⟩ := rareReturn_tensorTensorDescendant_weighted c
  refine ⟨A₀, A₁, C₁, hA₀, hA₁, hC₁, ?_⟩
  intro H S cut D a b L R W p hL hR hp hWa hWb f hf B K
  obtain ⟨x, hx, hx₀, hNx⟩ := h₀ S cut D a b hL hR hp f hf
  obtain ⟨y, hy, hy₀, hNy⟩ := h₁ S cut D a b hL hR hp f hf
  refine ⟨x+y, ?_, ?_, ?_⟩
  · filter_upwards [S.wave_add 3 x y, hx, hy] with k hk hkx hky
    funext s
    simp only [hk, hkx, hky, rareReturn_ordered_tensorShellWave, Pi.add_apply, mul_add]
  · intro m hm
    filter_upwards [S.wave_add m x y, hx₀ m hm, hy₀ m hm] with k hk hkx hky
    simp only [hk, Pi.add_apply, hkx, hky, Pi.zero_apply, add_zero]
  let w := gapStageWidth D (cutDyad D.first a)
  let z := gapStageWidth D (cutDyad D.first b)
  have hw : 0 < w := gapWidth_pos _ _
  have hz : 0 < z := gapWidth_pos _ _
  have hW : 0 ≤ W := hw.le.trans hWa
  have hB : (1+4*c.hbar*R*w*(1+8*z))^p ≤ (1+B)^p := by
    apply Real.rpow_le_rpow (by positivity [c.quantum]) _ hp
    dsimp only [B]
    gcongr <;> positivity [c.quantum]
  have hWpow : w^9 * z^5 ≤ W^14 := by
    rw [show (14 : ℕ) = 9+5 by decide, pow_add]
    gcongr
  have hN (A C : ℝ) (hA : 0 ≤ A) :
      Real.sqrt (A * C^2 * R^4 * w^9 * z^5 / L^4) ≤
        Real.sqrt (A * C^2 * R^4 * W^14) / L^2 := by
    rw [ordered_sqrt_fourth_div _ hL]
    apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt _) (sq_nonneg _)
    rw [mul_assoc (A * C^2 * R^4)]
    exact mul_le_mul_of_nonneg_left hWpow (by positivity)
  have hBp : 0 ≤ (1+B)^p := by dsimp only [B]; positivity [c.quantum]
  have hx' : ‖x‖ ≤ ‖tensorScalarDescendantFactor‖ * 9 *
      ((1+B)^p * (Real.sqrt (A₀ * tensorScalarVertexConstant c ^ 2 * R^4 * W^14)/L^2) * ‖f‖) :=
    hNx.trans (by gcongr; exact hN A₀ _ hA₀)
  have hy' : ‖y‖ ≤ Real.sqrt (Fintype.card (Spins 3)) *
      (‖tensorScalarDescendantFactor‖ * 9 *
        ((1+B)^p * (Real.sqrt (A₁ * C₁^2 * R^4 * W^14)/L^2) * ‖f‖)) :=
    hNy.trans (by gcongr; exact hN A₁ _ hA₁)
  refine (norm_add_le _ _).trans ((add_le_add hx' hy').trans_eq ?_)
  dsimp only [K]
  ring

/-- Sum the two tensor-daughter routes over two chronological colour
prefixes. The remaining wave equality is on the actual three-particle
output and uses the explicit symmetric contraction of those prefixes. -/
theorem rareReturn_ordered_tensorPrefix_price (c : Constants) :
    ∃ A₀ A₁ C₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ C₁ ∧
      ∀ {H : Hilbert} (S : Sectors H) (cut : ShearCut) (D : RareGapCut)
        (A B : Finset ℕ) {L R W p : ℝ}, 0 < L → 0 < R → 0 ≤ p →
        (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        ∀ {v : H.E},
        (S.wave 3 v =ᵐ[volume] ∑ ab ∈ A ×ˢ B,
          rareReturn_ordered_tensorShellWave c cut D ab.1 ab.2 f) →
        (∀ m, m ≠ 3 → S.wave m v =ᵐ[volume] 0) →
        let Benergy := 4*c.hbar*R*W*(1+8*W)
        let K := ‖tensorScalarDescendantFactor‖ * 9 * (1+Benergy)^p *
          (Real.sqrt (A₀ * tensorScalarVertexConstant c ^ 2 * R^4 * W^14) +
            Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (A₁ * C₁^2 * R^4 * W^14)) * ‖f‖
        (S.fock (L*c.hbar)).energy.graphBound p v ((A.card*B.card : ℝ)*K/L^2) := by
  classical
  obtain ⟨A₀, A₁, C₁, hA₀, hA₁, hC₁, h⟩ := ordered_tensorShell_weighted c
  refine ⟨A₀, A₁, C₁, hA₀, hA₁, hC₁, ?_⟩
  intro H S cut D A B L R W p hL hR hp hW f hf v hv hv₀ Benergy K
  let I := A ×ˢ B
  let F (ab : ℕ × ℕ) := rareReturn_ordered_tensorShellWave c cut D ab.1 ab.2 f
  have hy (ab : ℕ × ℕ) : ab ∈ I → ∃ y : H.E,
      (S.wave 3 y =ᵐ[volume] fun k s => scalarDescendantWeight c L p k * F ab k s) ∧
      (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧ ‖y‖ ≤ K/L^2 := by
    intro hi
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
    exact h S cut D ab.1 ab.2 hL hR hp (hW _ (Finset.mem_union_left _ ha))
      (hW _ (Finset.mem_union_right _ hb)) f hf
  let y (ab : ℕ × ℕ) : H.E := if hi : ab ∈ I then (hy ab hi).choose else 0
  have hY (ab : ℕ × ℕ) (hi : ab ∈ I) :
      (S.wave 3 (y ab) =ᵐ[volume] fun k s => scalarDescendantWeight c L p k * F ab k s) ∧
      (∀ m, m ≠ 3 → S.wave m (y ab) =ᵐ[volume] 0) ∧ ‖y ab‖ ≤ K/L^2 := by
    simpa only [y, dite_eq_left hi] using (hy ab hi).choose_spec
  obtain ⟨hs, hs₀⟩ := ordered_weighted_wave_sum S c I F y
    (fun ab hab => (hY ab hab).1) (fun ab hab => (hY ab hab).2.1)
  refine ⟨∑ ab ∈ I, y ab, rareReturn_ordered_waveGraph S c hv hs hv₀ hs₀, ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ab hab => (hY ab hab).2.2).trans_eq ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, I, Finset.card_product, Nat.cast_mul]
  ring

end QG.Scalar.Fields
