import QG.Scalar.Fields.SplitStress.LabSplitHigherNormal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The square-integral bound for normal kernels with two scaled momentum slots. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private kernel_norm from QG.Scalar.Fields.SplitStress.LabSplitHigherNormal

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {d e : ℕ}

/-- The squared envelope contributes one inverse cube for each scaled
slot. The L² norm of a kernel it dominates has inverse-cube decay. -/
theorem labSplit_pure_norm {F G : Space3 → ℝ} (hmF : Measurable F) (hmG : Measurable G)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    ∃ C ≥ (0 : ℝ), ∀ (A : Finset (Fin (d + e))), A.card = 2 → ∀ (ρ : ℝ), 0 < ρ →
      ∀ (K : Modes d × Modes e → ℂ), Measurable K →
        (∀ p, let x := (join p.1 p.2).1; ‖K p‖ ≤ ∏ l, if l ∈ A then F (ρ • x l) else G (x l)) →
        ∃ hK : MemLp K 2 ((dm d).prod (dm e)), ‖hK.toLp K‖ ≤ C * ρ^(-3 : ℤ) := by
  let fMass := ∫ z, F z ^ 2
  let gMass := ∫ z, G z ^ 2
  let spinMass := ∫ s : Spins (d + e), (1 : ℝ) ∂Measure.count
  let M := fMass ^ 2 * gMass ^ (d + e - 2) * spinMass
  let μ := (dm d).prod (dm e)
  have hG₀ : 0 ≤ gMass := integral_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hG₀ _))
    (integral_nonneg fun _ => zero_le_one)
  have hF₂ : Integrable (fun z => F z ^ 2) := (memLp_two_iff_integrable_sq hmF.aestronglyMeasurable).1 hF
  have hG₂ : Integrable (fun z => G z ^ 2) := (memLp_two_iff_integrable_sq hmG.aestronglyMeasurable).1 hG
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, ?_⟩
  intro A hA ρ hρ K hK hDom
  let W (i : Fin (d + e)) (z : Space3) := if i ∈ A then F (ρ • z) ^ 2 else G z ^ 2
  let V (x : Shell (d + e)) := ∏ i, W i (x i)
  let P (p : Modes d × Modes e) := V (joinEquiv d e p).1
  have hW (i : Fin (d + e)) : Integrable (W i) := by
    by_cases hi : i ∈ A
    · simpa only [W, hi, ite_true] using hF₂.comp_smul hρ.ne'
    · simpa only [W, hi, ite_false] using hG₂
  have hScaled : (∫ z, F (ρ • z) ^ 2) = ρ^(-3 : ℤ) * fMass := by
    change (∫ z, (fun p => F p ^ 2) (ρ • z)) = _
    rw [Measure.integral_comp_smul_of_nonneg volume (fun p => F p ^ 2) ρ (hR := hρ.le),
      show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin, smul_eq_mul]
    rfl
  have hWMass (i : Fin (d + e)) : (∫ z, W i z) = if i ∈ A then ρ^(-3 : ℤ) * fMass else gMass := by
    by_cases hi : i ∈ A
    · simpa only [W, hi, ite_true] using hScaled
    · simp only [W, hi, ite_false, gMass]
  have hV : Integrable V volume := Integrable.fin_nat_prod hW
  have hVMass : (∫ x, V x) = (ρ^(-3 : ℤ)) ^ 2 * fMass ^ 2 * gMass ^ (d + e - 2) := by
    have hActive : Finset.univ.filter (fun i : Fin (d + e) => i ∈ A) = A := by
      ext i
      simp
    have hRest : Finset.univ.filter (fun i : Fin (d + e) => i ∉ A) = Aᶜ := by
      ext i
      simp
    change (∫ x : Shell (d + e), ∏ i, W i (x i)) = _
    simp_rw [integral_fintype_prod_volume_eq_prod, hWMass]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hActive, hRest, Finset.card_compl,
      Fintype.card_fin, hA, mul_pow]
  have hOne : Integrable (fun _ : Spins (d + e) => (1 : ℝ)) Measure.count :=
    integrable_count_iff.2 (hasSum_fintype _).summable
  have hVMode : Integrable (fun a : Modes (d + e) => V a.1) (dm (d + e)) := by
    simpa only [dm, mul_one] using hV.mul_prod hOne
  have hJoin : MeasurePreserving (joinEquiv d e) μ (dm (d + e)) := by
    simpa only [funext (joinEquiv_apply (d := d) (n := e)), Function.uncurry_def] using join_preserving d e
  have hP : Integrable P μ := hJoin.integrable_comp_of_integrable hVMode
  have hPMass : (∫ p, P p ∂μ) = (ρ^(-3 : ℤ)) ^ 2 * M := by
    change (∫ p, V (joinEquiv d e p).1 ∂μ) = _
    rw [hJoin.integral_comp' (fun a : Modes (d + e) => V a.1)]
    calc
      _ = (∫ x, V x) * spinMass := by
        simpa only [dm, spinMass, mul_one] using
          (integral_prod_mul (μ := volume) (ν := Measure.count) V (fun _ : Spins (d + e) => (1 : ℝ)))
      _ = _ := by rw [hVMass]; dsimp only [M]; ring
  have hSquare (p : Modes d × Modes e) : ‖K p‖ ^ 2 ≤ P p := by
    let x := (join p.1 p.2).1
    calc
      _ ≤ (∏ i, if i ∈ A then F (ρ • x i) else G (x i)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hDom p) 2
      _ = ∏ i, W i (x i) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [W, hi]
      _ = P p := by simp only [P, V, x, joinEquiv_apply]
  have hK₂ : Integrable (fun p => ‖K p‖ ^ 2) μ := by
    refine hP.mono' (hK.norm.pow_const (2 : ℕ)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSquare p
  let hL := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).2 hK₂
  refine ⟨hL, ?_⟩
  rw [← kernel_norm hL]
  calc
    _ ≤ Real.sqrt (∫ p, P p ∂μ) := Real.sqrt_le_sqrt (integral_mono hK₂ hP hSquare)
    _ = _ := by
      rw [hPMass, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zpow_nonneg hρ.le _)]
      exact mul_comm _ _

/-- The two-slot L² bound gives the same decay for the operator on the
third inverse joint energy graph. -/
theorem labSplit_pure_price (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4)
    {F G : Space3 → ℝ} (hmF : Measurable F) (hmG : Measurable G)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    ∃ C ≥ (0 : ℝ), ∀ (A : Finset (Fin (d + e))), A.card = 2 → ∀ (ρ : ℝ), 0 < ρ →
      ∀ (K : Modes d × Modes e → ℂ), Measurable K →
        (∀ p, let x := (join p.1 p.2).1; ‖K p‖ ≤ ∏ l, if l ∈ A then F (ρ • x l) else G (x l)) →
        ∃ T : Op H, ‖T‖ ≤ C * ρ^(-3 : ℤ) ∧
          ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 3 w) := by
  obtain ⟨A, hA, hLift⟩ := labSplitHigherNormal_jointEnergy S hh hde
  obtain ⟨B, hB, hNorm⟩ := labSplit_pure_norm (d := d) (e := e) hmF hmG hF hG
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro slots hSlots ρ hρ K hK hDom
  obtain ⟨hMem, hPrice⟩ := hNorm slots hSlots ρ hρ K hK hDom
  obtain ⟨T, hT, hEntry⟩ := hLift hMem
  exact ⟨T, (hT.trans (mul_le_mul_of_nonneg_left hPrice hA)).trans_eq (mul_assoc _ _ _).symm, hEntry⟩

end QG.Scalar.Fields
