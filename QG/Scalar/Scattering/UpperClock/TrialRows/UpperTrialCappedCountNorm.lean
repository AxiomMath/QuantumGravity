import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveNormalization
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The physical energy cuts and the smooth count factors preserve a
sharp diagonal bound when the original equal-degree rows are summed
over all active and spectator occupations. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialCartesianAnnularRow from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

variable {c : Constants} (x : Realized c)
variable {V : Set Space3} (hV : MeasurableSet V)
variable {m : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (m+2) → Shell (m+2) × Shell (m+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r B a D : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)

local notation "Q" => x.F.energy.P (Iic (c.mass * (4*a*r^2)))
local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))
local notation "T" => trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f 0
local notation "A[" s "," d "]" => trialAnnularFockSlice x.F hV (m+2) (m+2) s d r
  (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d)

include hf in
/-- A bound on the diagonal of each capped physical occupation row
passes to the full two-sided count-window sum with its original
coefficient and the same constant. -/
theorem trialCappedCountQuadratic (hSupport : ∀ y, B < y → f y = 0)
    (hD : 0 ≤ D)
    (hSlice : ∀ (z : ℕ × ℕ) (u : x.H.E),
      0 ≤ (⟪Q u, A[Prod.fst z,Prod.snd z] (Q u)⟫_ℂ).re ∧
      (⟪Q u, A[Prod.fst z,Prod.snd z] (Q u)⟫_ℂ).re ≤ D * ‖trialAnnularProjection x.F hV (z.1+(m+2)) z.2 (Q u)‖ ^ 2)
    (u : x.H.E) :
    0 ≤ (⟪u, (Q * T * Q) u⟫_ℂ).re ∧ (⟪u, (Q * T * Q) u⟫_ℂ).re ≤ D * ‖u‖ ^ 2 := by
  let v := Q u
  let b (z : ℕ × ℕ) := (f (((z.1+(m+2) : ℕ) : ℝ) / r^2))^2
  let J (z : ℕ × ℕ) := b z * (⟪v, A[Prod.fst z,Prod.snd z] v⟫_ℂ).re
  let e (z : ℕ × ℕ) := ‖trialAnnularProjection x.F hV (z.1+(m+2)) z.2 v‖ ^ 2
  have hW := trialWindowedCartesianFockSeries_hasSum x hV hR hmK hC hK hr hB f hf hSupport 0 v
  have hsum : HasSum J (⟪v, T v⟫_ℂ).re := by
    refine (Complex.reCLM.hasSum ((innerSL ℂ v).hasSum hW)).congr_fun fun z => ?_
    symm
    change ((⟪v, (f _ : ℂ) • ((f _ : ℂ) • A[Prod.fst z,Prod.snd z] v)⟫_ℂ)).re = J z
    rw [inner_smul_right, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, ← pow_two]
  have hJ (z : ℕ × ℕ) : 0 ≤ J z ∧ J z ≤ D * e z := by
    have hz := hSlice z u
    refine ⟨mul_nonneg (sq_nonneg _) hz.1, ?_⟩
    refine (mul_le_of_le_one_left hz.1 ?_).trans hz.2
    have h := hf (((z.1+(m+2) : ℕ) : ℝ) / r^2)
    change _ ^ 2 ≤ 1
    nlinarith [abs_le.mp h]
  have hUpper : Summable (fun z => D * e z) :=
    (trialAnnularProjection_sq_summable x.F hV (m+2) v).mul_left D
  have hV₂ : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hQ : ‖Q‖ ≤ 1 := by
      rw [← boundedInd x.F.energy measurableSet_Iic]
      refine boundedNorm _ (indBB measurableSet_Iic) zero_le_one fun t => ?_
      by_cases ht : t ∈ Iic (c.mass * (4*a*r^2)) <;> simp [ind, ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [v, one_mul] using (ContinuousLinearMap.le_of_opNorm_le Q hQ u)) 2
  have hDiag : ⟪u, (Q * T * Q) u⟫_ℂ = ⟪v, T v⟫_ℂ := by
    simp only [v, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
      (x.F.energy.symm _ measurableSet_Iic).adjoint_eq]
  rw [hDiag, ← hsum.tsum_eq]
  refine ⟨tsum_nonneg (fun z => (hJ z).1), ?_⟩
  calc
    (∑' z, J z) ≤ ∑' z, D * e z := hsum.summable.tsum_le_tsum (fun z => (hJ z).2) hUpper
    _ = D * ∑' z, e z := tsum_mul_left
    _ ≤ D * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left (trialAnnularProjection_sq_tsum_le x.F hV (m+2) v) hD
    _ ≤ _ := mul_le_mul_of_nonneg_left hV₂ hD

include hf in
/-- The bound obtained on the capped equal-degree rows also holds
after the physical Fock dilation, with the same norm budget. -/
theorem trialPhysicalCappedCount_norm_le (hSupport : ∀ y, B < y → f y = 0)
    (hD : 0 ≤ D) (hT : IsSelfAdjoint T)
    (hSlice : ∀ (z : ℕ × ℕ) (u : x.H.E),
      0 ≤ (⟪Q u, A[Prod.fst z,Prod.snd z] (Q u)⟫_ℂ).re ∧
      (⟪Q u, A[Prod.fst z,Prod.snd z] (Q u)⟫_ℂ).re ≤ D * ‖trialAnnularProjection x.F hV (z.1+(m+2)) z.2 (Q u)‖ ^ 2) :
    ‖P * carry (x.F.scaling r) T * P‖ ≤ D := by
  have hr₀ := zero_lt_one.trans_le hr
  rw [trialPhysicalTaylorWick_pulledCap x hr₀ T]
  refine (carryBound _ _).trans ?_
  let S := Q * T * Q
  have hQ := x.F.energy.symm (Iic (c.mass * (4*a*r^2))) measurableSet_Iic
  have hS : IsSelfAdjoint S := by
    change star (Q * T * Q) = Q * T * Q
    simp only [star_mul, hT.star_eq, hQ.star_eq]
    exact (mul_assoc _ _ _).symm
  rw [show Q * T * Q = S from rfl, S.norm_eq_iSup_rayleighQuotient hS.isSymmetric]
  apply ciSup_le
  intro u
  obtain ⟨h₀,h₁⟩ := trialCappedCountQuadratic x hV hR hmK hC hK hr hB f hf
    hSupport hD hSlice u
  have hRe : (⟪S u, u⟫_ℂ).re = (⟪u, S u⟫_ℂ).re := by rw [← Complex.conj_re, inner_conj_symm]
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  change |(⟪S u, u⟫_ℂ).re / ‖u‖ ^ 2| ≤ D
  rw [hRe, abs_of_nonneg (div_nonneg h₀ (sq_nonneg _))]
  by_cases h : ‖u‖ = 0
  · simp [h, hD]
  exact (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr h₁

end QG.Scalar.Scattering
