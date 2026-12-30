import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceLift
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProduct
import Mathlib.Data.Nat.Choose.Sum

/-! Three deterministic derivatives of a translated exterior probe quartet. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields
open private tracePairProduct tracePairIntegral tracePairIntegral_bound tracePair_integral_eq
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem linear_jet_le (L : E →L[ℝ] F) (z : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m L z‖ ≤ ‖L‖ * (1 + ‖z‖) := by
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _))
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun w => L w) = fun _ => L from
      funext fun w => L.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg z))
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
      positivity

private theorem fitted_bilinear_jets (P : F →L[ℝ] G →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {f : E → F} {g : E → G} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (z : E) {A B : ℝ} (hA : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k f z‖ ≤ A)
    (hB : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k g z‖ ≤ B) :
    ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (fun w => P (f w) (g w)) z‖ ≤ 8 * (A * B) := by
  intro m hm
  have hA₀ := (norm_nonneg _).trans (hA 0 (by decide))
  have hB₀ := (norm_nonneg _).trans (hB 0 (by decide))
  have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  refine (P.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg z (by exact_mod_cast hm) hP).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i (by have := Finset.mem_range.mp hi; omega))
          (hB (m - i) ((Nat.sub_le _ _).trans hm)) (norm_nonneg _) hA₀) (by positivity)
    _ = 2 ^ m * (A * B) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 8 * (A * B) := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ m ≤ 8 from (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm).trans_eq
        (by norm_num)) (mul_nonneg hA₀ hB₀)

variable {Y S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Keep the same two Plancherel profiles and the same two supremum profiles
through the third deterministic derivative of one ordered quartet. -/
theorem physicalTrace_fitted_quartet_jets (β : S → ℝ) (hβ : ContDiff ℝ 3 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 3, ∀ p, ‖iteratedFDeriv ℝ m β p‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (L : E →L[ℝ] Lp ℝ 2 μ) (V : E →L[ℝ] Lp ℝ ⊤ μ)
    (l v : E → Y → ℝ)
    (hL : ∀ z, ⇑(L z) =ᵐ[μ] l z) (hV : ∀ z, ⇑(V z) =ᵐ[μ] v z) :
    let I (z : E) := ∫ y, (l z y * l z y) * (v z y * v z y) * β (Q y z) ∂μ
    let B₃ := ∑ i ∈ Finset.range 4, |B i| * K ^ i
    ContDiff ℝ 3 I ∧
      (∀ z, Integrable (fun y => (l z y * l z y) * (v z y * v z y) * β (Q y z)) μ) ∧
      ∀ m ≤ 3, ∀ z, ‖iteratedFDeriv ℝ m I z‖ ≤
        4096 * (‖L‖ ^ 2 * ‖V‖ ^ 2) * B₃ * (1 + ‖z‖) ^ 4 := by
  intro I B₃
  have hB₀ : ∀ p, ‖β p‖ ≤ B 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hB 0 (by decide)
  have hm (z : E) : AEStronglyMeasurable (fun y => β (Q y z)) μ :=
    hβ.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ S z).continuous.comp_aestronglyMeasurable hQMeas)
  have hp (z : E) : MemLp (fun y => β (Q y z)) ⊤ μ :=
    memLp_top_of_bound (hm z) (B 0) (.of_forall fun y => hB₀ (Q y z))
  let c (z : E) := (hp z).toLp (fun y => β (Q y z))
  have hc (z : E) : ⇑(c z) =ᵐ[μ] fun y => β (Q y z) := (hp z).coeFn_toLp
  obtain ⟨hcDiff, hcBound⟩ :=
    physicalTrace_projectedLp_jets 3 β hβ Q hQMeas hK hQ B hB hc
  let P := tracePairProduct μ
  let T := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
  let J := tracePairIntegral μ
  let a (z : E) := P (L z) (L z)
  let d (z : E) := T (V z) (V z)
  let g (z : E) := T (d z) (c z)
  have hP : ‖P‖ ≤ 1 := (norm_holderL_le (mul ℝ ℝ)).trans registeredTrace_mul_norm_le
  have hT : ‖T‖ ≤ 1 := (norm_holderL_le (mul ℝ ℝ)).trans registeredTrace_mul_norm_le
  have hJ : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact opNorm_le_bound _ (norm_nonneg u) (tracePairIntegral_bound μ u)
  have ha : ContDiff ℝ 3 a := (P.contDiff.comp L.contDiff).clm_apply L.contDiff
  have hd : ContDiff ℝ 3 d := (T.contDiff.comp V.contDiff).clm_apply V.contDiff
  have hg : ContDiff ℝ 3 g := (T.contDiff.comp hd).clm_apply hcDiff
  have hRep (z : E) : (fun y => L z y * L z y * g z y) =ᵐ[μ]
      fun y => (l z y * l z y) * (v z y * v z y) * β (Q y z) := by
    filter_upwards [hL z, hV z, hc z, coeFn_holder (r := ⊤) (mul ℝ ℝ) (V z) (V z),
      coeFn_holder (r := ⊤) (mul ℝ ℝ) (d z) (c z)] with y hly hvy hcy hdy hgy
    change d z y = V z y * V z y at hdy
    change g z y = d z y * c z y at hgy
    simp only [hly, hgy, hdy, hvy, hcy, mul_assoc]
  have hI : I = fun z => J (a z) (g z) := by
    funext z
    rw [show J (a z) (g z) = ∫ y, L z y * L z y * g z y ∂μ from
      tracePair_integral_eq μ (L z) (L z) (g z)]
    exact integral_congr_ae (hRep z).symm
  refine ⟨hI.symm ▸ (J.contDiff.comp ha).clm_apply hg,
    fun z => (registeredTrace_pair_integrable μ (L z) (L z) (g z)).congr (hRep z), ?_⟩
  intro m hms z
  let R := 1 + ‖z‖
  let A := ‖L‖ * R
  let D := ‖V‖ * R
  have hc₃ (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k c z‖ ≤ B₃ := by
    refine (hcBound k hk z).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
    exact Finset.single_le_sum (f := fun i : ℕ => |B i| * K ^ i)
      (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hK _))
      (show k ∈ Finset.range 4 from Finset.mem_range.mpr (by omega))
  have ha₃ := fitted_bilinear_jets P hP L.contDiff L.contDiff z
    (fun k _ => linear_jet_le L z k) (fun k _ => linear_jet_le L z k)
  have hd₃ := fitted_bilinear_jets T hT V.contDiff V.contDiff z
    (fun k _ => linear_jet_le V z k) (fun k _ => linear_jet_le V z k)
  have hg₃ := fitted_bilinear_jets T hT hd hcDiff z hd₃ hc₃
  rw [hI]
  exact (fitted_bilinear_jets J hJ ha hg z ha₃ hg₃ m hms).trans_eq (by
    change 8 * ((8 * (A * A)) * (8 * ((8 * (D * D)) * B₃))) = _
    dsimp only [A, D, R]
    ring)

end QG.Scalar.Fields
