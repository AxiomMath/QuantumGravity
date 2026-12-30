import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountCommutator
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountBudget

/-! Two additional free energy powers pay for the unscaled count commutator. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open Canonical.CellRegion Canonical.RadialDelay
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  distinguishedGraphInverseSymbol_apply from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

variable {H : Hilbert}

/-- Apply the positive energy weight on the actual dyadic shell, including
its endpoints. -/
def trialShellEnergyWeight (E : Spectrum H) (a : ℝ) (i p : ℕ) : Op H :=
  E.bounded ((trialShell a i).indicator fun e => (((1+e)^p : ℝ) : ℂ))

private theorem trialShellEnergyWeight_bound (E : Spectrum H) {a : ℝ} (ha : 0 < a) (i p : ℕ) :
    ‖trialShellEnergyWeight E a i p‖ ≤ (1+2*a*(2 : ℝ)^i)^p := by
  let f := (trialShell a i).indicator fun e => (((1+e)^p : ℝ) : ℂ)
  have hM (e : ℝ) : ‖f e‖ ≤ (1+2*a*(2 : ℝ)^i)^p := by
    by_cases he : e ∈ trialShell a i
    · have he₀ : 0 ≤ e := (by positivity : 0 ≤ a*(2 : ℝ)^i/2).trans he.1
      simp only [f, indicator_of_mem he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (1+e)^p)]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right he.2 1) _
    · simp only [f, indicator_of_notMem he, norm_zero]
      positivity
  have hf : IsBoundedBorel f := ⟨(by fun_prop : Measurable fun e : ℝ => (((1+e)^p : ℝ) : ℂ)).indicator
    measurableSet_Icc, _, hM⟩
  exact boundedNorm _ hf (by positivity) hM

private theorem trialShellEnergyInverse_bound (E : Spectrum H) {a : ℝ} (ha : 0 < a) (i p : ℕ) :
    ‖E.P (trialShell a i) * graphInverse E p‖ ≤ ((1+a*(2 : ℝ)^i/2)^p)⁻¹ := by
  let g := distinguishedGraphInverseSymbol p
  have hg := distinguishedGraphInverseSymbol_borel p
  have hm : MeasurableSet (trialShell a i) := measurableSet_Icc
  have hOp : E.P (trialShell a i) * graphInverse E p = E.bounded (ind (trialShell a i) * g) := by
    ext v : 1
    change E.P (trialShell a i) (E.bounded g v) = _
    rw [← boundedInd E hm,boundedMul E (indBB hm) hg]
  rw [hOp]
  apply boundedNorm _ (bbMul (indBB hm) hg) (by positivity)
  intro e
  by_cases he : e ∈ trialShell a i
  · have he₀ : 0 ≤ e := (by positivity : 0 ≤ a*(2 : ℝ)^i/2).trans he.1
    rw [Pi.mul_apply, ind, indicator_of_mem he, Pi.one_apply, one_mul,
      distinguishedGraphInverseSymbol_apply p he₀, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add_right he.1 1) p)
  · simp only [Pi.mul_apply, ind, indicator_of_notMem he, zero_mul, norm_zero]
    positivity

/-- The energy-weighted coefficient of the one-order-lower count
commutator gains two powers of the dyadic radius. All norms are on the
completed carrier, with the full number operator and original energy. -/
theorem trial_shift_mixed_count_energy (S : Sectors H) (h : ℝ) (T : Op H) (d : ℤ)
    (E : Spectrum H) {a : ℝ} (ha : 0 < a) (i m p : ℕ)
    (hT : ∀ b, (S.fock h).number.P (Iic (b+(d : ℝ))) * T = T * (S.fock h).number.P (Iic b))
    {b : ℝ} (hb : 0 ≤ b) (hSupport : T * (S.fock h).number.P (Ici b) = T)
    (hSmall : |(d : ℝ)| / (1+b) ≤ 1)
    (hE : T * E.P (trialShell a i) = T)
    (hEP : Commute ((S.fock h).number.P (Ici b)) (E.P (trialShell a i)))
    (hEG : Commute (graphInverse (S.fock h).number 1) (E.P (trialShell a i))) :
    let N := (S.fock h).number
    let G := graphInverse N
    let P := N.P (Ici b)
    let R := (d : ℂ) • (P*G 1)
    let C := T * (∑ k ∈ Finset.range m, (1+R)^k) * ((d : ℂ) • P)
    T*G m-G m*T = G m*C*G 1 ∧
      ‖trialShellEnergyWeight E a i p * C * graphInverse E (p+2)‖ ≤
        ((2 : ℝ)^m-1) * ‖T‖ * |(d : ℝ)| * ((4 : ℝ)^p * (2/a)^2) * ((2 : ℝ)^i)⁻¹^2 := by
  intro N G P R C
  obtain ⟨hComm,hC₀⟩ := trial_shift_number_commutator S h T d hT hb hSupport m
  have hC := hC₀ hSmall
  refine ⟨hComm,?_⟩
  let Q := E.P (trialShell a i)
  let U := ∑ k ∈ Finset.range m, (1+R)^k
  let V := (d : ℂ) • P
  have hV : Commute V Q := hEP.smul_left (d : ℂ)
  have hR : Commute (1+R) Q := (Commute.one_left Q).add_left ((hEP.mul_left hEG).smul_left (d : ℂ))
  have hU : Commute U Q := Commute.sum_left _ _ _ fun k _ => hR.pow_left k
  have hCQ : C*Q = C := by
    change T*U*V*Q = T*U*V
    rw [mul_assoc (T*U),hV.eq,← mul_assoc (T*U),mul_assoc T,hU.eq,← mul_assoc T,hE]
  let W := trialShellEnergyWeight E a i p
  let E' := graphInverse E (p+2)
  let r := (2 : ℝ)^i
  let K := ((2 : ℝ)^m-1)*‖T‖ * |(d : ℝ)|
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (norm_nonneg _)) (abs_nonneg _)
  have hr : 0 < r := pow_pos (by norm_num) _
  have hRatio : (1+2*a*r)^p * ((1+a*r/2)^(p+2))⁻¹ ≤ (4 : ℝ)^p*(2/a)^2*r⁻¹^2 := by
    have hLow : 0 < a*r/2 := by positivity
    have hDen : 0 < 1+a*r/2 := by positivity
    have hUpper : 1+2*a*r ≤ 4*(1+a*r/2) := by linarith
    calc
      _ ≤ (4*(1+a*r/2))^p * ((1+a*r/2)^(p+2))⁻¹ := by gcongr
      _ = (4 : ℝ)^p * ((1+a*r/2)⁻¹)^2 := by rw [mul_pow, pow_add]; field_simp
      _ ≤ (4 : ℝ)^p * ((a*r/2)⁻¹)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hLow (le_add_of_nonneg_left zero_le_one)) _) (by positivity)
      _ = _ := by field_simp
  change ‖W * C * E'‖ ≤ K * ((4 : ℝ)^p*(2/a)^2) * r⁻¹^2
  have hEq : W*C*E' = (W*C)*(Q*E') := by rw [← mul_assoc (W*C), mul_assoc W C Q, hCQ]
  rw [hEq]
  calc
    _ ≤ (‖W‖ * ‖C‖) * ‖Q*E'‖ := by
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((1+2*a*r)^p * K) * ((1+a*r/2)^(p+2))⁻¹ :=
      mul_le_mul (mul_le_mul (trialShellEnergyWeight_bound E ha i p) hC (norm_nonneg _) (by positivity))
        (trialShellEnergyInverse_bound E ha i (p+2)) (norm_nonneg _) (by positivity)
    _ = K * ((1+2*a*r)^p * ((1+a*r/2)^(p+2))⁻¹) := by ring
    _ ≤ K * ((4 : ℝ)^p*(2/a)^2*r⁻¹^2) := mul_le_mul_of_nonneg_left hRatio hK
    _ = _ := by ring

/-- Sum the mixed count defects of the actual signed rows using the
separate dyadic energy and quadratic occupation floors. The finite
initial shells do not need to satisfy the small-shift condition. -/
theorem trial_summable_mixed_count_energy (S : Sectors H) (h : ℝ) (W : Windows)
    (E : Spectrum H) {a aE : ℝ} (ha : 0 < a) (haE : 0 < aE)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    {ι : Type*} (s : ℕ → Finset ι) (T : ℕ → ι → Op H) (d : ℕ → ι → ℤ)
    (hT : ∀ i k, k ∈ s i → ∀ b, (S.fock h).number.P (Iic (b+(d i k : ℝ))) * T i k =
      T i k * (S.fock h).number.P (Iic b))
    (hN : ∀ i k, k ∈ s i → T i k * (S.fock h).number.P (Ici (trialOccupationFloor W a i)) = T i k)
    (hE : ∀ i k, k ∈ s i → T i k * E.P (trialShell aE i) = T i k)
    (hEP : ∀ i, Commute ((S.fock h).number.P (Ici (trialOccupationFloor W a i))) (E.P (trialShell aE i)))
    (hEG : ∀ i, Commute (graphInverse (S.fock h).number 1) (E.P (trialShell aE i)))
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hWidth : ∀ i k, k ∈ s i → |(d i k : ℝ)| ≤ δ i)
    {q K D : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2) (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ D*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, ∑ k ∈ s i, ‖T i k‖ ≤ K*scale i) (m p : ℕ) :
    let N := (S.fock h).number
    let A (i : ℕ) := ∑ k ∈ s i, T i k
    ∃ C : ℕ → Op H, (∀ i : ℕ,
      A i * graphInverse N m - graphInverse N m * A i = graphInverse N m * C i * graphInverse N 1) ∧
      Summable fun i => ‖trialShellEnergyWeight E aE i p * C i * graphInverse E (p+2)‖ := by
  intro N A
  let G := graphInverse N
  let P (i : ℕ) := N.P (Ici (trialOccupationFloor W a i))
  let R (i : ℕ) (k : ι) := (d i k : ℂ) • (P i * G 1)
  let C₀ (i : ℕ) (k : ι) := T i k * (∑ j ∈ Finset.range m, (1+R i k)^j) * ((d i k : ℂ) • P i)
  let C (i : ℕ) := ∑ k ∈ s i, C₀ i k
  have hFloor (i : ℕ) : 0 ≤ trialOccupationFloor W a i := by unfold trialOccupationFloor; positivity
  have hSmall : ∀ᶠ i : ℕ in atTop, δ i/(1+trialOccupationFloor W a i) ≤ 1 := by
    have hGrow' : ∀ᶠ i : ℕ in atTop, |δ i| ≤ D*q^i := by
      simpa only [abs_of_nonneg (hδ _)] using hGrow
    have hs := trialOccupation_summable_count_envelope W ha hq hq₂ hStage δ hGrow'
    filter_upwards [hs.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with i hi
    have hr : 1 ≤ scale i := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left (div_nonneg (hδ i) (by positivity [hFloor i])) hr).trans
      (by simpa only [abs_of_nonneg (hδ _),mul_div_assoc] using hi)
  have hEach (i : ℕ) (k : ι) (hk : k ∈ s i) (hi : δ i/(1+trialOccupationFloor W a i) ≤ 1) :=
    trial_shift_mixed_count_energy S h (T i k) (d i k) E haE i m p (hT i k hk) (hFloor i) (hN i k hk)
      ((div_le_div_of_nonneg_right (hWidth i k hk) (by positivity [hFloor i])).trans hi)
      (hE i k hk) (hEP i) (hEG i)
  refine ⟨C, ?_,?_⟩
  · intro i
    simp only [A,C,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact (trial_shift_number_commutator S h (T i k) (d i k) (hT i k hk)
      (hFloor i) (hN i k hk) m).1
  · let b := ((2 : ℝ)^m-1) * ((4 : ℝ)^p * (2/aE)^2)
    have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    let g (i : ℕ) := (b*K*D)*(q/2)^i
    have hg : Summable g := (summable_geometric_of_lt_one (by positivity : 0 ≤ q/2)
      (by linarith : q/2 < 1)).mul_left _
    apply hg.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hSmall,hGrow,hPrice] with i hi hGrowi hPricei
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hDi : 0 ≤ D*q^i := (hδ i).trans hGrowi
    have hRi : 0 < scale i := pow_pos (by norm_num) _
    change ‖trialShellEnergyWeight E aE i p * C i * graphInverse E (p+2)‖ ≤ _
    simp only [C,Finset.mul_sum,Finset.sum_mul]
    calc
      _ ≤ ∑ k ∈ s i, ‖trialShellEnergyWeight E aE i p * C₀ i k * graphInverse E (p+2)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ s i, (b*δ i*(scale i)⁻¹^2)*‖T i k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        refine (hEach i k hk hi).2.trans ?_
        have he : ((2 : ℝ)^m-1)*‖T i k‖ * |(d i k : ℝ)| * ((4 : ℝ)^p * (2/aE)^2) *
            ((2 : ℝ)^i)⁻¹^2 = (b* |(d i k : ℝ)| *(scale i)⁻¹^2)*‖T i k‖ := by
          simp only [b, scale]; ring
        rw [he]
        gcongr
        exact hWidth i k hk
      _ = (b*δ i*(scale i)⁻¹^2) * ∑ k ∈ s i, ‖T i k‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (b*(D*q^i)*(scale i)⁻¹^2)*(K*scale i) := by gcongr
      _ = g i := by
        unfold g
        rw [div_pow, ← show scale i = (2 : ℝ)^i from rfl]
        field_simp [hRi.ne']

end QG.Scalar.Fields
