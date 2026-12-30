import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountFullGenerator
import QG.Scalar.Fields.Transfers.MovingOrderedWaitMixedCountEnergy
import QG.Scalar.Fields.Transfers.MovingOrderedWaitBoundedCountShift

/-! Summation of normalized clipped count commutators on the full energy graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open Canonical.CellRegion Canonical.RadialDelay
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  distinguishedGraphInverseSymbol_apply from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph
open private trialShellEnergyWeight_bound trialShellEnergyInverse_bound
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitMixedCountEnergy

variable {H : Hilbert} {E : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}

private theorem trialShellEnergyWeight_inverse (ha : 0 < a) (i p : ℕ) :
    graphInverse E p * trialShellEnergyWeight E a i p = E.P (trialShell a i) := by
  let g := distinguishedGraphInverseSymbol p
  let f := (trialShell a i).indicator fun e => (((1+e)^p : ℝ) : ℂ)
  have hf : IsBoundedBorel f := by
    refine ⟨(by fun_prop : Measurable fun e : ℝ => (((1+e)^p : ℝ) : ℂ)).indicator
      measurableSet_Icc, (1 + 2*a*(2 : ℝ)^i)^p, ?_⟩
    intro e
    by_cases he : e ∈ trialShell a i
    · have he₀ : 0 ≤ e := (by positivity : 0 ≤ a*(2 : ℝ)^i/2).trans he.1
      rw [show f e = _ from indicator_of_mem he _, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right he.2 1) _
    · rw [show f e = _ from indicator_of_notMem he _, norm_zero]
      positivity
  ext v : 1
  change E.bounded g (E.bounded f v) = _
  have hMeas : MeasurableSet (trialShell a i) := measurableSet_Icc
  rw [boundedMul E (distinguishedGraphInverseSymbol_borel p) hf, ← boundedInd E hMeas]
  refine boundedCongr E (bbMul (distinguishedGraphInverseSymbol_borel p) hf)
    (indBB hMeas) ?_
  apply ae_of_all
  intro e
  by_cases h : e ∈ trialShell a i
  · have he : 0 ≤ e := (by positivity : 0 ≤ a*(2 : ℝ)^i/2).trans h.1
    simp only [Pi.mul_apply, f, ind, indicator_of_mem h, Pi.one_apply]
    rw [distinguishedGraphInverseSymbol_apply p he, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  · simp only [Pi.mul_apply, f, ind, indicator_of_notMem h, mul_zero]

/-- A normalized regulator commutator with two-sided dyadic support gains
two inverse energy powers. The formula also applies on the initial shells. -/
theorem trial_regulator_mixed_shell {a : ℝ} (ha : 0 < a) (i p : ℕ)
    (R : Op H) (hRight : R * E.P (trialShell a i) = R) :
    ‖trialShellEnergyWeight E a i p * R * graphInverse E (p+2)‖ ≤
      (((4 : ℝ)^p * (2/a)^2) * ((2 : ℝ)^i)⁻¹^2)*‖R‖ := by
  let Q := E.P (trialShell a i)
  let W := trialShellEnergyWeight E a i p
  let r := (2 : ℝ)^i
  let G := graphInverse E (p+2)
  have hr : 0 < r := pow_pos (by norm_num) _
  have hRatio : (1+2*a*r)^p * ((1+a*r/2)^(p+2))⁻¹ ≤ (4 : ℝ)^p*(2/a)^2*r⁻¹^2 := by
    have hLow : 0 < a*r/2 := by positivity
    have hUpper : 1+2*a*r ≤ 4*(1+a*r/2) := by linarith
    calc
      _ ≤ (4*(1+a*r/2))^p * ((1+a*r/2)^(p+2))⁻¹ := by gcongr
      _ = (4 : ℝ)^p * ((1+a*r/2)⁻¹)^2 := by rw [mul_pow,pow_add]; field_simp
      _ ≤ (4 : ℝ)^p * ((a*r/2)⁻¹)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hLow (le_add_of_nonneg_left zero_le_one)) _) (by positivity)
      _ = _ := by field_simp
  change ‖W*R*G‖ ≤ _
  have he : W*R*G = W*R*(Q*G) := by rw [← mul_assoc (W*R), mul_assoc W R Q, hRight]
  rw [he]
  calc
    _ ≤ (‖W‖*‖R‖)*‖Q*G‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((1+2*a*r)^p*‖R‖)*((1+a*r/2)^(p+2))⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (trialShellEnergyWeight_bound E ha i p) (norm_nonneg _))
        (trialShellEnergyInverse_bound E ha i (p+2)) (norm_nonneg _) (by positivity)
    _ = ((1+2*a*r)^p*((1+a*r/2)^(p+2))⁻¹)*‖R‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)

/-- Pass the mixed commutator through the strong infinite shell sum. The
output graph witness is the sum of the normalized shell commutators. -/
theorem trial_full_regulator_mixed (hE : E.nonnegative)
    (D : TrialShellBounds E A a ζ) (B W : Op H)
    (hBP : ∀ j, Commute B (E.P (trialShell a j)))
    (C : H.E → H.E)
    (hC : ∀ u e, Graph E.operator u e → HasSum (fun j => (B*A j-A j*B) u) (C u))
    (p : ℕ) (hW : Commute W (graphInverse E (p+2))) (K : ℕ → ℝ) (hK : Summable K)
    (hNorm : ∀ j, ‖trialShellEnergyWeight E a j p * ((B*A j-A j*B)*W) *
      graphInverse E (p+2)‖ ≤ K j) :
    ∀ v, ∃ y, C ((graphInverse E (p+2) * W) v) = graphInverse E p y ∧
      ‖y‖ ≤ (∑' j, K j)*‖v‖ := by
  intro v
  let J := graphInverse E
  let R (j : ℕ) := B*A j-A j*B
  have hJ : J (p+2) (W v) = J 1 (J (p+1) (W v)) := by
    rw [show p+2 = 1+(p+1) by omega, graphInverse_add hE]
  have hGraph : ∃ e, Graph E.operator (J (p+2) (W v)) e := by
    rw [hJ]
    refine ⟨J (p+1) (W v) - J 1 (J (p+1) (W v)), (powerOne E _ _).mp ?_⟩
    rw [sub_add_cancel]
    simpa only [Nat.cast_one] using
      (graphInverse_iff hE 1 _ (J (p+1) (W v))).mpr rfl
  let S (j : ℕ) := trialShellEnergyWeight E a j p * (R j * W) * J (p+2)
  have hSn (j : ℕ) : ‖S j v‖ ≤ K j * ‖v‖ := (S j).le_of_opNorm_le (hNorm j) v
  have hS := Summable.of_norm_bounded (hK.mul_right ‖v‖) hSn
  have hSNorm : Summable fun j => ‖S j v‖ := Summable.of_norm_bounded (hK.mul_right ‖v‖)
    (fun j => (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hSn j))
  obtain ⟨e,he⟩ := hGraph
  have hSum := hC (J (p+2) (W v)) e he
  have hReal (j : ℕ) : J p (S j v) = R j (J (p+2) (W v)) := by
    have hKey : E.P (trialShell a j) * R j = R j := by
      change E.P (trialShell a j) * (B*A j-A j*B) = B*A j-A j*B
      rw [mul_sub, ← mul_assoc, ← (hBP j).eq, mul_assoc,
        (D.support j).1, ← mul_assoc, (D.support j).1]
    have hEq : J p * S j = R j * J (p+2) * W := by
      calc
        _ = (J p * trialShellEnergyWeight E a j p) * (R j * (W * J (p+2))) := by
          dsimp only [S]
          simp only [mul_assoc]
        _ = _ := by
          rw [trialShellEnergyWeight_inverse D.scale_pos, ← mul_assoc, hKey, hW.eq, ← mul_assoc]
    exact DFunLike.congr_fun hEq v
  exact ⟨∑' j, S j v, hSum.unique ((hS.hasSum.mapL (J p)).congr_fun (fun j => (hReal j).symm)),
    (norm_tsum_le_tsum_norm hSNorm).trans (by
      rw [← hK.tsum_mul_right]
      exact hSNorm.tsum_le_tsum hSn (hK.mul_right _))⟩

/-- The signed rows give a summable envelope for the clipped commutator,
uniformly in the regulator cap. -/
theorem trial_summable_clipped_mixed (S : Sectors H) (h : ℝ) (W : Windows)
    {aN : ℝ} (haN : 0 < aN) (ha : 0 < a)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    {ι : Type*} (s : ℕ → Finset ι) (T : ℕ → ι → Op H) (d : ℕ → ι → ℤ)
    (hT : ∀ i k, k ∈ s i → ∀ b, (S.fock h).number.P (Iic (b+(d i k : ℝ))) * T i k =
      T i k * (S.fock h).number.P (Iic b))
    (hN : ∀ i k, k ∈ s i → T i k * (S.fock h).number.P (Ici (trialOccupationFloor W aN i)) = T i k)
    (hE : ∀ i k, k ∈ s i → T i k * E.P (trialShell a i) = T i k)
    (hCP : ∀ (L m i : ℕ), Commute ((S.fock h).number.bounded (trialCountPowerClip L m))
      (E.P (trialShell a i)))
    (hNP : ∀ m i, Commute (graphInverse (S.fock h).number m) (E.P (trialShell a i)))
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hWidth : ∀ i k, k ∈ s i → |(d i k : ℝ)| ≤ δ i)
    {q K D : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2) (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ D*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, ∑ k ∈ s i, ‖T i k‖ ≤ K*scale i) (m p : ℕ) :
    let N := (S.fock h).number
    let A (i : ℕ) := ∑ k ∈ s i, T i k
    ∃ K' : ℕ → ℝ, Summable K' ∧ ∀ (L i : ℕ),
      let B := N.bounded (trialCountPowerClip L (m+1))
      ‖trialShellEnergyWeight E a i p * ((B*A i-A i*B)*graphInverse N m) *
        graphInverse E (p+2)‖ ≤ K' i := by
  intro N A
  let b (i : ℕ) := trialOccupationFloor W aN i
  let c := (4 : ℝ)^p * (2/a)^2
  let R (i : ℕ) := ∑ k ∈ s i, ‖T i k‖
  let w (i : ℕ) := δ i * (↑(m+1) : ℝ) * (1 + δ i/(1+b i))^m
  let K' (i : ℕ) := c * (scale i)⁻¹^2 * (R i * w i)
  have hb (i : ℕ) : 0 ≤ b i := by unfold b trialOccupationFloor; positivity
  have hSmall : ∀ᶠ i : ℕ in atTop, δ i/(1+b i) ≤ 1 := by
    have hGrow' : ∀ᶠ i : ℕ in atTop, |δ i| ≤ D*q^i := by
      simpa only [abs_of_nonneg (hδ _)] using hGrow
    have hs := trialOccupation_summable_count_envelope W haN hq hq₂ hStage δ hGrow'
    filter_upwards [hs.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with i hi
    have hr : 1 ≤ scale i := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left (div_nonneg (hδ i) (by positivity [hb i])) hr).trans
      (by simpa only [b,abs_of_nonneg (hδ _),mul_div_assoc] using hi)
  refine ⟨K', ?_, fun L i => ?_⟩
  · let g (i : ℕ) := (c*K*D*(↑(m+1) : ℝ)*2^m)*(q/2)^i
    have hg : Summable g := (summable_geometric_of_lt_one (by positivity : 0 ≤ q/2)
      (by linarith : q/2 < 1)).mul_left _
    apply hg.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hSmall,hGrow,hPrice] with i hi hDi hRi
    have hr : 0 < scale i := pow_pos (by norm_num) _
    have hR : 0 ≤ R i := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg (by dsimp [K', w, c]; positivity [hδ i, hb i])]
    calc
      K' i ≤ c*(scale i)⁻¹^2*((K*scale i)*(D*q^i*(↑(m+1) : ℝ)*2^m)) := by
        have hd : 0 ≤ δ i := hδ i
        have hb' : 0 ≤ b i := hb i
        have hw : w i ≤ D*q^i*(↑(m+1) : ℝ)*2^m := by
          unfold w
          exact mul_le_mul (mul_le_mul_of_nonneg_right hDi (by positivity))
            (pow_le_pow_left₀ (by positivity) (by linarith only [hi]) _)
            (by positivity) (mul_nonneg (hd.trans hDi) (by positivity))
        exact mul_le_mul_of_nonneg_left (mul_le_mul hRi hw (by unfold w; positivity [hδ i,hb i])
          (hR.trans hRi)) (by dsimp [c]; positivity)
      _ = g i := by
        unfold g
        rw [show (q/2)^i = q^i / scale i by rw [div_pow]; rfl]
        field_simp [hr.ne']
  · let B := N.bounded (trialCountPowerClip L (m+1))
    let U := graphInverse N m
    let P := E.P (trialShell a i)
    have hA : A i * P = A i := by
      rw [show A i = ∑ k ∈ s i, T i k from rfl,Finset.sum_mul]
      exact Finset.sum_congr rfl (hE i)
    have hSupport : ((B*A i-A i*B)*U)*P = (B*A i-A i*B)*U := by
      rw [mul_assoc,(hNP m i).eq, ← mul_assoc,sub_mul,mul_assoc B,hA,
        mul_assoc (A i),(hCP L (m+1) i).eq,← mul_assoc,hA]
    have hNorm : ‖(B*A i-A i*B)*U‖ ≤ R i * w i := by
      rw [show A i = ∑ k ∈ s i, T i k from rfl, Finset.sum_mul,Finset.mul_sum,
        ← Finset.sum_sub_distrib,Finset.sum_mul]
      calc
        _ ≤ ∑ k ∈ s i, ‖(B*T i k-T i k*B)*U‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s i, ‖T i k‖ * w i := by
          apply Finset.sum_le_sum
          intro k hk
          refine (trial_shift_countPowerClip_commutator S h (T i k) (d i k)
            (hT i k hk) (hb i) (hN i k hk) (by positivity : 0 ≤ (L : ℝ)) (m+1)).trans ?_
          simp only [Nat.add_sub_cancel]
          have hw := hWidth i k hk
          have hd : 0 ≤ δ i := hδ i
          have hb' : 0 ≤ b i := hb i
          unfold w
          gcongr
        _ = _ := (Finset.sum_mul _ _ _).symm
    exact (trial_regulator_mixed_shell ha i p _ hSupport).trans
      (mul_le_mul_of_nonneg_left hNorm (by positivity))

end QG.Scalar.Fields
