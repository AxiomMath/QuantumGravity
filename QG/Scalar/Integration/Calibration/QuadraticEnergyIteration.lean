import QG.Scalar.Integration.Calibration.CubicGraphInterpolation
import QG.Scalar.Integration.Calibration.FreeGraphCommutant
import QG.Scalar.Fields.Returns.Closing.RareReturnWickControl

/-! Interpolation of the shifted-energy conjugation along the Wick group. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private def shiftedConjugate (A : Spectrum H) (V : ℝ → Unitary H H) (t : ℝ) (v : H.E) : H.E := by
  classical
  exact if hv : V t v ∈ (A.power 1).domain then V (-t) (A.power 1 ⟨V t v, hv⟩) else 0

private theorem shiftedConjugate_eq (A : Spectrum H) (V : ℝ → Unitary H H) {t : ℝ} {v w : H.E}
    (hw : Graph (A.power 1) (V t v) w) : shiftedConjugate A V t v = V (-t) w := by
  obtain ⟨hv, rfl⟩ := hw
  rw [shiftedConjugate, dite_eq_left hv]

private theorem shiftedConjugate_step (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    {v : H.E} (hv : v ∈ (A.power 1).domain) (t : ℝ) :
    Graph (A.power 1) (V t v) (V t (shiftedConjugate A V t v)) := by
  let u := A.power 1 ⟨V t v, hPreserve t v hv⟩
  have hu : Graph (A.power 1) (V t v) u := ⟨hPreserve t v hv, rfl⟩
  rwa [shiftedConjugate_eq A V hu, hGroup, add_neg_cancel, hZero]

private theorem shiftedConjugate_exchange (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    {v : H.E} (hv : v ∈ (A.power 1).domain) (t s : ℝ) :
    shiftedConjugate A V (t + s) v = V (-s) (shiftedConjugate A V t (V s v)) := by
  have he := shiftedConjugate_step A V hGroup hZero hPreserve hv (t+s)
  rw [← hGroup t s v] at he
  rw [shiftedConjugate_eq A V he, hGroup, hGroup,
    show -s + -t + (t+s) = 0 by ring, hZero]

private theorem shiftedConjugate_symm (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    {v w : H.E} (hv : v ∈ (A.power 1).domain) (hw : w ∈ (A.power 1).domain) (t : ℝ) :
    ⟪shiftedConjugate A V t v, w⟫_ℂ = ⟪v, shiftedConjugate A V t w⟫_ℂ := by
  rw [← (V t).inner_map_map (shiftedConjugate A V t v) w,
    ← (V t).inner_map_map v (shiftedConjugate A V t w)]
  exact symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint A 1))
    (shiftedConjugate_step A V hGroup hZero hPreserve hv t)
    (shiftedConjugate_step A V hGroup hZero hPreserve hw t)

private def thirdEnergyDifference (A : Spectrum H) (V : ℝ → Unitary H H)
    (r s : ℝ) (v : H.E) : H.E :=
  shiftedConjugate A V (r + 3*s) v - (3 : ℝ) • shiftedConjugate A V (r + 2*s) v +
    (3 : ℝ) • shiftedConjugate A V (r + s) v - shiftedConjugate A V r v

private theorem thirdEnergyDifference_symm (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    {v w : H.E} (hv : v ∈ (A.power 1).domain) (hw : w ∈ (A.power 1).domain) (r s : ℝ) :
    ⟪thirdEnergyDifference A V r s v, w⟫_ℂ = ⟪v, thirdEnergyDifference A V r s w⟫_ℂ := by
  simp only [thirdEnergyDifference, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right, shiftedConjugate_symm A V hGroup hZero hPreserve hv hw]

private theorem thirdEnergyDifference_exchange (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    {v : H.E} (hv : v ∈ (A.power 1).domain) (r s : ℝ) :
    thirdEnergyDifference A V (r+s) s v = V (-s) (thirdEnergyDifference A V r s (V s v)) := by
  unfold thirdEnergyDifference
  rw [show r+s+3*s = (r+3*s)+s by ring, show r+s+2*s = (r+2*s)+s by ring,
    show r+s+s = (r+s)+s by ring]
  simp only [shiftedConjugate_exchange A V hGroup hZero hPreserve hv, map_add, map_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

private theorem energyRecurrence_of_thirdScalar (A : Spectrum H) (V : ℝ → Unitary H H)
    (hGroup : ∀ r s v, V r (V s v) = V (r + s) v) (hZero : ∀ v, V 0 v = v)
    (hPreserve : ∀ t v, v ∈ (A.power 1).domain → V t v ∈ (A.power 1).domain)
    (hScalar : ∀ r s : ℝ, ∃ z : ℂ, ∀ v ∈ (A.power 1).domain, thirdEnergyDifference A V r s v = z • v)
    {v : H.E} (hv : v ∈ (A.power 1).domain) (s : ℝ) :
    let F := fun n : ℕ => shiftedConjugate A V ((n : ℝ) * s) v
    ∀ n, F (n + 4) = (4 : ℝ) • F (n + 3) - (6 : ℝ) • F (n + 2) + (4 : ℝ) • F (n + 1) - F n := by
  intro F n
  let r := (n : ℝ) * s
  obtain ⟨z, hz⟩ := hScalar r s
  have he := thirdEnergyDifference_exchange A V hGroup hZero hPreserve hv r s
  rw [hz _ (hPreserve s v hv), map_smul, hGroup, neg_add_cancel, hZero, ← hz _ hv] at he
  have heq (j : ℕ) : ((n + j : ℕ) : ℝ) * s = r + (j : ℝ) * s := by
    rw [Nat.cast_add]; dsimp only [r]; ring
  simp only [F, heq, Nat.cast_ofNat, Nat.cast_one, one_mul]
  unfold thirdEnergyDifference at he
  rw [show r + s + 3 * s = r + 4 * s by ring, show r+s+2*s = r+3*s by ring,
    show r+s+s = r+2*s by ring] at he
  change shiftedConjugate A V (r + 4*s) v = (4 : ℝ) • shiftedConjugate A V (r + 3*s) v -
    (6 : ℝ) • shiftedConjugate A V (r + 2*s) v +
    (4 : ℝ) • shiftedConjugate A V (r + s) v - shiftedConjugate A V r v
  linear_combination (norm := module) he

/-- Once the first shifted energy has scalar third differences under
a Wick group, four bounded-time samples give a polynomial full graph bound.
The sample time is chosen from the available weighted generator bounds. -/
theorem wickPowerPolynomial_of_scalarThirdDifference (S : Sectors H) (B : WhiteBasis)
    (P : WickForm) {A : Spectrum H} (hA : A.nonnegative) {K : ℕ → ℝ}
    (hG : P.GraphControl S B A K)
    (hScalar : ∀ r s : ℝ, ∃ z : ℂ, ∀ v ∈ (A.power 1).domain,
      thirdEnergyDifference A (P.action S B) r s v = z • v)
    (m : ℕ) (t : ℝ) {v w : H.E} (hv : Graph (A.power m) v w) :
    let M := 1 + ∑ i ∈ Finset.range (m+1), K i
    A.graphBound m (P.action S B t v) ((4 * (3 * M * |t| + 5) ^ 3 * Real.exp 2) ^ m * ‖w‖) := by
  intro M
  let V := P.action S B
  have hSum : 0 ≤ ∑ i ∈ Finset.range (m+1), K i := Finset.sum_nonneg fun i _ => hG.nonneg i
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hDom (s : ℝ) (v : H.E) (hv : v ∈ (A.power 1).domain) : V s v ∈ (A.power 1).domain := by
    obtain ⟨w, hw⟩ := graphExists.mp hv
    obtain ⟨y, hy, _⟩ := hG.action_bound hA 1 s (by simpa only [Nat.cast_one] using hw)
    simpa only [Nat.cast_one] using hy.choose
  let N := ⌈3 * M * |t|⌉₊ + 1
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by dsimp only [N]; omega)
  have hLow : 3 * M * |t| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)
  have hHigh : (N : ℝ) + 3 ≤ 3 * M * |t| + 5 := by
    have hCeil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * M * |t|)
    dsimp only [N]
    push_cast
    linarith
  let s := t / N
  have hTime : (N : ℝ) * s = t := by dsimp only [s]; field_simp
  have hSmall (i : Fin 4) (j : ℕ) (hj : j ≤ m) : K j * |(i : ℝ) * s| ≤ 1 := by
    have hi : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show (i : ℕ) ≤ 3 by omega)
    have hjK : K j ≤ M := by
      have h := Finset.single_le_sum (f := K) (fun k _ => hG.nonneg k) (Finset.mem_range.mpr (by omega : j < m+1))
      dsimp only [M]; linarith
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [s]
    simp only [abs_div, abs_of_pos hN, ← mul_div_assoc, div_le_iff₀ hN, one_mul]
    calc
      _ ≤ M * (3 * |t|) := by gcongr
      _ = 3 * M * |t| := by ring
      _ ≤ _ := hLow
  apply conjugatedEnergy_power_graph hA (V t) (by positivity) _ hv
  intro j hj a b hab
  have had : a ∈ (A.power 1).domain := powerDomainAnti hA
    (show (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 1 j) hab.choose
  let F (n : ℕ) := shiftedConjugate A V ((n : ℝ) * s) a
  have hRec := energyRecurrence_of_thirdScalar A V (P.group S B) (P.action_zero S B) hDom hScalar had s
  have hSample (i : Fin 4) : A.graphBound j (F i) (Real.exp 2 * ‖b‖) := by
    let r := ((i : ℕ) : ℝ) * s
    obtain ⟨b', hb', hbN⟩ := hG.action_bound hA (j+1) r hab
    have hSumOrder : ((j+1 : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; ring
    rw [hSumOrder] at hb'
    obtain ⟨z', h₁, h₂⟩ := (powerAdd hA 1 (Nat.cast_nonneg j) _ _).mp hb'
    obtain ⟨z, hz, hzN⟩ := hG.action_bound hA j (-r) h₂
    change A.graphBound j (shiftedConjugate A V r a) _
    rw [shiftedConjugate_eq A V h₁]
    refine ⟨z, hz, hzN.trans ?_⟩
    have hExp (k : ℕ) (hk : k ≤ m) : Real.exp (K k * |r|) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (hSmall i k hk)
    rw [abs_neg]
    calc
      _ ≤ Real.exp 1 * (Real.exp 1 * ‖b‖) := by
        have hB : ‖b'‖ ≤ Real.exp 1 * ‖b‖ := hbN.trans
          (mul_le_mul_of_nonneg_right (hExp (j+1) (by omega)) (norm_nonneg _))
        exact mul_le_mul (hExp j (by omega)) hB (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; norm_num
  obtain ⟨y, hy, hY⟩ := graphBound_of_cubicSequence F hRec hSample N
  have hEq : F N = shiftedConjugate A V t a := by
    change shiftedConjugate A V ((N : ℝ) * s) a = _
    rw [hTime]
  refine ⟨F N, y, ?_, hy, hY.trans ?_⟩
  · rw [hEq]
    exact shiftedConjugate_step A V (P.group S B) (P.action_zero S B) hDom had t
  · calc
      _ ≤ 4 * (3 * M * |t| + 5)^3 * (Real.exp 2 * ‖b‖) := by gcongr
      _ = _ := by ring

end QG.Scalar.Integration
