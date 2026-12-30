import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberFiniteCapWeyl
import QG.Scalar.Fields.Returns.Sharp.SharpReturnDomain
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Spectral.Continuous

/-! A power graph estimate for Weyl displacement with a fixed one-order loss. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalNumberWeylGraph
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open QG.Scalar.Fields (isClosed_spectralGraphBound)
open PhysicalNumberFiniteCapWeyl
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private boundedSub from QG.Spectral.Continuous

variable {H : Hilbert} {hbar : ℝ}

private theorem band_norm_le (S : Spectrum H) {a b : ℝ} (ha : 0 < a) (m : ℕ)
    {v w : H.E} (h : Graph (S.power (m + 1 : ℕ)) v w) :
    ‖S.P (Ioc a b) v‖ ≤ (a ^ (m + 1))⁻¹ * ‖w‖ := by
  have hMeas : MeasurableSet (Ioc a b) := measurableSet_Ioc
  have hBound : ∀ x : ℝ, ‖ind (Ioc a b) x‖ ≤ (a ^ (m + 1))⁻¹ * ‖powerSymbol ((m + 1 : ℕ) : ℝ) x‖ := by
    intro x
    by_cases hx : x ∈ Ioc a b
    · have hx' : a ≤ 1 + x := by linarith [hx.1]
      rw [ind, indicator_of_mem hx, Pi.one_apply, norm_one, powerSymbol, Real.rpow_natCast,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (ha.le.trans hx') _),
        inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ ha.le hx' _
    · simp only [ind, indicator_of_notMem hx, norm_zero]
      positivity
  obtain ⟨z, hz, hZ⟩ := graphOfDomination (indBB hMeas).1 (powerMeas _) h
    (by positivity) (Eventually.of_forall hBound)
  have hz' := graphBounded S (indBB hMeas) v
  rw [boundedInd S hMeas] at hz'
  rwa [graphUnique hz' hz]

private theorem split_cap (S : Spectrum H) {a b : ℝ} (hab : a ≤ b) (v : H.E) :
    S.P (Iic b) v = S.P (Iic a) v + S.P (Ioc a b) v := by
  have hSymbol : ind (Iic b) - ind (Iic a) = ind (Ioc a b) := by
    funext x
    by_cases hx : x ≤ a
    · simp [ind, hx, hx.trans hab, not_lt_of_ge hx]
    · have hx' : a < x := lt_of_not_ge hx
      by_cases hb : x ≤ b
      · simp [ind, hx, hb, show x ∈ Ioc a b from ⟨hx', hb⟩]
      · simp [ind, hx, hb, show x ∉ Ioc a b from fun h => hb h.2]
  have hDiff := boundedSub S (indBB (measurableSet_Iic (a := b)))
    (indBB (measurableSet_Iic (a := a))) v
  rw [hSymbol, boundedInd S measurableSet_Ioc, boundedInd S measurableSet_Iic,
    boundedInd S measurableSet_Iic] at hDiff
  exact (eq_add_of_sub_eq' hDiff.symm)

/-- The original Weyl displacement maps order `m + 1` to order `m` with a
polynomial in its own amplitude, uniformly in all number cuts. -/
theorem displacement_number_graph (F : Fock H hbar) {f : Amp} (hf : Amplitude f)
    (m : ℕ) {v w : H.E} (hv : Graph (F.number.power (m + 1 : ℕ)) v w) :
    F.number.graphBound m (F.D f v)
      (3 * (Real.exp 4 * m.factorial * (6 * (1 + (normAmp f)^2))^m) * ‖w‖) := by
  let S := F.number
  let μ := (normAmp f)^2
  let C := Real.exp 4 * m.factorial * (6 * (1 + μ))^m
  have hC : 0 ≤ C := by dsimp [C, μ]; positivity
  have hμ : 0 ≤ μ := sq_nonneg _
  let r (n : ℕ) : ℝ := (2 : ℝ)^n
  have hr (n : ℕ) : 1 ≤ r n := one_le_pow₀ (by norm_num)
  have hrStep (n : ℕ) : r (n + 1) = 2 * r n := by
    dsimp only [r]
    exact (pow_succ _ _).trans (mul_comm _ _)
  have hDom (q : ℝ) (hq : 1 ≤ q) : 2 * (1 + 2*q + μ) ≤ (6 * (1 + μ)) * q := by
    nlinarith [mul_nonneg hμ (sub_nonneg.mpr hq)]
  let P (n : ℕ) := S.P (Iic (r n))
  have hBase : S.graphBound m (F.D f (P 0 v)) (C * ‖w‖) := by
    obtain ⟨z, hz, hZ⟩ := displacement_finite_count_graph F hf (zero_le_one.trans (hr 0)) m v
    refine ⟨z, hz, hZ.trans ?_⟩
    have hQ : 2 * (1 + r 0 + μ) ≤ 6 * (1 + μ) := by
      change 2 * (1 + (2 : ℝ)^0 + μ) ≤ _
      norm_num
      linarith
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ _) (by positivity))
      (powerExpansive (number_nonnegative F) (by positivity) hv) (norm_nonneg _) hC
  have hBand (n : ℕ) :
      S.graphBound m (F.D f (S.P (Ioc (r n) (r (n + 1))) v)) ((C * ‖w‖) * (r n)⁻¹) := by
    let B := Ioc (r n) (r (n + 1))
    let y := S.P B v
    have hP : P (n + 1) y = y := by
      change (S.P (Iic (r (n + 1))) * S.P B) v = _
      rw [← S.inter _ _ measurableSet_Iic measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Iic_self]
    have hr₀ : 0 < r n := zero_lt_one.trans_le (hr n)
    obtain ⟨z, hz, hZ⟩ := displacement_finite_count_graph F hf
      (zero_le_one.trans (hr (n + 1))) m y
    change Graph (S.power m) (F.D f (P (n + 1) y)) z at hz
    rw [hP] at hz
    refine ⟨z, hz, hZ.trans ?_⟩
    have hY := band_norm_le S (b := r (n + 1)) hr₀ m hv
    change ‖y‖ ≤ _ at hY
    have hCoeff : Real.exp 4 * m.factorial * (2 * (1 + r (n + 1) + μ))^m ≤ C * (r n)^m := by
      dsimp only [C]
      rw [hrStep, mul_assoc (Real.exp 4 * ↑m.factorial), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hDom _ (hr n)) _)
        (by positivity)
    change (Real.exp 4 * m.factorial * (2 * (1 + r (n + 1) + μ))^m) * ‖y‖ ≤ _
    calc
      _ ≤ C * (r n)^m * ((r n ^ (m + 1))⁻¹ * ‖w‖) :=
        mul_le_mul hCoeff hY (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hFinite (n : ℕ) : S.graphBound m (F.D f (P n v)) ((C * ‖w‖) * (3 - 2 * (r n)⁻¹)) := by
    induction n with
    | zero => convert hBase using 1; norm_num [r]
    | succ n ih =>
      obtain ⟨u, hu, hU⟩ := ih
      obtain ⟨z, hz, hZ⟩ := hBand n
      have hSplit := split_cap S (show r n ≤ r (n + 1) by rw [hrStep]; linarith [hr n]) v
      change P (n + 1) v = _ at hSplit
      refine ⟨u + z, ?_, (norm_add_le ..).trans ((add_le_add hU hZ).trans ?_)⟩
      · rw [hSplit, map_add]
        exact graphMem.mpr ((S.power m).graph.add_mem (graphMem.mp hu) (graphMem.mp hz))
      · rw [hrStep, mul_inv_rev]
        apply le_of_eq
        ring
  have hRadius : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have hLimit : Tendsto (fun n => F.D f (P n v)) atTop (𝓝 (F.D f v)) := by
    apply ((F.D f).continuous.tendsto v).comp
    simpa only [P, r, Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (spectrum_Iic_tendsto S v).comp hRadius
  apply (isClosed_spectralGraphBound S m _).mem_of_tendsto hLimit
  apply Eventually.of_forall
  intro n
  obtain ⟨z, hz, hZ⟩ := hFinite n
  refine ⟨z, hz, hZ.trans ?_⟩
  rw [mul_assoc (3 : ℝ), mul_comm 3]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

end QG.Scalar.Geometry.PhysicalNumberWeylGraph
