import QG.Canonical.PilotSettings
import QG.Canonical.StationFlags
import QG.Spectral.Compact

/-! The physical quadrature graphs give the ladder and shifted count tests
in the returned ordinary frame. -/

noncomputable section

open QG.ScalarModel QG.Canonical.PilotSettings QG.Canonical.StationFlags
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

private theorem axisTest (T : OscFrame w ι) (i : ι) (b : Bool) (n : ι → ℕ)
    (a : T.rem.E) (v y : x.H.E) (h : Graph (w.Φ (axis T (i,b))).operator v y) :
    let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let up := (Real.sqrt ((n i : ℝ) + 1) : ℂ) * ⟪T.V (changeNumber n i (n i+1)) a,v⟫_ℂ
    let down := (Real.sqrt (n i : ℝ) : ℂ) * ⟪T.V (changeNumber n i (n i-1)) a,v⟫_ℂ
    ⟪T.V n a,y⟫_ℂ = if b then (-Complex.I * r) * (up - down) else r * (up + down) := by
  have hs : (w.Φ (axis T (i,b))).operator.IsFormalAdjoint (w.Φ (axis T (i,b))).operator :=
    realSymmetric (w.Φ (axis T (i,b))) (f := id) measurable_id
  have hColumn := T.numbers i n a
  dsimp only at hColumn ⊢
  cases b
  · rw [← symmetricPair hs hColumn.1 h]
    simp only [Bool.false_eq_true, ite_false, ← Complex.coe_smul,
      inner_smul_left, inner_add_left, Complex.conj_ofReal]
  · rw [← symmetricPair hs hColumn.2 h]
    simp only [ite_true, ← Complex.coe_smul, inner_smul_left, inner_sub_left,
      map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal, div_eq_mul_inv, Complex.ofReal_inv]

private theorem pairedShifts (r s t A B C D : ℂ) (hr : r * r = 1/2) :
    r * (s * (r * (A + B)) + t * (r * (C + D))) +
      (-Complex.I * r) * (s * ((-Complex.I * r) * (A - B)) -
        t * ((-Complex.I * r) * (C - D))) =
    s * B + t * C := calc
  _ = (r*r) * (s*(A+B) + t*(C+D)) +
      (Complex.I^2 * (r*r)) * (s*(A-B) - t*(C-D)) := by ring
  _ = _ := by rw [Complex.I_sq, hr]; ring

private theorem axisSquaresTest (T : OscFrame w ι) (i : ι) (n : ι → ℕ) (a : T.rem.E)
    (v : x.H.E) (y z : AxisIndex ι → x.H.E)
    (hy : ∀ j, Graph (w.Φ (axis T j)).operator v (y j))
    (hz : ∀ j, Graph (w.Φ (axis T j)).operator (y j) (z j)) :
    ⟪T.V n a,z (i,false)⟫_ℂ + ⟪T.V n a,z (i,true)⟫_ℂ =
      ((2 * (n i : ℝ) + 1 : ℝ) : ℂ) * ⟪T.V n a,v⟫_ℂ := by
  let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hr : r * r = 1/2 := by
    dsimp only [r]
    rw [← Complex.ofReal_mul, ← mul_inv, ← pow_two,
      Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Complex.ofReal_inv]
    norm_num
  let up := changeNumber n i (n i + 1)
  let down := changeNumber n i (n i - 1)
  let s : ℂ := Real.sqrt ((n i : ℝ) + 1)
  let t : ℂ := Real.sqrt (n i : ℝ)
  let backUp := (Real.sqrt (up i : ℝ) : ℂ) * ⟪T.V (changeNumber up i (up i-1)) a,v⟫_ℂ
  let backDown := (Real.sqrt ((down i : ℝ) + 1) : ℂ) *
    ⟪T.V (changeNumber down i (down i+1)) a,v⟫_ℂ
  have hpair : ⟪T.V n a,z (i,false)⟫_ℂ + ⟪T.V n a,z (i,true)⟫_ℂ =
      s * backUp + t * backDown := by
    rw [axisTest T i false n a _ _ (hz (i,false)),
      axisTest T i true n a _ _ (hz (i,true))]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [axisTest T i false up a _ _ (hy (i,false)), axisTest T i false down a _ _ (hy (i,false)),
      axisTest T i true up a _ _ (hy (i,true)), axisTest T i true down a _ _ (hy (i,true))]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact pairedShifts r s t _ backUp backDown _ hr
  have hup : s * backUp = (((n i : ℝ) + 1 : ℝ) : ℂ) * ⟪T.V n a,v⟫_ℂ := by
    have hreturn : changeNumber up i (up i-1) = n := by
      simp only [up, changeNumber, Function.update_self, Nat.add_sub_cancel,
        Function.update_idem, Function.update_eq_self]
    have hocc : (up i : ℝ) = (n i : ℝ) + 1 := by
      simp only [up, changeNumber, Function.update_self, Nat.cast_add, Nat.cast_one]
    dsimp only [s, backUp]
    rw [hocc, hreturn, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt]
    positivity
  have hdown : t * backDown = ((n i : ℝ) : ℂ) * ⟪T.V n a,v⟫_ℂ := by
    by_cases hn : n i = 0
    · simp only [t, hn, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · have hoccNat : down i + 1 = n i := by
        have hle : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr hn
        simpa only [down, changeNumber, Function.update_self] using Nat.sub_add_cancel hle
      have hocc : (down i : ℝ) + 1 = (n i : ℝ) := by exact_mod_cast hoccNat
      have hreturn : changeNumber down i (down i+1) = n := by
        rw [hoccNat]
        simp only [down, changeNumber, Function.update_idem, Function.update_eq_self]
      dsimp only [t, backDown]
      rw [hocc, hreturn, ← mul_assoc, ← Complex.ofReal_mul, ← pow_two,
        Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hpair, hup, hdown, ← add_mul, ← Complex.ofReal_add]
  congr 2
  ring

theorem stationForceCount {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (u : ι → Bool → ℝ)
    (v : x.H.E) (y z : AxisIndex ι → x.H.E)
    (hy : ∀ j, Graph (w.Φ (axis T j)).operator v (y j))
    (hz : ∀ j, Graph (w.Φ (axis T j)).operator (y j) (z j)) (μ : ℝ) :
    let X := ∑ j : AxisIndex ι, u j.1 j.2 • y j
    let N := (1/2:ℝ) • ((∑ j, z j) - (Fintype.card ι : ℝ) • v) - μ • v
    (∀ n a, ⟪T.V n a,X⟫_ℂ = ⟪ladder T u n a,v⟫_ℂ) ∧
    ∀ n a, ⟪T.V n a,N⟫_ℂ =
      (((∑ i, (n i:ℝ))-μ:ℝ):ℂ) * ⟪T.V n a,v⟫_ℂ := by
  intro X N
  constructor
  · intro n a
    change ⟪T.V n a,∑ j : AxisIndex ι, u j.1 j.2 • y j⟫_ℂ = ⟪ladder T u n a,v⟫_ℂ
    rw [inner_sum, Fintype.sum_prod_type, ladder, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [← Complex.coe_smul, inner_smul_right, axisTest T i true n a _ _ (hy (i,true)),
      axisTest T i false n a _ _ (hy (i,false)), ite_true, Bool.false_eq_true, ite_false,
      inner_add_left, inner_sub_left, inner_smul_left, map_mul, map_inv₀, Complex.conj_I,
      Complex.conj_ofReal, div_eq_mul_inv, Complex.ofReal_inv]
    ring
  · intro n a
    have hsum : ⟪T.V n a,∑ j, z j⟫_ℂ =
        ((2 * (∑ i, (n i : ℝ)) + (Fintype.card ι : ℝ) : ℝ) : ℂ) * ⟪T.V n a,v⟫_ℂ := calc
      _ = (∑ i, ((2 * (n i : ℝ) + 1 : ℝ) : ℂ)) * ⟪T.V n a,v⟫_ℂ := by
        rw [inner_sum, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, add_comm]
        exact axisSquaresTest T i n a v y z hy hz
      _ = _ := by
        rw [← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
    change ⟪T.V n a,(1/2:ℝ) • ((∑ j, z j) - (Fintype.card ι : ℝ) • v) - μ • v⟫_ℂ = _
    simp only [inner_sub_right, ← Complex.coe_smul, inner_smul_right, hsum, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

end QG.Scalar.Measurements.Stations
