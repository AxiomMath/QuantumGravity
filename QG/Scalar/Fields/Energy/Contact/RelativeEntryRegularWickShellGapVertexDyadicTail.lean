import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFloors

/-! Apply the actual count floors to the dyadic free-energy graph sum. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

private theorem wickVertexDyadic_comp_Iio_mono {H : Hilbert} (E : Spectrum H)
    (D : Op H) {a b : ℝ} (hab : a ≤ b) (hD : D.comp (E.P (Iio b)) = 0) :
    D.comp (E.P (Iio a)) = 0 := by
  have hP : (E.P (Iio b)).comp (E.P (Iio a)) = E.P (Iio a) := by
    change E.P (Iio b) * E.P (Iio a) = E.P (Iio a)
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_eq_right.mpr (Iio_subset_Iio hab)]
  calc
    D.comp (E.P (Iio a)) = (D.comp (E.P (Iio b))).comp (E.P (Iio a)) := by
      rw [ContinuousLinearMap.comp_assoc, hP]
    _ = 0 := by rw [hD, ContinuousLinearMap.zero_comp]

/-- The energy and squared-energy support of a physical count-cut defect with threshold
`⌊r² j⁻¹⁄⁸⌋₊` imply the explicit floors. -/
theorem wickVertexDyadic_defectFloors {H : Hilbert} (E Sq : Spectrum H) (D : Op H)
    {ħ r j ℓ : ℝ} (hħ : 0 ≤ ħ) (hr : 0 < r) (hℓ : 0 < ℓ) :
    let m := ⌊r^2 * j^(-1/8 : ℝ)⌋₊
    let e := ħ / (24*r*ℓ)
    D.comp (E.P (Iio (e*((m : ℝ)+1)))) = 0 →
    D.comp (Sq.P (Iio (e^2*((m : ℝ)+1)))) = 0 →
    D.comp (E.P (Iio (ħ*r*j^(-1/8 : ℝ)/(24*ℓ)))) = 0 ∧
      D.comp (Sq.P (Iio (ħ^2*j^(-1/8 : ℝ)/(24*ℓ)^2))) = 0 := by
  intro m e hE hSq
  obtain ⟨h₁, h₂⟩ := wickVertexDyadic_countFloors hħ hr hℓ
  exact ⟨wickVertexDyadic_comp_Iio_mono E D h₁ hE, wickVertexDyadic_comp_Iio_mono Sq D h₂ hSq⟩

/-- At a common late start, the true first-energy floors of the count
defects dominate the geometric progression `(√2)^n` uniformly over the
allowed stages. The independent squared-energy floor remains available
for every term. -/
theorem wickVertexDyadic_tail_hasSum {H : Hilbert} (E Sq : Spectrum H) (hE : E.nonnegative)
    {ħ : ℝ} (hħ : 0 < ħ) :
    ∃ d₀ : ℕ, ∀ {d : ℕ}, d₀ ≤ d →
    ∀ (J : ℕ → ℝ) (D : ℕ → Op H) (p : ℕ) {K h : ℝ},
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let m (n : ℕ) := ⌊(r n)^2 * (J n)^(-1/8 : ℝ)⌋₊
    let e (n : ℕ) := ħ / (24 * r n * ℓ n)
    let Q (n : ℕ) := ħ^2 * (J n)^(-1/8 : ℝ) / (24 * ℓ n)^2
    (∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + r n)) →
    (∀ n, (D n).comp (E.P (Iio (e n * ((m n : ℝ)+1)))) = 0 ∧
      (D n).comp (Sq.P (Iio ((e n)^2 * ((m n : ℝ)+1)))) = 0) →
    0 ≤ K → 0 ≤ h → h < (Real.sqrt 2)^p → (∀ n, ‖D n‖ ≤ K*h^n) →
    ∃ T : Op H,
      HasSum (fun n => (D n).comp (graphInverse E p)) T ∧
      ‖T‖ ≤ K / (1 - h/(Real.sqrt 2)^p) ∧
      ∀ {v V : H.E}, Graph (E.power p) v V →
        HasSum (fun n => D n v) (T V) ∧
        ∀ a b : ℝ, E.P (Iio a) v = v → Sq.P (Iio b) v = v →
          (∀ n, a ≤ (Real.sqrt 2)^n ∨ b ≤ Q n) → T V = 0 := by
  have hEventually := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (wickVertexDyadic_firstFloor_late hħ)
  obtain ⟨d₀, hStart⟩ := eventually_atTop.1 hEventually
  refine ⟨d₀, ?_⟩
  intro d hd J D p K h r ℓ m e Q hj hD hK hh hGrowth hNorm
  let A (n : ℕ) := ħ * r n * (J n)^(-1/8 : ℝ) / (24 * ℓ n)
  have hFloor (n : ℕ) : (Real.sqrt 2)^n ≤ A n := by
    have hRadius := hStart (d+n) (hd.trans (Nat.le_add_right d n)) (J n) (hj n).1 (hj n).2
    have hSqrt : (Real.sqrt 2)^n ≤ Real.sqrt (r n) := by
      apply (Real.le_sqrt (by positivity) (by unfold r; positivity)).2
      unfold r
      rw [pow_right_comm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n d)
    exact hSqrt.trans hRadius
  have hSupport (n : ℕ) : (D n).comp (E.P (Iio (A n))) = 0 ∧
      (D n).comp (Sq.P (Iio (Q n))) = 0 := by
    have hℓ : 0 < ℓ n := by
      unfold ℓ wickVertexDyadicStageLength
      have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hj n).1])
      have hLogLog : 0 ≤ Real.log (1 + Real.log (J n)) := Real.log_nonneg (by linarith)
      linarith
    exact wickVertexDyadic_defectFloors E Sq (D n) hħ.le
      (by unfold r; positivity) hℓ (hD n).1 (hD n).2
  have hRoot : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hγ₀, hγ, hPrice⟩ := wickVertexDyadic_geometric_price p D A hRoot hh hK hGrowth hFloor hNorm
  obtain ⟨T, hSum, hBound, hEval⟩ := wickVertexDyadic_defectSum E Sq hE p D A Q
    (fun n => (by positivity : 0 ≤ (Real.sqrt 2)^n).trans (hFloor n))
    hSupport hγ₀ hγ hPrice
  refine ⟨T, hSum, hBound, ?_⟩
  intro v V hV
  obtain ⟨hAction, hZero⟩ := hEval hV
  refine ⟨hAction, fun a b ha hb hSep => hZero a b ha hb fun n => ?_⟩
  exact (hSep n).imp (fun h => h.trans (hFloor n)) id

end QG.Scalar.Fields
