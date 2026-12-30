import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

/-! Exact energy support and fixed laboratory graphs for a diagonal slab
unitary on the original spectral resolution. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open private rareReturn_scaled_power_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

variable {H : Hilbert}

private theorem outer_projection_of_subset (E : Spectrum H) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hIJ : I ⊆ J) (v : H.E) :
    E.P J (E.P I v) = E.P I v := by
  rw [show E.P J (E.P I v) = (E.P J * E.P I) v from rfl, ← E.inter _ _ hJ hI,
    inter_eq_right.mpr hIJ]

/-- A diagonal slab unitary transfers energy cutoffs with the within-slab
ratio. The initial slab may contain zero energy because its action there
is the identity. This argument applies to the full strong sum. -/
theorem rareReturn_outer_diagonal_transfer (E : Spectrum H) (I : ℕ → Set ℝ)
    (hI : ∀ j, MeasurableSet (I j)) (hDisjoint : Pairwise fun i j => Disjoint (I i) (I j))
    (hCover : (⋃ j, I j) = univ) {r : ℝ} (hr : 1 ≤ r)
    (hRatio : ∀ j ≠ 0, ∀ {d : ℝ}, (I j ∩ Iic d).Nonempty → I j ⊆ Iic (r*d))
    (U : Unitary H H) (hInitial : ∀ v, U (E.P (I 0) v) = E.P (I 0) v)
    (hDiagonal : ∀ j v, E.P (I j) (U v) = U (E.P (I j) v))
    {d : ℝ} (hd : 0 < d) {v : H.E} (hv : E.P (Iic d) v = v) :
    E.P (Iic (r*d)) (U v) = U v := by
  have hSum : HasSum (fun j => E.P (I j) (U v)) (U v) := by
    simpa only [hCover, E.unit, one_apply_eq_self] using E.add I hI hDisjoint (U v)
  refine ((hSum.mapL (E.P (Iic (r*d)))).congr_fun ?_).unique hSum
  intro j
  symm
  change E.P (Iic (r*d)) (E.P (I j) (U v)) = E.P (I j) (U v)
  by_cases hj : j = 0
  · subst j
    rw [hDiagonal, hInitial, ← hv]
    have hComm : E.P (I 0) (E.P (Iic d) v) = E.P (Iic d) (E.P (I 0) v) := by
      change (E.P (I 0) * E.P (Iic d)) v = (E.P (Iic d) * E.P (I 0)) v
      rw [← E.inter _ _ (hI 0) measurableSet_Iic, ← E.inter _ _ measurableSet_Iic (hI 0),
        inter_comm]
    rw [hComm]
    exact outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (le_mul_of_one_le_left hd.le hr)) _
  by_cases hHit : (I j ∩ Iic d).Nonempty
  · exact outer_projection_of_subset E (hI j) measurableSet_Iic (hRatio j hj hHit) _
  have hEmpty : I j ∩ Iic d = ∅ := Set.not_nonempty_iff_eq_empty.mp hHit
  have hZero : E.P (I j) v = 0 := by
    calc
      E.P (I j) v = (E.P (I j) * E.P (Iic d)) v := by
        change E.P (I j) v = E.P (I j) (E.P (Iic d) v)
        rw [hv]
      _ = E.P ∅ v := by rw [← E.inter _ _ (hI j) measurableSet_Iic, hEmpty]
      _ = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
  rw [hDiagonal, hZero, map_zero, map_zero]

/-- The fixed-ratio energy-support law supplies a laboratory graph bound on
the maximal shifted energy graph, with no increase of the input order.
The homogeneous tail estimate applies to arbitrary states. -/
theorem rareReturn_outer_graphControl_of_transfer (E : Spectrum H) (hE : E.nonnegative)
    (U : Unitary H H) {r : ℝ} (hr : 0 < r)
    (hTransfer : ∀ d > (0 : ℝ), ∀ v, E.P (Iic d) v = v →
      E.P (Iic (r*d)) (U v) = U v) : GraphControl E U := by
  intro p hp
  let T : Op H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let A := r^p * ‖T‖
  let C := (2 : ℝ)^p * (1+A)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨p, C, hp, hC, ?_⟩
  intro v
  let u : H.E := v
  let y := E.power p v
  have hy : Graph (E.power p) u y := ⟨v.property, rfl⟩
  have hInNorm : ‖u‖ ≤ ‖y‖ := by
    obtain ⟨z, hz, hN⟩ := powerMono hE hp hy
    rwa [← (powerZero E _ _).mp hz] at hN
  rcases hp.eq_or_lt with rfl | hp'
  · refine ⟨U u, (powerZero E _ _).mpr rfl, ?_⟩
    rw [U.norm_map]
    exact hInNorm.trans (le_mul_of_one_le_left (norm_nonneg _) (by
      dsimp only [C, A]
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)))
  let f := radialFockEnergySymbol 0 p
  have hf : Measurable f := radialFockEnergySymbol_measurable 0 p
  obtain ⟨w, hw, hwN⟩ := graphOfDomination hf (powerMeas p) hy zero_le_one (by
    filter_upwards [positiveAE hE u] with e he
    simp only [f, radialFockEnergySymbol, powerSymbol, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he p), Real.norm_of_nonneg (Real.rpow_nonneg
        (add_nonneg zero_le_one he) p), one_mul]
    exact Real.rpow_le_rpow he (le_add_of_nonneg_left zero_le_one) hp)
  obtain ⟨z, hz, hzN⟩ := rareReturn_homogeneous_of_transfer E hE T hr hp' hTransfer hw
  have hSum := graphAdd (measurable_const (a := (1 : ℂ))) hf (graphConst E (T u) 1) hz
  have hz₀ : Graph (E.mult ((fun _ => (1 : ℂ)) + f)) (T u) (T u + z) := by
    simpa only [one_smul] using hSum
  obtain ⟨g, hg, hgN⟩ := graphOfDomination (powerMeas p) (measurable_const.add hf) hz₀
    (show 0 ≤ (2 : ℝ)^p by positivity) (by
      filter_upwards [positiveAE hE (T u)] with e he
      have h₀ : 0 ≤ (1 + e)^p := by positivity
      have h₁ : 0 ≤ 1 + e^p := by positivity
      simp only [f, Pi.add_apply, radialFockEnergySymbol, powerSymbol, zero_add,
        ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
      simpa only [one_mul, Real.one_rpow] using
        rareReturn_scaled_power_add (L := 1) (by norm_num) he hp)
  have hTNorm : ‖T u‖ ≤ ‖y‖ := by
    change ‖U u‖ ≤ ‖y‖
    rw [U.norm_map]
    exact hInNorm
  rw [one_mul] at hwN
  refine ⟨g, hg, hgN.trans ?_⟩
  calc
    _ ≤ 2^p * (‖T u‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 2^p * (‖y‖ + A*‖y‖) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hTNorm (hzN.trans (mul_le_mul_of_nonneg_left hwN hA))) (by positivity)
    _ = C * ‖y‖ := by dsimp only [C]; ring

end QG.Scalar.Fields
