import QG.Scalar.Scattering.DatedPackets.DatedColourPrice
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberRelative
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShell

/-! A number-graph estimate for the individual ideal cubic shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Dynamics.Radiation
open private datedColour_eventfixed from QG.Scalar.Scattering.DatedPackets.DatedColourPrice
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private wickVertexDyadic_numberDegree from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberRelative

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert}

private theorem cubic_count_power (S : Sectors H) (h : ℝ)
    {v z : H.E} (hz : Graph ((S.fock h).number.power 3) v z) (n : ℕ) :
    ‖orderedCount S n z‖ = (1+(n : ℝ))^3 * ‖orderedCount S n v‖ := by
  have hGraph := (S.number_graph (hbar := h) (powerMeas 3) v z).mp hz
  have hEq : orderedCount S n z = powerSymbol 3 n • orderedCount S n v := by
    apply S.ext
    intro m
    by_cases hm : m = n
    · subst m
      filter_upwards [orderedCount_wave_same S n z, orderedCount_wave_same S n v,
        hGraph n, S.wave_smul n (powerSymbol 3 n) (orderedCount S n v)] with k hZ hV hG hS
      rw [hZ, hS, Pi.smul_apply, hV, hG]
    · filter_upwards [orderedCount_wave_other S hm z, orderedCount_wave_other S hm v,
        S.wave_smul m (powerSymbol 3 n) (orderedCount S n v)] with k hZ hV hS
      rw [hZ, hS, Pi.smul_apply, hV, Pi.zero_apply, smul_zero]
  rw [hEq, norm_smul]
  rw [powerSymbol, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1+(n : ℝ))^3)]

private theorem cubic_count_bessel (S : Sectors H) (h : ℝ) (s : Finset ℕ) (v : H.E) :
    Real.sqrt (∑ n ∈ s, ‖orderedCount S n v‖^2) ≤ ‖v‖ := by
  have hBessel : (∑ n ∈ s, ‖orderedCount S n v‖^2) ≤ ‖v‖^2 := by
    change (∑ n ∈ s, ‖(S.fock h).number.P {(n : ℝ)} v‖^2) ≤ ‖v‖^2
    simp only [← boundedInd _ (measurableSet_singleton _)]
    rw [← one_mul (‖v‖^2)]
    apply wickVertexDyadic_fockBessel S s (fun _ => ShellObservable.number)
      (fun n => indBB (measurableSet_singleton (n : ℝ))) _ v
    intro m k
    change (∑ n ∈ s, ‖ind ({(n : ℝ)} : Set ℝ) (m : ℝ)‖^2) ≤ 1
    calc
      _ ≤ ∑ n ∈ s, if n = m then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n = m
        · subst n
          simp [ind]
        · have h' : (m : ℝ) ∉ ({(n : ℝ)} : Set ℝ) := by simpa [eq_comm] using hn
          simp [ind, h', hn]
      _ ≤ 1 := by by_cases hm : m ∈ s <;> simp [hm]
  exact (Real.sqrt_le_sqrt hBessel).trans_eq (Real.sqrt_sq (norm_nonneg v))

variable {c : Constants} {N : ℕ}

/-- Each reference shell is bounded by the order-three number graph norm,
uniformly in the shell and both reference cutoffs. -/
theorem newton_cubic_pure
    (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k i : ℕ, let D := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C R ρ w S D i (idealColourCutReferenceCap w D i)
        (idealColourCutReferenceProfile w D i) (V k i))
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S i (V k i) (v : H.E))
        atTop (𝓝 (T i v))) :
    ∃ K ≥ (0 : ℝ), ∀ i (v : (idealColourEnergyPower S c).domain) {z : H.E},
      Graph ((S.fock c.hbar).number.power 3) (v : H.E) z →
      ‖T i v‖ ≤ K * wickVertexDyadicStageLength (w.J i)^122 *
        (idealColourCutRadius w i)⁻¹ * ‖z‖ := by
  obtain ⟨K,hK,hForm⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  obtain ⟨_,_,hWindow⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  refine ⟨2*K, by positivity, ?_⟩
  intro i v z hz
  let r := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  let δ := K * ℓ^120 * r⁻¹
  have hδ : 0 ≤ δ := by positivity
  have hScale : 2*δ ≤ 2*K*ℓ^122*r⁻¹ := by
    have hPow : ℓ^120 ≤ ℓ^122 := pow_le_pow_right₀ hℓ (by decide)
    calc
      2*δ = (2*K)*ℓ^120*r⁻¹ := by dsimp only [δ]; ring
      _ ≤ (2*K)*ℓ^122*r⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (inv_nonneg.mpr hr.le)
  refine (le_of_tendsto (hT i v).norm (Eventually.of_forall fun k => ?_)).trans
    (mul_le_mul_of_nonneg_right hScale (norm_nonneg z))
  let D := (2*w.C₁+1)*((k : ℝ)+1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity [show 0 ≤ w.C₁ by linarith [w.energy, c.quantum]]
  let cap := idealColourCutReferenceCap w D i
  let F := idealColourCutReferenceProfile w D i
  have hF : ∀ a, |F a| ≤ 1 := idealColourCut_reference_bounded w D i
  have hCap : ∀ a, cap < a → F a = 0 := idealColourCut_reference_cutoff w D i
  let A := idealColourCutShell w S i (V k i)
  let P := orderedCount S
  let edge (m n : ℕ) := m+1 = n ∨ n+1 = m
  have hOff (m n : ℕ) (hmn : ¬edge m n) (x y : H.E) :
      ⟪P m x,A (P n y)⟫_ℂ = 0 := by
    have hBlock := wickVertexDyadic_projectedWindow_nonadjacent C c R ρ r ℓ (w.I i)
      S cap F D (w.C₁/r) (w.C₂/r^2) (V k i) (hV k i) (a := m) (b := n)
      (fun ⟨t, ht⟩ => hmn (by dsimp only [edge]; omega))
    have hZero : P m (A (P n y)) = 0 := DFunLike.congr_fun hBlock y
    have hAdj : (P m).adjoint = P m := orderedCount_adjoint S m
    rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, hZero, inner_zero_right]
  have hEntry (m n : ℕ) (hmn : edge m n) (x y : H.E) :
      ‖⟪P m x,A (P n y)⟫_ℂ‖ ≤
        δ * (‖P m x‖ * ((1+(n : ℝ))^3 * ‖P n y‖)) := by
    -- The input sector never tests the occupation profile above its own count.
    let G (a : ℕ) : ℝ := if a ≤ n then F a else 0
    have hG (a : ℕ) : |G a| ≤ 1 := by
      dsimp only [G]
      split
      · exact hF a
      · norm_num
    have hGCap (a : ℕ) (ha : n < a) : G a = 0 := ite_eq_right (not_le.mpr ha)
    have hSame (a : ℕ) (ha : (a : ℝ) < (n : ℝ)+1) : F a = G a := by
      have ha' : a < n+1 := by exact_mod_cast ha
      exact (ite_eq_left (Nat.le_of_lt_succ ha')).symm
    obtain ⟨U,_,hU,_⟩ := hWindow hr hℓ (w.I i) (w.meets i) (w.covers i) S hD n G hG hGCap
      le_rfl le_rfl
    let ann := {p : Space3 | ‖p‖ ∈ Icc (1/(24*r*ℓ)) (6/r)}
    have ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (((n : ℝ)+1)+1))
    let B := idealColourCutShell w S i U
    have hDefect : (A-B).comp Q = 0 :=
      (wickVertexDyadic_projectedWindowDefect C c R ρ hr hℓ (w.I i) (w.meets i) S
        cap n F G hF hG hCap hGCap hSame D (w.C₁/r) (w.C₂/r^2) (V k i) U (hV k i) hU).1
    have hLow : P n y ∈ orderedLow S n := by
      intro p hp
      exact (orderedCount_count S p n y).trans (ite_eq_right (ne_of_gt hp))
    have hAgree : A (P n y) = B (P n y) := by
      have hFix : Q (P n y) = P n y := datedColour_eventfixed S ha (by linarith) hLow
      have h := DFunLike.congr_fun hDefect (P n y)
      change (A-B) (Q (P n y)) = 0 at h
      rwa [hFix, sub_apply, sub_eq_zero] at h
    have h := hForm hr hℓ (w.I i) (w.meets i) S hD n G hG U hU
      (w.C₁/r) (w.C₂/r^2) (P m x) (P n y)
    let M (u : H.E) := Real.sqrt (wickVertexDyadic_annularMass S ha
      ((S.fock c.hbar).energy.P (Iic D) u))
    change ‖⟪P m x,B (P n y)⟫_ℂ‖ ≤ δ * Real.sqrt ((n : ℝ)+1) *
      (M (P m x) * M (P n y)) at h
    have hMass (a : ℕ) (u : H.E) : M (P a u) ≤ Real.sqrt (a : ℝ) * ‖P a u‖ :=
      poleShellMass S c.hbar D ha a (P a u)
        ((orderedCount_count S a a u).trans (ite_eq_left rfl))
    have hOcc : (m : ℝ) ≤ 1+(n : ℝ) := by
      have hNat : m ≤ 1+n := by dsimp only [edge] at hmn; omega
      exact_mod_cast hNat
    have hOne : 1 ≤ 1+(n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hRoot : Real.sqrt (1+(n : ℝ)) ≤ 1+(n : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr hOne) (show 0 ≤ 1+(n : ℝ) by positivity)]⟩
    have hRoot' (a : ℝ) (ha : a ≤ 1+(n : ℝ)) : Real.sqrt a ≤ 1+(n : ℝ) :=
      (Real.sqrt_le_sqrt ha).trans hRoot
    rw [hAgree]
    calc
      _ ≤ δ * Real.sqrt ((n : ℝ)+1) * (M (P m x) * M (P n y)) := h
      _ ≤ δ * (1+(n : ℝ)) * (((1+(n : ℝ))*‖P m x‖) * ((1+(n : ℝ))*‖P n y‖)) := by
        gcongr
        · simpa only [add_comm] using hRoot
        · exact (hMass m x).trans (mul_le_mul_of_nonneg_right (hRoot' _ hOcc) (norm_nonneg _))
        · exact (hMass n y).trans (mul_le_mul_of_nonneg_right (hRoot' _ (by linarith)) (norm_nonneg _))
      _ = _ := by ring
  -- Each row and column has at most two adjacent sectors. The right square
  -- sum is Bessel on the output of the number power.
  have hFinite (s : Finset ℕ) (x : H.E) :
      ‖⟪∑ m ∈ s, P m x,A (∑ n ∈ s, P n (v : H.E))⟫_ℂ‖ ≤
        2*δ*(‖x‖*‖z‖) := by
    rw [sum_inner]
    simp_rw [map_sum, inner_sum]
    refine (wickVertexDyadic_bandedSum s s edge 2 ?_ ?_
      (fun m n => ⟪P m x,A (P n (v : H.E))⟫_ℂ) (fun m => ‖P m x‖) (fun n => ‖P n z‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hδ
      (fun m _ n _ h => hOff m n h x v) (fun m _ n _ h => ?_)).trans ?_
    · intro m _
      simpa only [edge, or_comm] using wickVertexDyadic_numberDegree s m
    · intro n _
      convert wickVertexDyadic_numberDegree s n using 1
      rw [Finset.filter_congr_decidable]
    · rw [cubic_count_power S c.hbar hz]
      exact hEntry m n h x v
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul (cubic_count_bessel S c.hbar s x) (cubic_count_bessel S c.hbar s z)
          (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)
  have hBound (x : H.E) : ‖⟪x,A (v : H.E)⟫_ℂ‖ ≤ 2*δ*(‖x‖*‖z‖) := by
    apply le_of_tendsto (((wickVertexDyadic_numberSector_sum S x).tendsto_sum_nat.inner
      ((A.continuous.tendsto _).comp (wickVertexDyadic_numberSector_sum S (v : H.E)).tendsto_sum_nat)).norm)
    exact Eventually.of_forall fun s => hFinite (Finset.range s) x
  by_cases hZero : A (v : H.E) = 0
  · change ‖A (v : H.E)‖ ≤ 2*δ*‖z‖
    rw [hZero, norm_zero]
    positivity
  have h := hBound (A (v : H.E))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  change ‖A (v : H.E)‖ ≤ 2*δ*‖z‖
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hZero)).mp
  calc
    _ = ‖A (v : H.E)‖^2 := by ring
    _ ≤ 2*δ*(‖A (v : H.E)‖*‖z‖) := h
    _ = _ := by ring

end QG.Scalar.Fields
