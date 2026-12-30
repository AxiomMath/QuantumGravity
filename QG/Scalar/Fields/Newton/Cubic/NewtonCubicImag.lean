import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBands

/-! The imaginary part of a symmetric finite-transfer form costs one half of
the doubled shifted power on each input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private pulse_bin_bound pulse_bin_gap from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBands
open private wickVertexDyadic_nonnegativeWindow
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOutputGraph

set_option autoImplicit false

private theorem shiftedPower_bin_oscillation {w B : ℝ} (hw : 0 ≤ w) (q i j : ℕ)
    (hij : i ≤ j+1 ∧ j ≤ i+1) {e : ℝ} (he : e ∈ wickVertexDyadic_energyBin w 0 B i) :
    |(1+e)^q - (1+w*j)^q| ≤
      (2*w*q*(1+2*w)^(q-1))*((j:ℝ)+1)^(q-1) := by
  have hi : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hij.1
  have hj : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hij.2
  have hL : w*((j:ℝ)-1) ≤ e :=
    (mul_le_mul_of_nonneg_left (by linarith) hw).trans he.2.1
  have hU : e ≤ w*((j:ℝ)+2) :=
    he.2.2.le.trans (mul_le_mul_of_nonneg_left (by linarith) hw)
  have hDiff : |(1+e) - (1+w*j)| ≤ 2*w := by
    apply abs_le.mpr
    constructor <;> linarith [show w*((j:ℝ)-1) = w*j-w by ring,
      show w*((j:ℝ)+2) = w*j+2*w by ring]
  have hEn : 0 ≤ 1+e := by linarith [he.1.1]
  have hRef : 0 ≤ 1+w*(j:ℝ) := by positivity
  have hMax : max (1+e) (1+w*(j:ℝ)) ≤ (1+2*w)*((j:ℝ)+1) := by
    apply max_le
    · nlinarith [Nat.cast_nonneg (α := ℝ) j,
        mul_nonneg hw (Nat.cast_nonneg (α := ℝ) j)]
    · nlinarith [Nat.cast_nonneg (α := ℝ) j,
        mul_nonneg hw (Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ ≤ |(1+e) - (1+w*j)| * q * (max (1+e) (1+w*(j:ℝ)))^(q-1) := by
      simpa only [abs_of_nonneg hEn, abs_of_nonneg hRef] using
        abs_pow_sub_pow_le (1+e) (1+w*(j:ℝ)) q
    _ ≤ 2*w*q*((1+2*w)*((j:ℝ)+1))^(q-1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1500000 in
/-- A symmetric form with additive transfer and linear cap price has an
imaginary-part bound at the midpoint of the shifted power. -/
theorem newton_cubic_imaginary_bound (p : ℕ) (hp : 1 ≤ p) (d : ℝ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative →
      ∀ (D : Submodule ℂ H.E) (Q : D →ₗ[ℂ] H.E),
      (∀ u v : D, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ) →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ b : ℝ, 0 ≤ b → ∀ u : H.E, E.P (Iic b) u = u → u ∈ D) →
      (∀ b : ℝ, 0 ≤ b → ∀ u : D, E.P (Iic b) (u : H.E) = (u : H.E) →
        E.P (Iic (b+d)) (Q u) = Q u ∧ ‖Q u‖ ≤ K*(1+b)*‖(u : H.E)‖) →
      ∀ (B : ℝ) (v : D), E.P (Iic B) (v : H.E) = (v : H.E) →
      ∀ (y z : H.E), Graph (E.power (p:ℝ)) (v : H.E) y →
        Graph (E.power ((p:ℝ)+p)) (v : H.E) z →
        |(⟪z,Q v⟫_ℂ).im| ≤ C*K*‖y‖^2 := by
  let w := d+1
  have hw₁ : 1 ≤ w := by dsimp [w]; linarith
  have hw : 0 < w := zero_lt_one.trans_le hw₁
  let q := p+p
  have hq : q-1+1 = q := by dsimp [q]; omega
  let A : ℝ := 2*w*q*(1+2*w)^(q-1)
  have hA : 0 ≤ A := by unfold A; positivity
  let L : ℝ := 3*A*(1+w)*(2:ℝ)^p
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨3*L, by positivity, ?_⟩
  intro H E hE D Q hSym K hK hDomain hCap B v hv y z hy hz
  have hzq : Graph (E.power (q:ℝ)) (v : H.E) z := by
    simpa only [q, Nat.cast_add] using hz
  have hzCap : E.P (Iic B) z = z := by
    have hz' := projectionGraph (s := Iic B) measurableSet_Iic (powerMeas (q:ℝ)) hzq
    rw [hv] at hz'
    exact graphUnique hz' hzq
  obtain ⟨m, hm⟩ := exists_nat_gt (B/w)
  have hmW : B < w*m := by simpa only [mul_comm] using (div_lt_iff₀ hw).mp hm
  let s := Finset.range m
  let J (i : ℕ) := wickVertexDyadic_energyBin w 0 B i
  let P (i : ℕ) := E.P (J i)
  let edge (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1
  let α (j : ℕ) : ℝ := (1+w*j)^q
  have hJ (i : ℕ) : MeasurableSet (J i) := wickVertexDyadic_energyBin_measurable _ _ _ i
  let U (i : ℕ) (x : H.E) : D :=
    ⟨P i x, hDomain _ (by positivity) _ (pulse_bin_bound E i x)⟩
  have hLocal (i : ℕ) (x : H.E) :
      E.P (Iic (w*(i+1:ℝ)+d)) (Q (U i x)) = Q (U i x) ∧
        ‖Q (U i x)‖ ≤ K*(1+w*(i+1:ℝ))*‖P i x‖ :=
    hCap _ (by positivity) _ (pulse_bin_bound E i x)
  have hSum (x : H.E) : ∑ i ∈ s, P i x = E.P (Iic B) x := by
    rw [wickVertexDyadic_nonnegativeWindow E hE]
    exact (wickVertexDyadic_energyBin_resolution E hw le_rfl hmW x).1
  have hSumV : ∑ i ∈ s, U i (v : H.E) = v := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (hSum _).trans hv
  have hSumZ : ∑ i ∈ s, P i z = z := (hSum z).trans hzCap
  have hBessel : Real.sqrt (∑ i ∈ s, ‖P i y‖^2) ≤ ‖y‖ := by
    rw [(wickVertexDyadic_energyBin_resolution E hw le_rfl hmW y).2,
      Real.sqrt_sq (norm_nonneg _)]
    exact (fromSpectral E).toEvents.contract measurableSet_Icc _
  have hZero (i j : ℕ) (hij : ¬edge i j) (x u : H.E) : ⟪P i x,Q (U j u)⟫_ℂ = 0 := by
    have hGap {i j : ℕ} (hi : j+1 < i) (x u : H.E) : ⟪P i x,Q (U j u)⟫_ℂ = 0 :=
      pulse_bin_gap E hw (by dsimp [w]; linarith) hi (hLocal j u).1 x
    rcases not_and_or.mp hij with hi | hj
    · exact hGap (lt_of_not_ge hi) x u
    · change ⟪(U i x : H.E),Q (U j u)⟫_ℂ = 0
      rw [← hSym, ← inner_conj_symm]
      change conj ⟪P j u,Q (U i x)⟫_ℂ = 0
      rw [hGap (lt_of_not_ge hj), map_zero]
  have hSupp (i : ℕ) : ∀ᵐ e ∂E.law (P i (v : H.E)), e ∈ J i := by
    change ∀ᵐ e ∂E.law (E.P (J i) (v : H.E)), e ∈ J i
    rw [projLaw E (hJ i)]
    exact ae_restrict_mem (hJ i)
  -- Compare the projected symbols on the law restricted to their bin.
  have hOsc (i j : ℕ) (hij : edge i j) :
      ‖P i z - (α j : ℂ) • P i (v : H.E)‖ ≤
        (A*((j:ℝ)+1)^(q-1))*‖P i (v : H.E)‖ := by
    let g : ℝ → ℂ := powerSymbol (q:ℝ) + fun _ => -(α j : ℂ)
    have hg : Measurable g := (powerMeas _).add measurable_const
    have hgGraph : Graph (E.mult g) (P i (v : H.E)) (P i z - (α j : ℂ) • P i (v : H.E)) := by
      simpa only [sub_eq_add_neg, neg_smul] using graphAdd (powerMeas (q:ℝ))
        (measurable_const (a := -(α j : ℂ))) (projectionGraph (hJ i) (powerMeas _) hzq)
        (graphConst E (P i (v : H.E)) (-(α j : ℂ)))
    have hDom : ∀ᵐ e ∂E.law (P i (v : H.E)), ‖g e‖ ≤
        (A*((j:ℝ)+1)^(q-1))*‖(1 : ℝ → ℂ) e‖ := by
      filter_upwards [hSupp i] with e he
      simp only [g, Pi.add_apply, powerSymbol, Real.rpow_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, Pi.one_apply, norm_one,
        mul_one, ← sub_eq_add_neg]
      exact shiftedPower_bin_oscillation hw.le q i j hij he
    obtain ⟨u, hu, hn⟩ := graphOfDomination hg bbOne.1 (graphOne E _) (by positivity) hDom
    rwa [graphUnique hu hgGraph] at hn
  have hLower (i : ℕ) : ((i:ℝ)+1)^p * ‖P i (v : H.E)‖ ≤ ‖P i y‖ := by
    let a : ℝ := ((i:ℝ)+1)^p
    have ha : 0 ≤ a := by unfold a; positivity
    have hDom : ∀ᵐ e ∂E.law (P i (v : H.E)),
        ‖(fun _ : ℝ => (a : ℂ)) e‖ ≤ 1 * ‖powerSymbol (p:ℝ) e‖ := by
      filter_upwards [hSupp i] with e he
      have hEn : 0 ≤ 1+e := by linarith [he.1.1]
      have hi : (i:ℝ) ≤ e :=
        (le_mul_of_one_le_left (Nat.cast_nonneg i) hw₁).trans he.2.1
      simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg (pow_nonneg hEn _), one_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) p
    obtain ⟨u, hu, hn⟩ := graphOfDomination measurable_const (powerMeas (p:ℝ))
      (projectionGraph (hJ i) (powerMeas _) hy) zero_le_one hDom
    rwa [graphUnique hu (graphConst E _ (a : ℂ)), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ha, one_mul] at hn
  have hPrice (i : ℕ) : ‖Q (U i (v : H.E))‖ ≤ K*(1+w)*((i:ℝ)+1)*‖P i (v : H.E)‖ := by
    refine (hLocal i (v : H.E)).2.trans ?_
    have h : 1+w*((i:ℝ)+1) ≤ (1+w)*((i:ℝ)+1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      _ ≤ K*((1+w)*((i:ℝ)+1))*‖P i (v : H.E)‖ := by gcongr
      _ = _ := by ring
  let F (i j : ℕ) := ⟪P i z,Q (U j (v : H.E))⟫_ℂ - ⟪Q (U i (v : H.E)),P j z⟫_ℂ
  have hFZero (i j : ℕ) (hij : ¬edge i j) : F i j = 0 := by
    have hji : ¬edge j i := fun h => hij ⟨h.2, h.1⟩
    unfold F
    rw [hZero i j hij, ← inner_conj_symm (Q (U i (v : H.E))) (P j z),
      hZero j i hji, map_zero, sub_zero]
  have hFBound (i j : ℕ) (hij : edge i j) : ‖F i j‖ ≤ L*K*(‖P i y‖*‖P j y‖) := by
    let vi := P i (v : H.E)
    let vj := P j (v : H.E)
    let X := P i z - (α j : ℂ) • vi
    let Y := P j z - (α j : ℂ) • vj
    let I : ℝ := (i:ℝ)+1
    let J' : ℝ := (j:ℝ)+1
    have hI : 0 ≤ I := by unfold I; positivity
    have hJ' : 0 ≤ J' := by unfold J'; positivity
    have hi : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hij.1
    have hj : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hij.2
    have hIJ : I ≤ 2*J' := by dsimp [I, J']; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hJI : J' ≤ 2*I := by dsimp [I, J']; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hPow : J'^p ≤ (2:ℝ)^p*I^p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hJ' hJI _
    have hPay : J'^q * ‖vi‖ * ‖vj‖ ≤ (2:ℝ)^p*(‖P i y‖*‖P j y‖) := by
      calc
        _ = J'^p * J'^p * ‖vi‖ * ‖vj‖ := by rw [show q = p+p from rfl, pow_add]
        _ ≤ ((2:ℝ)^p * I^p) * J'^p * ‖vi‖ * ‖vj‖ := by gcongr
        _ = (2:ℝ)^p * ((I^p * ‖vi‖) * (J'^p * ‖vj‖)) := by ring
        _ ≤ _ := by gcongr <;> apply hLower
    -- The two terms involving the same real reference cancel by symmetry.
    have hFsplit : F i j = ⟪X,Q (U j (v : H.E))⟫_ℂ - ⟪Q (U i (v : H.E)),Y⟫_ℂ := by
      unfold F X Y
      simp only [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
        Complex.conj_ofReal]
      have h : ⟪Q (U i (v : H.E)),vj⟫_ℂ = ⟪vi,Q (U j (v : H.E))⟫_ℂ :=
        hSym (U i (v : H.E)) (U j (v : H.E))
      rw [h]
      abel
    have hX : ‖X‖ ≤ A*J'^(q-1)*‖vi‖ := hOsc i j hij
    have hY : ‖Y‖ ≤ A*J'^(q-1)*‖vj‖ := hOsc j j ⟨by omega, by omega⟩
    rw [hFsplit]
    calc
      _ ≤ ‖X‖ * ‖Q (U j (v : H.E))‖ + ‖Q (U i (v : H.E))‖ * ‖Y‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (A*J'^(q-1)*‖vi‖)*(K*(1+w)*J'*‖vj‖) +
          (K*(1+w)*I*‖vi‖)*(A*J'^(q-1)*‖vj‖) := by
        exact add_le_add (mul_le_mul hX (hPrice j) (norm_nonneg _) (by positivity))
          (mul_le_mul (hPrice i) hY (norm_nonneg _) (by positivity))
      _ ≤ (A*J'^(q-1)*‖vi‖)*(K*(1+w)*J'*‖vj‖) +
          (K*(1+w)*(2*J')*‖vi‖)*(A*J'^(q-1)*‖vj‖) := by gcongr
      _ = (3*A*(1+w)*K)*(J'^q*‖vi‖*‖vj‖) := by
        have hPower : J'^q = J'^(q-1)*J' := hq ▸ (pow_succ J' (q-1))
        rw [hPower]
        ring
      _ ≤ (3*A*(1+w)*K)*((2:ℝ)^p*(‖P i y‖*‖P j y‖)) :=
        mul_le_mul_of_nonneg_left hPay (by positivity)
      _ = _ := by unfold L; ring
  have hRow (i : ℕ) (_ : i ∈ s) : (s.filter (edge i)).card ≤ 3 := by
    simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree s i
  have hCol (j : ℕ) (_ : j ∈ s) : (s.filter (fun i => edge i j)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree s j
  have hSumQ : ∑ i ∈ s, Q (U i (v : H.E)) = Q v := by rw [← map_sum, hSumV]
  have hSumF : (∑ i ∈ s, ∑ j ∈ s, F i j) = ⟪z,Q v⟫_ℂ - ⟪Q v,z⟫_ℂ := by
    rw [← hSumZ, ← hSumQ]
    rw [sum_inner, sum_inner]
    simp_rw [inner_sum, F, Finset.sum_sub_distrib]
  have hNorm : ‖⟪z,Q v⟫_ℂ - ⟪Q v,z⟫_ℂ‖ ≤ (3*L)*K*‖y‖^2 := by
    rw [← hSumF]
    apply (wickVertexDyadic_bandedSum s s edge 3
      (fun i hi => by convert hRow i hi using 1; rw [Finset.filter_congr_decidable])
      (fun j hj => by convert hCol j hj using 1; rw [Finset.filter_congr_decidable])
      F (fun i => ‖P i y‖) (fun j => ‖P j y‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (by positivity : 0 ≤ L*K) (fun i _ j _ => hFZero i j)
      (fun i _ j _ => hFBound i j)).trans
    calc
      _ ≤ ((3:ℝ)*(L*K))*(‖y‖*‖y‖) := by
        norm_num only [Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hBessel hBessel (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hIm : (⟪z,Q v⟫_ℂ - ⟪Q v,z⟫_ℂ).im = 2*(⟪z,Q v⟫_ℂ).im := by
    rw [← inner_conj_symm (Q v) z, Complex.sub_im, Complex.conj_im]
    ring
  have hAbs := Complex.abs_im_le_norm (⟪z,Q v⟫_ℂ - ⟪Q v,z⟫_ℂ)
  rw [hIm, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hAbs
  linarith [abs_nonneg (⟪z,Q v⟫_ℂ).im]

end QG.Scalar.Fields
