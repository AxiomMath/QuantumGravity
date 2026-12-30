import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSupport
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkEnvelope

/-! Boost-uniform bounds before and after transferring the hard energy weights. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private originalMarkCosine originalMarkShape originalMarkLogWindow
  from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private hard_remainder_future_of_soft_bound
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkEnvelope
open private first_of_timelike_pair_nonzero norm_unitDirection_eq_one softRest_identity
  boost_future boost_null_nonzero nullVec_boost_null
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private minkowski_sub_null from QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergy

private theorem abs_originalMarkShape_le (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis)
    (hp : total p ∈ futureCone) (hcon : total p = total q)
    (hε : 0 < restSoftEnergy (total p) (q a))
    (hε₂ : restSoftEnergy (total p) (q a) < invariantMass (total p)/2)
    (hχ : 1 ≤ (1-(originalMarkCosine p q a)^2) *
      (1+|Real.log (invariantMass (total p)/c.mass)|)) :
    let m := invariantMass (total p)
    |originalMarkShape c p q a i j| ≤
      (2*c.vertex^3/Real.sqrt 3) * m^3 * (1+|Real.log (m/c.mass)|) /
        restSoftEnergy (total p) (q a) := by
  intro m
  let P := total p
  let k := q a
  let l := unitDirection k
  let n := unitDirection (rest P (nullVec (p 0))).2
  let B := rest P (P - nullVec k)
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  let b := originalMarkCosine p q a
  let d := ((1-b)/2) * (1 - (1-b)/2)
  let t := m / c.mass
  let ℓ := 1 + |Real.log t|
  let ε := restSoftEnergy P k
  let diff := softSum c P n l - softSum c P n' l
  let P' : Four := (P.1, -P.2)
  let B' : Four := (B.1, -B.2)
  have hk : k ≠ 0 := by
    intro hz
    have hz' : ε = 0 := by simp [ε, hz, restSoftEnergy, minkowski, nullVec]
    exact hε.ne' hz'
  have hB := hard_remainder_future_of_soft_bound hp hcon a hε₂
  have hv : q (a+1) ≠ 0 := by
    let v : Shell 2 := ![q (a+1), q (a+2)]
    have hR : P - nullVec k = total v := by
      dsimp only [P,k,v]
      rw [hcon]
      simp only [total, Fin.sum_univ_three, Fin.sum_univ_two]
      fin_cases a <;> simp <;> abel
    have ht : total v ∈ futureCone := hR ▸ hB
    exact first_of_timelike_pair_nonzero v ht
  have hP' : ‖P'.2‖ < P'.1 := by simpa only [P', norm_neg] using (show ‖P.2‖ < P.1 from hp)
  have hBt : ‖B.2‖ < B.1 := boost_future P' (P - nullVec k) hP' hB
  have hB' : ‖B'.2‖ < B'.1 := by simpa only [B', norm_neg] using hBt
  have hl : ‖l‖ = 1 := norm_unitDirection_eq_one hk
  have hn : ‖n‖ = 1 := norm_unitDirection_eq_one
    (boost_null_nonzero P' hP' _ (first_of_timelike_pair_nonzero p hp))
  have hn' : ‖n'‖ = 1 := by
    apply norm_unitDirection_eq_one
    change (boostTo B' (boostTo P' (nullVec (q (a+1))))).2 ≠ 0
    rw [← nullVec_boost_null P' hP' (q (a+1))]
    exact boost_null_nonzero B' hB' _ (boost_null_nonzero P' hP' _ hv)
  have hd : |diff i j| ≤ 2 * c.vertex * m^2 / (P.1 - ⟪P.2,l⟫_ℝ) :=
    abs_softSum_difference_le c P hp n n' l hn hn' hl i j
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (abs_nonneg _)
  have hangular := reference_angular_factor_le A (c.vertex * m) b (2*ℓ) (by linarith)
  have hχ' : 2 ≤ (1-b^2)*(2*ℓ) := by
    change 1 ≤ (1-b^2)*ℓ at hχ
    linarith only [hχ]
  dsimp only at hangular
  rw [A.step.2.2 _ hχ', one_mul] at hangular
  have hm : 0 < m := invariantMass_pos_of_future P hp
  have hε' : ε = ‖k‖ * (P.1 - ⟪P.2,l⟫_ℝ) / m := by
    unfold ε restSoftEnergy l
    rw [softRest_identity]
  change |((c.vertex * m)^2 / 8 * (d⁻¹ - 2 + d)) * diff i j / ‖k‖ / Real.sqrt 3|
    ≤ (2*c.vertex^3/Real.sqrt 3) * m^3 * ℓ / ε
  rw [abs_div, abs_div, abs_mul, abs_of_nonneg (norm_nonneg k),
    abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul hangular hd (abs_nonneg _) (by positivity)) (norm_nonneg k)) (Real.sqrt_nonneg 3)
  refine hh.trans_eq ?_
  rw [hε']
  have hGap : 0 < P.1 - ⟪P.2,l⟫_ℝ := by
    have h := real_inner_le_norm P.2 l
    rw [hl, mul_one] at h
    exact sub_pos.mpr (h.trans_lt hp)
  field_simp [hm.ne', hGap.ne', norm_ne_zero_iff.mpr hk]

private theorem hardProducts_of_markedRho_last {p : Shell 2} {q : Shell 3}
    (hP : total p ∈ futureCone) (hcon : total p = total q) (hρ : markedRho p q 2 ≤ 1/16) :
    let m := invariantMass (total p)
    m^2 ≤ 4 * hardEnergyProduct p 0 1 ∧
      7/8 * m^2 ≤ 4 * hardEnergyProduct q 0 1 := by
  intro m
  let P := total p
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hs : -minkowski P (nullVec (q 2)) ≤ (1/16) * m^2 :=
    (div_le_iff₀ (sq_pos_of_pos hm)).mp hρ
  have hm₂ : m^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  have hQ : P - nullVec (q 2) = nullVec (q 0) + nullVec (q 1) := by
    rw [show P = total q from hcon, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hmass : 7/8 * m^2 ≤ -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) := by
    rw [minkowski_sub_null]
    linarith only [hm₂, hs]
  have hQmass : invariantMass (P - nullVec (q 2)) ^ 2 =
      -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) :=
    Real.sq_sqrt ((by positivity : 0 ≤ 7/8 * m^2).trans hmass)
  constructor
  · unfold m
    rw [total, Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  · calc
      _ ≤ invariantMass (P - nullVec (q 2)) ^ 2 := hQmass ▸ hmass
      _ ≤ _ := by rw [hQ]; exact null_pair_mass_sq_le_energy _ _

private theorem originalMarkEnergyDenominator_lower {p : Shell 2} {q : Shell 3}
    (a : Fin 3) (hP : total p ∈ futureCone)
    (hcon : total p = total q) (hρ : markedRho p q a ≤ 1/16) :
    (invariantMass (total p))^2 / 8 ≤ addedMarkEnergyDenominator p q a := by
  let m := invariantMass (total p)
  let σ := markedOutputPermutation a
  have hm : 0 < m := invariantMass_pos_of_future (total p) hP
  have hcon' : total p = total (q ∘ σ) := by simpa only [total_perm] using hcon
  have hρ' : markedRho p (q ∘ σ) 2 ≤ 1/16 := by
    simpa only [markedRho, Function.comp_apply, σ, markedOutputPermutation_two] using hρ
  obtain ⟨hL, hR⟩ := hardProducts_of_markedRho_last hP hcon' hρ'
  have hl : 0 ≤ hardEnergyProduct p 0 1 := by unfold hardEnergyProduct; positivity
  have hr : 0 ≤ hardEnergyProduct q (σ 0) (σ 1) := by unfold hardEnergyProduct; positivity
  have hleft : m / 2 ≤ Real.sqrt (hardEnergyProduct p 0 1) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hl]
    change m^2 ≤ _ at hL
    nlinarith only [hL]
  have hright : m / 4 ≤ Real.sqrt (hardEnergyProduct q (σ 0) (σ 1)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hr]
    change 7/8 * m^2 ≤ 4 * hardEnergyProduct q (σ 0) (σ 1) at hR
    nlinarith only [hR, sq_nonneg m]
  unfold addedMarkEnergyDenominator
  calc
    _ = (m / 2) * (m / 4) := by unfold m; ring
    _ ≤ _ := mul_le_mul hleft hright (by positivity) (Real.sqrt_nonneg _)

theorem exists_originalMarkRelativeLogSlot_raw_envelope (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis),
      total p ∈ futureCone → total p = total q →
      let m := invariantMass (total p)
      let t := m/c.mass
      let ρ := markedRho p q a
      let ε := restSoftEnergy (total p) (q a)
      |originalMarkRelativeLogSlot A c k p q a i j| ≤
        if t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 then C*m^3*(1+|Real.log t|)/ε else 0 := by
  obtain ⟨K,hK,hwindow⟩ := exists_bound_iteratedDeriv_originalMarkLogWindow A hA k
  let V := 2*c.vertex^3/Real.sqrt 3
  have hV : 0 ≤ V := by unfold V; positivity [vertex_pos c]
  refine ⟨K*V,mul_nonneg hK hV,?_⟩
  intro p q a i j hp hcon m t ρ ε
  have hm : 0 < m := invariantMass_pos_of_future _ hp
  have ht : 0 < t := div_pos hm (planck_pos c)
  have hρε : ρ = ε/m := markedRho_eq_restSoftEnergy p q a
  by_cases hJ : originalMarkRelativeLogSlot A c k p q a i j = 0
  · rw [hJ, abs_zero]
    split_ifs with h
    · have he : 0 < ε := by
        have hr := (pow_pos ht 6).trans_le h.2.1
        rw [hρε, div_pos_iff_of_pos_right hm] at hr
        exact hr
      positivity
    · exact le_rfl
  obtain ⟨hceil,hlo,hhi,hang⟩ := originalMarkRelativeLogSlot_closed_support A c k p q a i j hp hJ
  change t ≤ 1/2 at hceil
  change t^6 ≤ ρ at hlo
  change ρ ≤ t^4 at hhi
  change 1 ≤ (1-(originalMarkCosine p q a)^2)*(1-Real.log t) at hang
  have hℓ : 1 + |Real.log t| = 1 - Real.log t := by
    rw [abs_of_neg (Real.log_neg ht (hceil.trans_lt (by norm_num))), sub_eq_add_neg]
  have hχ : 1 ≤ (1-(originalMarkCosine p q a)^2)*(1+|Real.log t|) := by rwa [hℓ]
  have hb : 0 ≤ 1-(originalMarkCosine p q a)^2 := by
    have hpos : 0 < 1 - Real.log t := by linarith [Real.log_neg ht (hceil.trans_lt (by norm_num))]
    exact (nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ) ≤ 1).trans hang) hpos)
  have hρ : 0 < ρ := (pow_pos ht 6).trans_le hlo
  have hε : 0 < ε := by rwa [hρε, div_pos_iff_of_pos_right hm] at hρ
  have hρ₁ : ρ ≤ 1/16 := hhi.trans ((pow_le_pow_left₀ ht.le hceil 4).trans (by norm_num))
  have hε₂ : ε < m/2 := by
    rw [hρε, div_le_iff₀ hm] at hρ₁
    linarith only [hρ₁, hm]
  rw [ite_eq_left ⟨hceil,hlo,hhi⟩, originalMarkRelativeLogSlot_eq_window A c k p q a i j hp, abs_mul]
  calc
    _ ≤ K * (V * m^3 * (1+|Real.log t|)/ε) :=
      mul_le_mul (hwindow t ρ _ ⟨ht,hceil⟩ hρ.le hb)
        (abs_originalMarkShape_le A c p q a i j hp hcon hε hε₂ hχ) (abs_nonneg _) hK
    _ = _ := by ring

theorem originalMarkRelativeLogSlot_eq_normalized_mul (A : CollisionData) (c : Constants) (k : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis)
    (hp : total p ∈ futureCone) (hcon : total p = total q) :
    let J := originalMarkRelativeLogSlot A c k p q a i j
    let d := addedMarkEnergyDenominator p q a
    J = J/d*d := by
  intro J d
  by_cases hJ : J = 0
  · simp [hJ]
  obtain ⟨hceil,_,hhi,_⟩ := originalMarkRelativeLogSlot_closed_support A c k p q a i j hp hJ
  have hm := invariantMass_pos_of_future _ hp
  have ht := div_pos hm (planck_pos c)
  have hρ : markedRho p q a ≤ 1/16 := hhi.trans ((pow_le_pow_left₀ ht.le hceil 4).trans (by norm_num))
  have hd := originalMarkEnergyDenominator_lower a hp hcon hρ
  have hd' : 0 < d := (by positivity : 0 < invariantMass (total p)^2/8).trans_le hd
  exact (div_mul_cancel₀ _ hd'.ne').symm

theorem exists_originalMarkRelativeLogSlot_normalized_envelope (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.ratio = ratio) :
    ∃ C ≥ (0 : ℝ), ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis),
      total p ∈ futureCone → total p = total q →
      let m := invariantMass (total p)
      let t := m/c.mass
      let ρ := markedRho p q a
      let ε := restSoftEnergy (total p) (q a)
      |originalMarkRelativeLogSlot A c k p q a i j / addedMarkEnergyDenominator p q a| ≤
        if t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 then C*m*(1+|Real.log t|)/ε else 0 := by
  obtain ⟨K, hK, hraw⟩ := exists_originalMarkRelativeLogSlot_raw_envelope A c k hA
  refine ⟨8*K, by positivity, ?_⟩
  intro p q a i j hp hcon m t ρ ε
  have h := hraw p q a i j hp hcon
  change |originalMarkRelativeLogSlot A c k p q a i j| ≤
    (if t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4 then K*m^3*(1+|Real.log t|)/ε else 0) at h
  by_cases hband : t ≤ 1/2 ∧ t^6 ≤ ρ ∧ ρ ≤ t^4
  · rw [ite_eq_left hband] at h ⊢
    have hm : 0 < m := invariantMass_pos_of_future _ hp
    have ht : 0 < t := div_pos hm (planck_pos c)
    have hρ : ρ ≤ 1/16 := hband.2.2.trans
      ((pow_le_pow_left₀ ht.le hband.1 4).trans (by norm_num))
    have hd := originalMarkEnergyDenominator_lower a hp hcon hρ
    have hd₀ : 0 < m^2/8 := by positivity
    have hε : 0 < ε := by
      have hr := (pow_pos ht 6).trans_le hband.2.1
      change 0 < markedRho p q a at hr
      rw [markedRho_eq_restSoftEnergy] at hr
      exact (div_pos_iff_of_pos_right hm).mp hr
    rw [abs_div, abs_of_nonneg (hd₀.le.trans hd)]
    calc
      _ ≤ (K*m^3*(1+|Real.log t|)/ε)/(m^2/8) := div_le_div₀ (by positivity) h hd₀ hd
      _ = _ := by field_simp [hm.ne',hε.ne']
  · rw [ite_eq_right hband] at h ⊢
    rw [abs_eq_zero.mp (le_antisymm h (abs_nonneg _)), zero_div, abs_zero]

end QG.Scalar.Scattering
