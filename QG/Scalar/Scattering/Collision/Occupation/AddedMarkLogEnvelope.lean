import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkEnergy

/-! Soft support and the four-hard-leg normalization for every added-mark jet. -/

noncomputable section
open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private rest_mark_smul total_markedUnitMomenta scaleMark_future
  addedMarkSpinTree smul_addedMarkSlot_eq from QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot
open private markedRho_rest_dilate from QG.Scalar.Scattering.Collision.Occupation.MarkedLogSupport
open private markedRho_rest_eq from QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound

private theorem rest_markMomenta_eq {N : ℕ} (p : Shell 2) (q : Shell N)
    (hp : total p ∈ futureCone) {s : ℝ} (hs : 0 < s) :
    (fun l => (rest (total (s • p)) (nullVec ((s • q) l))).2) =
      (s * invariantMass (total p)) • markedUnitMomenta (total p) q := by
  have hm := invariantMass_pos_of_future _ hp
  funext l
  rw [total_smul s hs.le, Pi.smul_apply, rest_mark_smul hp hs]
  simp only [Pi.smul_apply, markedUnitMomenta, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]

private theorem markedRho_eq_unitMomenta (p : Shell 2) (q : Shell 3) (a : Fin 3)
    (hp : total p ∈ futureCone) (hq : total p = total q) :
    markedRho p q a = ‖markedUnitMomenta (total p) q a‖ := by
  let u : RestShapes 0 := ⟨markedUnitMomenta (total p) p, total_markedUnitMomenta hp p rfl⟩
  let v : RestShapes 1 := ⟨markedUnitMomenta (total p) q, total_markedUnitMomenta hp q hq.symm⟩
  have hm := invariantMass_pos_of_future _ hp
  have he := markedRho_rest_eq p q a hp
  dsimp only at he
  rw [← he,
    show (fun l => (rest (total p) (nullVec (p l))).2) =
        invariantMass (total p) • u.val by
      simpa only [one_smul, one_mul] using rest_markMomenta_eq p p hp zero_lt_one,
    show (fun l => (rest (total p) (nullVec (q l))).2) =
        invariantMass (total p) • v.val by
      simpa only [one_smul, one_mul] using rest_markMomenta_eq p q hp zero_lt_one]
  exact markedRho_rest_dilate u v a hm

private theorem addedMarkEnergyDenominator_smul (p : Shell 2) (q : Shell 3) (a : Fin 3)
    {s : ℝ} (hs : 0 < s) :
    addedMarkEnergyDenominator (s • p) (s • q) a = s^2 * addedMarkEnergyDenominator p q a := by
  have hE {N : ℕ} (v : Shell N) (i j : Fin N) :
      hardEnergyProduct (s • v) i j = s^2 * hardEnergyProduct v i j := by
    simp only [hardEnergyProduct, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    ring
  simp only [addedMarkEnergyDenominator, hE, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  ring

private theorem norm_addedMarkSpinTree_le (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    ‖addedMarkSpinTree c p q a i j‖ ≤ ‖treeEntry c p q i j‖ := by
  unfold addedMarkSpinTree
  cases hj : j a with
  | inr u => simp
  | inl u =>
    split_ifs
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))

def addedMarkRelativeLogSlotNormalized (A : CollisionData) (c : Constants) (k : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  addedMarkRelativeLogSlot A c k p q a i j / (addedMarkEnergyDenominator p q a : ℂ)

theorem measurable_addedMarkRelativeLogSlotNormalized (A : CollisionData) (c : Constants)
    (k : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 =>
      addedMarkRelativeLogSlotNormalized A c k z.1 z.2 a i j) := by
  exact (measurable_addedMarkRelativeLogSlot A c k a i j).div
    (Complex.continuous_ofReal.measurable.comp (by unfold addedMarkEnergyDenominator hardEnergyProduct; fun_prop))

set_option maxHeartbeats 800000 in
/-- Both the raw soft-energy estimate and the four-hard-leg estimate hold on
the closed support of logarithmic differentiation. -/
theorem exists_addedMarkRelativeLogSlot_envelopes (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3)
      (i : Spins 2) (j : Spins 3), total p ∈ futureCone → total p = total q →
      let m := invariantMass (total p)
      let z := c.vertex*m
      let ρ := markedRho p q a
      let E := restSoftEnergy (total p) (q a)
      let J := addedMarkRelativeLogSlot A c k p q a i j
      let N := addedMarkRelativeLogSlotNormalized A c k p q a i j
      (J ≠ 0 → (z ≤ A.Rs ∧ z^6 ≤ ρ ∧ ρ ≤ z^4) ∧
        ‖J‖ ≤ C * m^3 * (1 + |Real.log z|)^b / E) ∧
      J = N * (addedMarkEnergyDenominator p q a : ℂ) ∧
        ‖N‖ ≤ if z ≤ A.Rs ∧ z^6 ≤ ρ ∧ ρ ≤ z^4 then
          C * m * (1 + |Real.log z|)^b / E else 0 := by
  obtain ⟨C, hC, b, hunit⟩ := exists_marked_unitTree_bound_on_log_support c
  obtain ⟨K, hK, hcut⟩ := exists_bound_iteratedDeriv_markedRadialWindow A 3 k
  let card : ℝ := (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)
  let L := (972 : ℝ)^5 * card * C
  refine ⟨8*K*L, by unfold L card; positivity, b, ?_⟩
  intro p q a i j hp hq m z ρ E J N
  have hm := invariantMass_pos_of_future _ hp
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  let u : RestShapes 0 := ⟨markedUnitMomenta (total p) p, total_markedUnitMomenta hp p rfl⟩
  let v : RestShapes 1 := ⟨markedUnitMomenta (total p) q, total_markedUnitMomenta hp q hq.symm⟩
  let W (h : ℝ) := markedRadialWindow A c u.val v.val a (m * Real.exp h)
  let F (h : ℝ) := Real.exp (3*h) * W h
  have hrel : J = iteratedDeriv k F 0 • addedMarkSpinTree c p q a i j := by
    unfold J addedMarkRelativeLogSlot
    rw [ite_eq_left hp]
    have he (h : ℝ) : Real.exp h •
        addedMarkSlot A c (Real.exp h • p) (Real.exp h • q) a i j =
          F h • addedMarkSpinTree c p q a i j := by
      rw [smul_addedMarkSlot_eq A c p q a i j (Real.exp_pos h),
        markedWindow_smul_eq_radial A c p q a hp (Real.exp_pos h)]
      have hpow : Real.exp h ^ 3 = Real.exp (3*h) := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow, mul_comm (Real.exp h) m]
    simp_rw [he]
    have hg : ContDiffAt ℝ k (fun h : ℝ => m * Real.exp h) 0 := by fun_prop
    have hw := contDiffAt_markedRadialWindow A c u.val v.val a k
      (mul_pos hm (Real.exp_pos (0 : ℝ)))
    have hw' : ContDiffAt ℝ k W 0 := by
      change ContDiffAt ℝ k (markedRadialWindow A c u.val v.val a ∘ fun h => m * Real.exp h) 0
      exact hw.comp 0 hg
    have hF : ContDiffAt ℝ k F 0 :=
      (by fun_prop : ContDiffAt ℝ k (fun h : ℝ => Real.exp (3*h)) 0).mul hw'
    exact iteratedDeriv_smul_const hF (addedMarkSpinTree c p q a i j)
  by_cases hsup : (0 : ℝ) ∈ tsupport W
  · have hρ : ρ = ‖v.val a‖ := markedRho_eq_unitMomenta p q a hp hq
    have hf : ∃ᶠ h in 𝓝 0, W h ≠ 0 := mem_closure_iff_frequently.mp hsup
    have hwin (h : ℝ) : W h =
        markedWindow A c (Real.exp h • p) (Real.exp h • q) a := by
      rw [markedWindow_smul_eq_radial A c p q a hp (Real.exp_pos h)]
      unfold W
      rw [mul_comm m (Real.exp h)]
    have hmass (h : ℝ) : invariantMass (total (Real.exp h • p)) = Real.exp h * m := by
      rw [total_smul _ (Real.exp_nonneg h), invariantMass_smul _ (Real.exp_nonneg h)]
    have hzr : z ≤ A.Rs := by
      have hcon : ContinuousAt (fun h : ℝ => c.vertex * (Real.exp h * m)) 0 := by fun_prop
      apply le_of_tendsto_of_frequently (show Tendsto _ (𝓝 (0 : ℝ)) (𝓝 z) by
        simpa only [Real.exp_zero, one_mul, z] using hcon.tendsto)
      refine hf.mono fun h hn => ?_
      rw [hwin] at hn
      have h := (markedWindow_cuts A c _ _ a (by rw [hmass]; positivity) hn).ceiling
      simpa only [markedZ, hmass] using h.le
    have hbound (i' : Spins 2) (j' : Spins 3) :=
      hunit A u v a i' j' m hA hm hsup
    have hslo : z^6 ≤ ρ := by rw [hρ]; exact (hbound i j).1
    have hshi : ρ ≤ z^4 := by rw [hρ]; exact (hbound i j).2.1
    have hz₁ : z < 1 := (hzr.trans hA).trans_lt (by norm_num)
    have hlog : 1 + Real.log (1/z) = 1 + |Real.log z| := by
      rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hz hz₁)]
    have hρ₀ : 0 < ρ := (pow_pos hz 6).trans_le hslo
    have hE : ρ = E / m := markedRho_eq_restSoftEnergy p q a
    have hE₀ : 0 < E := (div_pos_iff_of_pos_right hm).mp (hE ▸ hρ₀)
    obtain ⟨h, hh⟩ := hf.exists
    rw [hwin] at hh
    let s := Real.exp h
    have hs : 0 < s := Real.exp_pos h
    have hsp : total (s • p) ∈ futureCone := by
      rw [total_smul s hs.le]; exact scaleMark_future hp hs
    have hsq : total (s • p) = total (s • q) := by
      rw [total_smul s hs.le, total_smul s hs.le, hq]
    have hd := addedMarkEnergyDenominator_lower A c hA a hsp hsq hh
    rw [hmass h, addedMarkEnergyDenominator_smul p q a hs] at hd
    have hd₁ : m^2 / 8 ≤ addedMarkEnergyDenominator p q a := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
      convert hd using 1; dsimp [s]; ring
    have hd₀ : 0 < addedMarkEnergyDenominator p q a := (by positivity : 0 < m^2/8).trans_le hd₁
    have ht := norm_markedWindow_tree_le_rest A c (s • p) (s • q) a i j hsq
      (invariantMass_pos_of_future _ hsp)
    dsimp only at ht
    rw [rest_markMomenta_eq p p hp hs, rest_markMomenta_eq p q hp hs,
      treeEntry_dilate c s hs, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
    have ht₁ := le_of_mul_le_mul_left ht (abs_pos.mpr hh)
    change ‖s ^ 2 • treeEntry c p q i j‖ ≤
      (972 : ℝ)^5 * ∑ i', ∑ j',
        ‖treeEntry c ((s * m) • u.val) ((s * m) • v.val) i' j'‖ at ht₁
    simp_rw [treeEntry_dilate c (s*m) (mul_pos hs hm)] at ht₁
    simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at ht₁
    have hsum : (∑ i' : Spins 2, ∑ j' : Spins 3,
          ((s * m)^2 * ‖treeEntry c u.val v.val i' j'‖)) ≤
        card * ((s * m)^2 * (C * (1 + |Real.log z|)^b / ρ)) := by
      calc
        _ ≤ ∑ _ : Spins 2, ∑ _ : Spins 3,
              (s * m)^2 * (C * (1 + |Real.log z|)^b / ρ) := by
            refine Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => ?_
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            have he := (hbound i' j').2.2
            change ‖treeEntry c u.val v.val i' j'‖ ≤ C * (1 + Real.log (1/z))^b / ‖v.val a‖ at he
            rwa [← hρ, hlog] at he
        _ = _ := by simp [card, mul_assoc]
    have ht₂ : ‖treeEntry c p q i j‖ ≤ L * m^2 * (1 + |Real.log z|)^b / ρ := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
      refine ht₁.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (972 : ℝ)^5)).trans_eq ?_)
      unfold L
      ring
    have hF := hcut c u.val v.val a m hm
    have hJ : ‖J‖ ≤ K * (L * m^2 * (1 + |Real.log z|)^b / ρ) := by
      rw [hrel, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hF ((norm_addedMarkSpinTree_le c p q a i j).trans ht₂)
        (norm_nonneg _) hK
    refine ⟨fun _ => ⟨⟨hzr, hslo, hshi⟩, ?_⟩, ?_, ?_⟩
    · refine hJ.trans ?_
      rw [hE]
      have he : K * (L * m^2 * (1 + |Real.log z|)^b / (E / m)) =
          K * L * m^3 * (1 + |Real.log z|)^b / E := by
        field_simp [hm.ne', hE₀.ne']
      rw [he]
      have hnonneg : 0 ≤ K * L * m^3 * (1 + |Real.log z|)^b := by
        unfold L card
        positivity
      apply div_le_div_of_nonneg_right _ hE₀.le
      nlinarith
    · exact (div_mul_cancel₀ J (Complex.ofReal_ne_zero.mpr hd₀.ne')).symm
    · rw [ite_eq_left ⟨hzr, hslo, hshi⟩]
      change ‖J / (addedMarkEnergyDenominator p q a : ℂ)‖ ≤ _
      rw [hrel, norm_div, Complex.norm_real, Real.norm_of_nonneg hd₀.le, norm_smul, Real.norm_eq_abs]
      have hF := hcut c u.val v.val a m hm
      calc
        _ ≤ (K * (L * m^2 * (1 + |Real.log z|)^b / ρ)) / (m^2/8) := by
          apply div_le_div₀ (by unfold L card; positivity) _ (by positivity) hd₁
          exact mul_le_mul hF ((norm_addedMarkSpinTree_le c p q a i j).trans ht₂)
            (norm_nonneg _) hK
        _ = _ := by
          rw [hE]
          field_simp [hm.ne', hE₀.ne']
  · have hzero : J = 0 := by
      rw [hrel, iteratedDeriv_mul_markedRadialWindow_eq_zero_off_support A c
        u.val v.val a m (fun h => Real.exp (3*h)) k hsup, zero_smul]
    have hNz : N = 0 := by change J / _ = 0; simp [hzero]
    refine ⟨fun h => (h hzero).elim, by simp [hzero, hNz], ?_⟩
    rw [hNz, norm_zero]
    split_ifs with h
    · have hE₀ : 0 ≤ E := by
        have hρ : 0 < ρ := (pow_pos hz 6).trans_le h.2.1
        change 0 < markedRho p q a at hρ
        rw [markedRho_eq_restSoftEnergy p q a, div_pos_iff_of_pos_right hm] at hρ
        exact hρ.le
      exact div_nonneg (by unfold L card; positivity) hE₀
    · rfl

/-- On the support of any relative log derivative the normalized added mark
retains its four-hard-leg estimate. The support includes both soft-band
endpoints and uses the actual active invariant mass. -/
theorem exists_addedMarkRelativeLogSlot_envelope (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ (p : Shell 2) (q : Shell 3) (a : Fin 3)
      (i : Spins 2) (j : Spins 3), total p ∈ futureCone → total p = total q →
      let m := invariantMass (total p)
      let z := c.vertex*m
      let ρ := markedRho p q a
      let E := restSoftEnergy (total p) (q a)
      let J := addedMarkRelativeLogSlot A c k p q a i j
      let N := addedMarkRelativeLogSlotNormalized A c k p q a i j
      J = N * (addedMarkEnergyDenominator p q a : ℂ) ∧
        ‖N‖ ≤ if z ≤ A.Rs ∧ z^6 ≤ ρ ∧ ρ ≤ z^4 then
          C * m * (1 + |Real.log z|)^b / E else 0 := by
  obtain ⟨C, hC, b, h⟩ := exists_addedMarkRelativeLogSlot_envelopes A c k hA
  exact ⟨C, hC, b, fun p q a i j hp hq => (h p q a i j hp hq).2⟩

end QG.Scalar.Scattering
