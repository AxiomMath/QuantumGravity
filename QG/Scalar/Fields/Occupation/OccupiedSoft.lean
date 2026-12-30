import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterRegistration
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper

/-! The occupied and conversion right guards on the bounded ultrasoft column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private energy_bounded_wave from QG.Boson.JointFlight
open private delay_stage_linear_bound from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c}

/-- The laboratory energy cap and the strict body-frequency ceiling on each leg. -/
def OccupiedSoftColumn (c : Constants) (S : Sectors x.H) (a : ℝ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
    (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹

private theorem occupied_soft_frequency_nonneg (c : Constants) (k : Space3) :
    0 ≤ frequency c k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem occupied_soft_body_cap {a : ℝ} {n : ℕ} {k : Shell n}
    (h : (freeTotal c.hbar k).1 ≤ c.mass*a) : Body.energy c k ≤ a := by
  rw [reached_prefix_energy_eq] at h
  exact (mul_le_mul_iff_of_pos_left (reached_prefix_mass_pos (c := c))).mp h

private theorem occupied_soft_carrier_impossible {a : ℝ} (ha : 1 ≤ a)
    {n : ℕ} {k : Shell n} (hE : Body.energy c k ≤ a) (hN : 5 ≤ n)
    (hNE : (n : ℝ) ≤ (Body.energy c k)^3)
    (hLeg : ∀ i, frequency c (k i) < (a^4)⁻¹) : False := by
  let e := Body.energy c k
  let m := (a^4)⁻¹
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he₀ : 0 ≤ e := Finset.sum_nonneg (fun i _ => occupied_soft_frequency_nonneg c (k i))
  have he : 0 < e := by
    by_contra! he
    change (n : ℝ) ≤ e^3 at hNE
    rw [le_antisymm he he₀, zero_pow (by decide)] at hNE
    exact hn.not_ge hNE
  have hSum : e < (n : ℝ)*m := by
    change (∑ i : Fin n, frequency c (k i)) < _
    calc
      _ < ∑ _i : Fin n, m := Finset.sum_lt_sum
        (fun i _ => (hLeg i).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hLeg _⟩
      _ = _ := by simp [nsmul_eq_mul]
  have hm : 0 ≤ m := by positivity
  have hSquare : e^2 ≤ a^4 := (pow_le_pow_left₀ he.le hE 2).trans
    (pow_le_pow_right₀ ha (by decide : (2 : ℕ) ≤ 4))
  have hBound : e^2*m ≤ 1 := by
    calc
      _ ≤ a^4*m := mul_le_mul_of_nonneg_right hSquare hm
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (by linarith))
  have hStrict : e < e^3*m := hSum.trans_le (mul_le_mul_of_nonneg_right hNE hm)
  exact hStrict.not_ge (by
    have hh := mul_le_mul_of_nonneg_left hBound he.le
    calc
      e^3*m = e*(e^2*m) := by ring
      _ ≤ e := by simpa only [mul_one] using hh)

private theorem occupied_soft_projection_zero (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {P : Op x.H} (hP : Body.project P) {a : ℝ} {v : x.H.E}
    (hv : OccupiedSoftColumn c S a v) (C : ∀ n, Shell n → Prop)
    (hRange : ∀ n, ∀ᵐ k ∂volume, S.wave n (P v) k ≠ 0 → C n k)
    (hDisjoint : ∀ n (k : Shell n), (freeTotal c.hbar k).1 ≤ c.mass*a →
      (∀ i, frequency c (k i) < (a^4)⁻¹) → C n k → False) :
    P v = 0 := by
  apply projection_annihilates_of_inner hP
  apply inner_eq_zero_of_wave_disjoint
  intro n
  rw [hF]
  change ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → S.wave n (P v) k σ = 0
  filter_upwards [hv n, hRange n] with k hk hR σ hσ
  by_contra hpσ
  obtain ⟨he, hLeg⟩ := hk (fun hz => hσ (congrFun hz σ))
  exact hDisjoint n k he hLeg (hR (fun hz => hpσ (congrFun hz σ)))

/-- Both occupied actions have the same original carrier, so the proof
uses only its two count inequalities and the exact unitary sandwich. -/
theorem rareReturn_occupied_soft_fixes (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {P : Op x.H} (hP : Body.project P) (U : Unitary x.H x.H) {a : ℝ} (ha : 1 ≤ a)
    (hCarrier : ∀ u n, ∀ᵐ k ∂volume, S.wave n (P u) k ≠ 0 →
      5 ≤ n ∧ (n : ℝ) ≤ (Body.energy c k)^3)
    (hSupport : ∀ u, U u - u = P (U (P u) - P u))
    {v : x.H.E} (hv : OccupiedSoftColumn c S a v) : U v = v ∧ U.symm v = v := by
  have hZero := occupied_soft_projection_zero S hF hP hv _ (hCarrier v)
    (fun _ _ hE hLeg ⟨hN, hNE⟩ =>
      occupied_soft_carrier_impossible ha (occupied_soft_body_cap hE) hN hNE hLeg)
  have hFix : U v = v := sub_eq_zero.mp (by rw [hSupport, hZero, map_zero, sub_self, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

private theorem occupied_soft_square_le {a B : ℝ} {n : ℕ} {k : Shell n}
    (hE : Body.energy c k ≤ a) (hLeg : ∀ i, frequency c (k i) < (a^4)⁻¹) :
    outerSmallSquare c B k ≤ a*(a^4)⁻¹ := by
  have hm : 0 ≤ (a^4)⁻¹ := by positivity
  calc
    _ ≤ ∑ i : Fin n, frequency c (k i) * (a^4)⁻¹ := by
      unfold outerSmallSquare
      apply Finset.sum_le_sum
      intro i _
      have h := occupied_soft_frequency_nonneg c (k i)
      split_ifs
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hLeg i).le h
      · exact mul_nonneg h hm
    _ = Body.energy c k * (a^4)⁻¹ := by rw [Body.energy, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hm

/-- The literal stage price dominates the whole-list squared frequency
uniformly for every window whose wide cutoff can meet the bounded column. -/
theorem rareReturn_conversion_stage_price (W : Canonical.RadialDelay.Windows) :
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧ ∀ B : ℝ, 0 ≤ B → B ≤ 4*a → 1 ≤ W.stage B →
      a*(a^4)⁻¹ ≤ (W.stage B : ℝ)^(-(3/4) : ℝ) := by
  obtain ⟨D,hD,hStage⟩ := delay_stage_linear_bound W
  filter_upwards [eventually_ge_atTop (5*D)] with a ha
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ : 0 < a := by linarith
  refine ⟨ha₁, fun B hB hBa hStage₁ => ?_⟩
  let s : ℝ := W.stage B
  have hs₁ : 1 ≤ s := by dsimp only [s]; exact_mod_cast hStage₁
  have hs : s ≤ a^3 := calc
    _ ≤ D*(1+B) := hStage B hB
    _ ≤ D*(5*a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ a^3 := by
      have hDa := mul_le_mul_of_nonneg_right ha ha₀.le
      have hAa := mul_le_mul_of_nonneg_left ha₁ (sq_nonneg a)
      nlinarith
  calc
    _ = (a^3)⁻¹ := by field_simp
    _ ≤ s⁻¹ := inv_anti₀ (by linarith) hs
    _ = s^(-1 : ℝ) := (Real.rpow_neg_one s).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)

private theorem occupied_soft_multiplier (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) {a : ℝ} {v : x.H.E}
    (hv : OccupiedSoftColumn c S a v) : OccupiedSoftColumn c S a (x.F.energy.bounded f v) := by
  intro n
  rw [hF]
  filter_upwards [energy_bounded_wave S (h := c.hbar) hf n v, hv n] with k hk hSoft hne
  exact hSoft (fun hz => hne (by rw [hk, hz, smul_zero]))

theorem OccupiedSoftColumn.energyProjection (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {I : Set ℝ} (hI : MeasurableSet I) {a : ℝ} {v : x.H.E}
    (hv : OccupiedSoftColumn c S a v) : OccupiedSoftColumn c S a (x.F.energy.P I v) := by
  rw [← boundedInd _ hI]
  exact occupied_soft_multiplier S hF (indBB hI) hv

private theorem occupied_soft_number (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (n : ℕ) {a : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S a v) :
    OccupiedSoftColumn c S a (x.F.number.P (Iic (n : ℝ)) v) := by
  intro k
  rw [hF]
  have hCount := (S.fock c.hbar).count (Iic (n : ℝ)) measurableSet_Iic k v
  change ∀ᵐ p ∂volume, S.wave k ((S.fock c.hbar).number.P (Iic (n : ℝ)) v) p =
    (if (k : ℝ) ∈ Iic (n : ℝ) then S.wave k v p else 0) at hCount
  filter_upwards [hCount, hv k] with p hp hSoft hne
  exact hSoft (fun hz => hne (by simp only [hp, hz, ite_self]))

theorem OccupiedSoftColumn.boundedEnergy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {a : ℝ} {v : x.H.E} (hv : OccupiedSoftColumn c S a v) :
    boundedEnergy x (c.mass*a) v := by
  change x.F.energy.P (Iic (c.mass*a)) v = v
  rw [← boundedInd _ measurableSet_Iic, hF]
  apply S.ext
  intro n
  filter_upwards [energy_bounded_wave S (h := c.hbar)
    (indBB (measurableSet_Iic (a := c.mass*a))) n v, hv n] with k hk hSoft
  rw [hk]
  by_cases h : S.wave n v k = 0
  · rw [h, smul_zero]
  · rw [ind, indicator_of_mem (show (freeTotal c.hbar k).1 ∈ Iic (c.mass*a) from (hSoft h).1), Pi.one_apply, one_smul]

/-- The interval-compressed conversion generator vanishes on the whole
bounded ultrasoft column. Above the cap the original cutoff vanishes,
and on intersecting windows the original squared-frequency test fails
before the position or conversion operator is applied. -/
theorem rareReturn_conversion_soft_kernel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (G : Spectrum x.H) {I : Set ℝ} (hI : MeasurableSet I) {a : ℝ}
    (rows : ℕ → Finset ℕ) (B price : ℕ → ℝ) (P near T : ℕ → Op x.H)
    (χ χwide : ℕ → ℝ → ℂ)
    (hP : ∀ j, Body.project (P j))
    (hGuard : ∀ j u n, ∀ᵐ k ∂volume, S.wave n (P j u) k ≠ 0 →
      price j < outerSmallSquare c (B j) k)
    (hPrice : ∀ j, B j ≤ 4*a → a*(a^4)⁻¹ ≤ price j)
    (hχ : ∀ j, IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    (hWindow : ∀ j e, e < c.mass*(B j/4) → χ j e = 0 ∧ χwide j e = 0)
    (hRead : ∀ n (u : x.H.E), boundedEnergy x (c.mass*a) u → finiteCount x n u →
      let E := x.F.energy
      let R (j : ℕ) : Op x.H := P j * near j * T j * near j * P j
      let w := E.P I u
      Graph G.operator u (E.P I
        (∑ j ∈ rows n, (1/2 : ℂ) •
          (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
            E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))))
    {v : x.H.E} (hv : OccupiedSoftColumn c S a v) : Graph G.operator v 0 := by
  let E := x.F.energy
  let u (n : ℕ) : x.H.E := compressionInput x (c.mass*a) n v
  have hCut := hv.boundedEnergy S hF
  have hLim : Tendsto u atTop (𝓝 v) := by
    exact (show E.P (Iic (c.mass*a)) v = v from hCut) ▸
      ((E.P (Iic (c.mass*a))).continuous.tendsto v).comp (spectrum_Iic_tendsto x.F.number v)
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0) hLim
  · refine Eventually.of_forall fun n => ?_
    let R (j : ℕ) : Op x.H := P j * near j * T j * near j * P j
    let w := E.P I (u n)
    have hw : OccupiedSoftColumn c S a w :=
      ((occupied_soft_number S hF n hv).energyProjection S hF measurableSet_Iic).energyProjection S hF hI
    have hRows : (∑ j ∈ rows n, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨hχj, hWide⟩ := hχ j
      by_cases hB : B j ≤ 4*a
      · have hR {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R j (E.bounded f w) = 0 := by
          have hPf := occupied_soft_projection_zero S hF (hP j)
            (occupied_soft_multiplier S hF hf hw) _ (hGuard j _)
            (fun _ _ he hLeg hs => hs.not_ge
              ((occupied_soft_square_le (occupied_soft_body_cap he) hLeg).trans (hPrice j hB)))
          change P j (E.bounded f w) = 0 at hPf
          change P j (near j (T j (near j (P j (E.bounded f w))))) = 0
          simp only [hPf, map_zero]
        have hSquare : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hχj hχj
        rw [hR hWide, hR hSquare, map_zero, map_zero, zero_add, smul_zero]
      · have hBelow : c.mass*a < c.mass*(B j/4) :=
          mul_lt_mul_of_pos_left (by linarith) reached_prefix_mass_pos
        rw [rareReturn_outer_conversion_kernel E hχj hWide
          (R j) hBelow (fun e he => (hWindow j e he).1)
          (fun e he => (hWindow j e he).2) (hw.boundedEnergy S hF), smul_zero]
    have hg := hRead n (u n) (compressionInput_energy _ _ _) (compressionInput_count _ _ _)
    change Graph G.operator (u n) (E.P I (∑ j ∈ rows n, (1/2 : ℂ) •
      (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
        E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))) at hg
    rwa [hRows, map_zero] at hg
  · exact Eventually.of_forall fun _ => rfl

end QG.Scalar.Fields
