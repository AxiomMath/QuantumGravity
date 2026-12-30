import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChosenMass
import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse

/-! Rank and norm bounds for the chronological phase derivative. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations Filter MeasureTheory Set
open QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotGrazingChronologicalRank
variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem chosenGrazing_row_norm (u v : Param) : ‖rowApply u v‖ ≤ 2*‖u‖*‖v‖ := by
  unfold rowApply
  calc
    _ ≤ ‖u.1*v.1‖ + ‖u.2*v.2‖ := norm_add_le _ _
    _ ≤ ‖u‖*‖v‖ + ‖u‖*‖v‖ := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (norm_fst_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem pilotGrazingChosenRank (D : PilotSettings.Design) {t₀ γ m M : ℝ}
    (ht : 0 < t₀) (hγ : 0 < γ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ μ > (0:ℝ), ∃ V ≥ (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ}
      (T : PilotPlan w P N L C) (S : History → Tangent) (r : Record)
      (l : Fin 3), 0 < l.val →
    ∀ (Z Z' : ℝ → Param) (pRad : ℝ → ℝ) (ratio : Fin 6 → ℝ) {σ : ℝ}, |σ| = 1 →
      (∀ t ∈ Icc 0 t₀, HasDerivAt Z (Z' t) t) → ContinuousOn Z' (Icc 0 t₀) →
      (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ σ * rowDet (Z s) (Z' t)) →
      (∀ t ∈ Icc 0 t₀, ‖Z t‖ ≤ M) → ContinuousOn pRad (Icc 0 t₀) →
      (∀ t ∈ Icc 0 t₀, m ≤ |pRad t| ∧ |pRad t| ≤ M) →
      (∀ i ∈ ({leftArm l,rightArm l} : Finset (Fin 6)), m ≤ ratio i ∧ ratio i ≤ M ∧
        ∃ (y p : ℝ → Space3) (E : Bool → BumpFrame w),
          T.sites i r = .grazing y p (D.endBump N i) (pilotChosenGrazingDate t₀ i) E) →
      let K := T.K (leftArm l)
      let β := (T.predict (leftArm l) r).val
      let F := phasePair S T r (leftArm l) (rightArm l)
      let row := fun i => ∫ t in Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i),
        grazingChronologicalWeight (ratio i) (T.arms i r).h pRad t • Z t
      0 < K →
      (∀ v : Param, ‖fderiv ℝ F β v -
        K • ((rowApply (row (leftArm l)) v,rowApply (row (rightArm l)) v) : Param)‖ ≤
          μ*K*‖v‖) →
      (∀ v : Param, μ*K*‖v‖ ≤ ‖fderiv ℝ F β v‖) ∧ ‖fderiv ℝ F β‖ ≤ V*K := by
  let δ := t₀/32
  let mass := m^2 * (δ/2)
  let U := M * (M^2 * (3 * δ))
  let B := 2 * U
  let margin := γ * δ * mass * mass / B
  let μ := margin / 2
  let V := 2 * U + μ
  have hδ : 0 < δ := by positivity
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hMassPos : 0 < mass := by positivity
  have hB : 0 < B := by positivity
  have hμ : 0 < μ := by positivity
  have hV : 0 ≤ V := by positivity
  let nWidth (i : Fin 6) := ⌈D.width i / (δ/4)⌉₊
  have hWidth (i : Fin 6) : ∀ᶠ N : ℕ in atTop, D.width i / N < δ/4 := by
    filter_upwards [eventually_gt_atTop (nWidth i)] with N hN
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_le (nWidth i) |>.trans_lt hN)
    have h := (Nat.le_ceil (D.width i / (δ/4))).trans_lt (Nat.cast_lt.mpr hN)
    apply (div_lt_iff₀ hn).mpr
    simpa only [mul_comm] using (div_lt_iff₀ (by positivity : 0 < δ/4)).mp h
  refine ⟨μ, hμ, V, hV, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_all.mpr hWidth] with N hN hWidthN
  intro L C T S r l hl Z Z' pRad ratio σ hσ hDeriv hDerivCont hOrient hZ hp hpBound
    hSite K β F row hK hError
  let I (i : Fin 6) := Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)
  let W (i : Fin 6) := grazingChronologicalWeight (ratio i) (T.arms i r).h pRad
  let i₀ := leftArm l
  let i₁ := rightArm l
  let A := fderiv ℝ F β
  have hLater (i : Fin 6) (hi : i ∈ ({i₀,i₁} : Finset (Fin 6))) : 2 ≤ i.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · rw [hi]
      change 2 ≤ 2*l.val
      omega
    · rw [hi]
      change 2 ≤ 2*l.val+1
      omega
  have hZCont : ContinuousOn Z (Icc 0 t₀) := fun t ht' =>
    (hDeriv t ht').continuousAt.continuousWithinAt
  have hArm (i : Fin 6) (hi : i ∈ ({i₀,i₁} : Finset (Fin 6))) :
      I i ⊆ Icc 0 t₀ ∧ IntegrableOn (W i) (I i) ∧ (∀ t ∈ I i, 0 ≤ W i t) ∧
      IntegrableOn (fun t => W i t • Z t) (I i) ∧
      mass ≤ (∫ t in I i, W i t) ∧ ‖row i‖ ≤ U := by
    obtain ⟨hRatioLo, hRatioHi, y, p, E, hInstalled⟩ := hSite i hi
    obtain ⟨hI, hInt, hMass, hUpper⟩ := pilotGrazingChosenMass D ht hm hN T i
      (hLater i hi) r (hWidthN i) hInstalled ⟨hRatioLo,hRatioHi⟩ hp hpBound
    have hNonneg (t : ℝ) (_ : t ∈ I i) : 0 ≤ W i t := by
      dsimp only [W, grazingChronologicalWeight]
      exact mul_nonneg (mul_nonneg (hm.le.trans hRatioLo) (sq_nonneg _)) (abs_nonneg _)
    obtain ⟨hRowInt, hRow⟩ := weighted_chronological_row_bound measurableSet_Icc
      (hZCont.mono hI) hInt hNonneg (fun t ht' => hZ t (hI ht'))
    exact ⟨hI, hInt, hNonneg, hRowInt, hMass,
      hRow.trans (mul_le_mul_of_nonneg_left hUpper hMpos.le)⟩
  obtain ⟨hI₀, hInt₀, hNonneg₀, hRowInt₀, hMass₀, hUpper₀⟩ := hArm i₀ (by simp)
  obtain ⟨hI₁, hInt₁, hNonneg₁, hRowInt₁, hMass₁, hUpper₁⟩ := hArm i₁ (by simp)
  have hGapEq : pilotChosenGrazingStart t₀ i₁ - pilotChosenGrazingStop t₀ i₀ = δ := by
    simp only [i₀, i₁, pilotChosenGrazingStart, pilotChosenGrazingStop, leftArm, rightArm,
      Nat.cast_add, Nat.cast_one, δ]
    ring
  have hGap : pilotChosenGrazingStop t₀ i₀ < pilotChosenGrazingStart t₀ i₁ :=
    sub_pos.mp (hGapEq.symm ▸ hδ)
  have hRows : ‖row i₀‖ + ‖row i₁‖ ≤ B := by dsimp only [B]; linarith
  have hLower (v : Param) : margin * ‖v‖ ≤ ‖(rowApply (row i₀) v, rowApply (row i₁) v)‖ := by
    have h := weighted_chronological_lower hσ hγ hMassPos hMassPos hB hGap hI₀ hI₁
      hDeriv hDerivCont hOrient hInt₀ hInt₁ hNonneg₀ hNonneg₁ hRowInt₀ hRowInt₁
      hMass₀ hMass₁ hRows v
    simpa only [hGapEq, margin] using h
  refine ⟨?_, ?_⟩
  · have h := grazing_lower_after_row_errors hK hLower hError
    simpa only [show margin - μ = μ by dsimp only [μ]; ring] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hV hK.le)
    intro v
    let q : Param := (rowApply (row i₀) v, rowApply (row i₁) v)
    have hRowBound (i : Fin 6) (hi : ‖row i‖ ≤ U) : ‖rowApply (row i) v‖ ≤ 2*U*‖v‖ :=
      (chosenGrazing_row_norm (row i) v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (norm_nonneg _))
    have hq : ‖q‖ ≤ 2*U*‖v‖ := max_le (hRowBound i₀ hUpper₀) (hRowBound i₁ hUpper₁)
    have hScaled : ‖K • q‖ ≤ K * (2*U*‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg hK.le]
      exact mul_le_mul_of_nonneg_left hq hK.le
    change ‖A v‖ ≤ (V*K) * ‖v‖
    calc
      _ = ‖(A v - K • q) + K • q‖ := by rw [sub_add_cancel]
      _ ≤ ‖A v - K • q‖ + ‖K • q‖ := norm_add_le _ _
      _ ≤ μ*K*‖v‖ + K*(2*U*‖v‖) := add_le_add (hError v) hScaled
      _ = _ := by dsimp only [V]; ring

end QG.Scalar.Measurements.Stations
