import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberColour

/-! The relative number commutator preserves the physical energy band
and the native annular form. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_numberReturn_scalar from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicNumberNormalization

private def inverseNumberWeight (ℓ z : ℝ) : ℂ :=
  (((Real.sqrt (ℓ*(1+|z|)))⁻¹ : ℝ) : ℂ)

private theorem inverseNumberWeight_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ) :
    ‖inverseNumberWeight ℓ z‖ ≤ (Real.sqrt ℓ)⁻¹ := by
  rw [inverseNumberWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos_of_pos hℓ) (Real.sqrt_le_sqrt (by
    exact le_mul_of_one_le_right hℓ.le (by simp)))

private theorem inverseNumberWeight_borel {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsBoundedBorel (inverseNumberWeight ℓ) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul
      (measurable_const.add continuous_abs.measurable))).inv,
    (Real.sqrt ℓ)⁻¹, inverseNumberWeight_bound hℓ⟩

/-- On the energy clip, normalizing the number half-count is a bounded
multiplier applied to the native clipped half-count. -/
theorem wickVertexDyadic_numberWeight_on_clip {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (u : H.E) :
    let Q := (S.fock ħ).energy.P (Iic D)
    ‖wickVertexDyadic_numberWeight S r ℓ (Q u)‖ ≤
      (Real.sqrt ℓ)⁻¹ * ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D u‖ := by
  intro Q
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  let e := ħ/(24*r*ℓ)
  have he : 0 < e := by dsimp [e]; positivity
  let v := Q u
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  let Y := wickVertexDyadic_numberWeight S r ℓ
  let N := (S.fock ħ).number
  let R := N.bounded (inverseNumberWeight ℓ)
  let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
    (wickVertexDyadic_annulus_measurable _ _)
  let G := wickVertexDyadic_countAndCharge r ℓ {
    value := fun n _ => 1+(n : ℝ)
    measurable := fun _ => measurable_const
    perm := fun _ _ _ => rfl }
  let g := wickVertexDyadic_overlapSymbol (1/ℓ)
  have hEq : Y v = R (B u) := by
    apply S.ext
    intro n
    have hClip := (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) n u
    filter_upwards [A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel (D/e)) n v,
      G.spectral_bounded S (wickVertexDyadic_overlapSymbol_borel _) n v, hClip,
      ShellObservable.number.spectral_bounded S (inverseNumberWeight_borel hℓ₀) n (B u)] with k hA hG hQ hR
    change S.wave n (B u) k = wickVertexDyadic_annularWeightSymbol (D/e) (A.value n k) • S.wave n v k at hA
    change S.wave n (Y v) k = g (A.value n k,1+(n : ℝ)) • S.wave n v k at hG
    change S.wave n v k = if (freeTotal ħ k).1 ≤ D then S.wave n u k else 0 at hQ
    change S.wave n (R (B u)) k = inverseNumberWeight ℓ n • S.wave n (B u) k at hR
    rw [hR, hG, hA, smul_smul]
    by_cases hD : (freeTotal ħ k).1 ≤ D
    · have ha₀ : 0 ≤ A.value n k := by
        simp only [A, relativeEntry_countBandNumber]
        exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
      have haN : A.value n k ≤ (n : ℝ) := by
        simp only [A, relativeEntry_countBandNumber]
        calc
          _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
          _ = _ := by simp
      have ht : e*A.value n k ≤ (freeTotal ħ k).1 :=
        relativeEntry_countBand_energy hħ.le (wickVertexDyadic_annulus_measurable _ _) (by
          intro p hp
          simpa only [e, mul_one_div] using (mul_le_mul_of_nonneg_left hp.1 hħ.le)) k
      rw [wickVertexDyadic_numberReturn_scalar he hℓ ha₀ haN ht hD, ← mul_assoc]
      have hh : inverseNumberWeight ℓ n * ↑(Real.sqrt (ℓ*(1+(n : ℝ)))) = 1 := by
        rw [inverseNumberWeight, abs_of_nonneg (Nat.cast_nonneg n), ← Complex.ofReal_mul,
          inv_mul_cancel₀ (Real.sqrt_pos_of_pos (by positivity)).ne', Complex.ofReal_one]
      rw [hh, one_mul]
    · rw [hQ, ite_eq_right hD, smul_zero, smul_zero]
  change ‖Y v‖ ≤ (Real.sqrt ℓ)⁻¹ * ‖B u‖
  rw [hEq]
  exact ContinuousLinearMap.le_of_opNorm_le R
    (boundedNorm N (inverseNumberWeight_borel hℓ₀) (by positivity) (inverseNumberWeight_bound hℓ₀)) _

/-- The normalized number commutator can be fed back into the energy
estimate with only a constant depending on the number exponent. -/
theorem wickVertexDyadic_numberRelative_native {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D w : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ)
    (T : Op H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x y : H.E, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖))
    (hBand : ∀ m n : ℕ, ¬(m+1=n ∨ n+1=m) →
      (countNumberSector S m).comp (T.comp (countNumberSector S n)) = 0)
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) →
      (((S.fock ħ).energy.P s).comp (T.comp ((S.fock ħ).energy.P t))) = 0)
    {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (q : ℕ) (hq : p ≤ (q : ℝ)) :
    let E := (S.fock ħ).energy
    let F := (S.fock ħ).number.bounded (fun z => wickVertexDyadic_homogeneousCut p L (1+|z|))
    ∃ Z : Op H,
      (∀ y : H.E, Z (F y) = F (T y) - T (F y)) ∧
      (∀ x y : H.E, ‖⟪x,Z y⟫_ℂ‖ ≤ (8 * δ * (q : ℝ) * 2^q) *
        (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
          ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖)) ∧
      (∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
        (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) → (E.P s).comp (Z.comp (E.P t)) = 0) := by
  intro E F
  let N := (S.fock ħ).number
  let Q := E.P (Iic D)
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  let g (z : ℝ) := wickVertexDyadic_homogeneousCut p L (1+|z|)
  let i (z : ℝ) := (g z)⁻¹
  let R := N.bounded i
  let Z := F.comp (T.comp R) - T
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hg : IsBoundedBorel g := by
    obtain ⟨hMeas, k, hk⟩ := wickVertexDyadic_homogeneousCut_borel hp L
    rw [max_eq_right hL.le] at hMeas hk
    exact ⟨hMeas.comp (measurable_const.add continuous_abs.measurable), k, fun z => hk (1+|z|)⟩
  have hLower (z : ℝ) : 0 < min (1 : ℝ) L ∧ min (1 : ℝ) L ≤ min ((1+|z|)^p) L :=
    ⟨lt_min one_pos hL, min_le_min (Real.one_le_rpow (by simp) hp) le_rfl⟩
  have hPos (z : ℝ) : 0 < min ((1+|z|)^p) L := (hLower z).1.trans_le (hLower z).2
  have hNorm (z : ℝ) : ‖g z‖ = min ((1+|z|)^p) L := by
    simp only [g, wickVertexDyadic_homogeneousCut, abs_of_nonneg (by positivity : 0 ≤ 1+|z|),
      Complex.norm_real, Real.norm_of_nonneg (hPos z).le]
  have hi : IsBoundedBorel i := by
    refine ⟨hg.1.inv, (min (1 : ℝ) L)⁻¹, fun z => ?_⟩
    rw [show i z = (g z)⁻¹ from rfl, norm_inv, hNorm]
    exact inv_anti₀ (hLower z).1 (hLower z).2
  have hPoint (z : ℝ) : i z * g z = 1 :=
    inv_mul_cancel₀ (norm_pos_iff.mp (by rw [hNorm]; exact hPos z))
  have hAdj : F.adjoint = F := by
    change (N.bounded g).adjoint = N.bounded g
    rw [boundedAdj N hg]
    exact congrArg N.bounded (funext fun z => Complex.conj_ofReal _)
  have hInvL (u : H.E) : R (F u) = u := by
    change N.bounded i (N.bounded g u) = u
    rw [boundedMul N hi hg, show i*g = 1 from funext hPoint, boundedOne]
  have hInvR (u : H.E) : F (R u) = u := by
    change N.bounded g (N.bounded i u) = u
    rw [boundedMul N hg hi, mul_comm, show i*g = 1 from funext hPoint, boundedOne]
  have hF (s : Set ℝ) (hs : MeasurableSet s) (v : H.E) : F (E.P s v) = E.P s (F v) := by
    rw [← boundedInd E hs]
    exact wickVertexDyadic_energyShell_commute S ħ ShellObservable.number hg (indBB hs) v
  have hR (s : Set ℝ) (hs : MeasurableSet s) (v : H.E) : R (E.P s v) = E.P s (R v) := by
    rw [← boundedInd E hs]
    exact wickVertexDyadic_energyShell_commute S ħ ShellObservable.number hi (indBB hs) v
  have hSupport : ∀ x y : H.E, ⟪x,T y⟫_ℂ = ⟪Q x,T (Q y)⟫_ℂ := by
    apply wickVertexDyadic_support_of_form T B Q _ hT
    intro v
    have heq := E.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at heq
    have hv : Q (Q v) = Q v := (DFunLike.congr_fun heq v).symm
    let L := ((relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)).spectral S).bounded
        (wickVertexDyadic_annularWeightSymbol (D/(ħ/(24*r*ℓ))))
    change L (Q (Q v)) = L (Q v)
    rw [hv]
  have hInner (x y : H.E) : ⟪x,Z y⟫_ℂ = ⟪F x,T (R y)⟫_ℂ - ⟪x,T y⟫_ℂ := by
    change ⟪x,F (T (R y)) - T y⟫_ℂ = _
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hAdj]
  refine ⟨Z, fun y => ?_, fun x y => ?_, ?_⟩
  · change F (T (R (F y))) - T (F y) = _
    rw [hInvL]
  · have hEq : ⟪x,Z y⟫_ℂ = ⟪Q x,Z (Q y)⟫_ℂ := by
      rw [hInner, hInner, hSupport (F x) (R y), hSupport x y, hF (Iic D) measurableSet_Iic, hR (Iic D) measurableSet_Iic]
    have hNative := wickVertexDyadic_numberRelative_shell S hħ hr hℓ T hδ hT hBand
      hp hL q hq (Q x) (R (Q y))
    change ‖⟪Q x,F (T (R (Q y))) - T (F (R (Q y)))⟫_ℂ‖ ≤
      _ * (‖wickVertexDyadic_numberWeight S r ℓ (Q x)‖ *
        ‖wickVertexDyadic_numberWeight S r ℓ (F (R (Q y)))‖) at hNative
    rw [hInvR] at hNative
    rw [hEq]
    refine hNative.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (wickVertexDyadic_numberWeight_on_clip S hħ hr hℓ x)
        (wickVertexDyadic_numberWeight_on_clip S hħ hr hℓ y) (norm_nonneg _) (by positivity))
      (by positivity)).trans_eq ?_)
    change _ = (8 * δ * (q : ℝ) * 2^q) * (‖B x‖ * ‖B y‖)
    have hsq : (Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ)⁻¹ = ℓ⁻¹ := by
      rw [← mul_inv, ← pow_two, Real.sq_sqrt hℓ₀.le]
    rw [show (Real.sqrt ℓ)⁻¹ * ‖B x‖ * ((Real.sqrt ℓ)⁻¹ * ‖B y‖) =
      ((Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ)⁻¹) * (‖B x‖ * ‖B y‖) by ring, hsq]
    field_simp
  · intro s t hs ht hsep
    ext v
    have hz (u : H.E) : E.P s (T (E.P t u)) = 0 := DFunLike.congr_fun (hTransfer hs ht hsep) u
    change E.P s (F (T (R (E.P t v))) - T (E.P t v)) = 0
    rw [map_sub, hR t ht, ← hF s hs, hz, hz, map_zero, sub_zero]

end QG.Scalar.Fields
