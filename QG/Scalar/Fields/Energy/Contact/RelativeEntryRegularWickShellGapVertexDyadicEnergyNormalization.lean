import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicOverlapNorm
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSpectralBlock
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition

/-! The energy-normalized half-count is the same native sector weight
used in the translated form, with one bounded spectral factor removed. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- The energy coordinate of the literal physical charge on each shell. -/
def wickVertexDyadic_energyLabel (ħ : ℝ) : ShellObservable ℝ where
  value _ k := (freeTotal ħ k).1
  measurable m := measurable_fst.comp ((ShellObservable.charge ħ).measurable m)
  perm m σ k := congrArg Prod.fst ((ShellObservable.charge ħ).perm m σ k)

/-- The bounded energy-normalized physical half-count. -/
def wickVertexDyadic_energyWeight {H : Hilbert} (S : Sectors H) (ħ r ℓ : ℝ) : Op H :=
  ((wickVertexDyadic_countAndCharge r ℓ (wickVertexDyadic_energyLabel ħ)).spectral S).bounded
    (wickVertexDyadic_overlapSymbol ((ħ / (24*r*ℓ)) / ℓ))

/-- The original physical half-count, on both exact energy caps. -/
def wickVertexDyadic_clippedCountWeight {H : Hilbert} (S : Sectors H)
    (ħ r ℓ D : ℝ) : Op H :=
  (((relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)).spectral S).bounded
    (wickVertexDyadic_annularWeightSymbol (D / (ħ / (24*r*ℓ))))).comp
      ((S.fock ħ).energy.P (Iic D))

theorem wickVertexDyadic_energyWeight_bessel {H : Hilbert} (S : Sectors H) (d : ℕ)
    (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) (ħ : ℝ) (hħ : 0 ≤ ħ)
    (s : Finset ℕ) (u : H.E) :
    ∑ n ∈ s, ‖wickVertexDyadic_energyWeight S ħ ((2 : ℝ)^(d+n)) (ℓ n) u‖^2 ≤
      288 * ‖u‖^2 :=
  wickVertexDyadic_energyOverlap_norm S d ℓ hℓ ħ hħ s u

private def wickVertexDyadic_energyReturnSymbol (e ℓ D x : ℝ) : ℂ :=
  (Real.sqrt ((ℓ/e) * max 0 (min x D)) : ℝ)

private theorem wickVertexDyadic_energyReturnSymbol_borel (e ℓ D : ℝ)
    (he : 0 < e) (hℓ : 0 < ℓ) :
    IsBoundedBorel (wickVertexDyadic_energyReturnSymbol e ℓ D) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (measurable_const.max (measurable_id.min measurable_const)))),
    Real.sqrt ((ℓ/e) * max 0 D), ?_⟩
  intro x
  rw [wickVertexDyadic_energyReturnSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (min_le_right _ _)) (div_nonneg hℓ.le he.le))

private theorem wickVertexDyadic_energyReturn_scalar {e ℓ D t a : ℝ}
    (he : 0 < e) (hℓ : 1 ≤ ℓ) (ha : 0 ≤ a)
    (ht : e * a ≤ t) (hD : t ≤ D) :
    wickVertexDyadic_annularWeightSymbol (D/e) a =
      wickVertexDyadic_energyReturnSymbol e ℓ D t *
        wickVertexDyadic_overlapSymbol (e/ℓ) (a,t) := by
  have hℓ₀ : 0 < ℓ := by linarith
  have ht₀ : 0 ≤ t := (mul_nonneg he.le ha).trans ht
  have haD : a ≤ D/e := (le_div_iff₀ he).mpr (by rw [mul_comm]; exact ht.trans hD)
  have hx : 0 ≤ e/ℓ*a/t := div_nonneg (mul_nonneg (div_nonneg he.le hℓ₀.le) ha) ht₀
  have hxHi : e/ℓ*a/t ≤ 288 := by
    rcases ht₀.eq_or_lt with htz | htp
    · rw [← htz, div_zero]; norm_num
    · apply (div_le_iff₀ htp).mpr
      have h₁ := mul_le_mul_of_nonneg_right
        (div_le_self he.le hℓ) ha
      linarith
  simp only [wickVertexDyadic_annularWeightSymbol, wickVertexDyadic_energyReturnSymbol,
    wickVertexDyadic_overlapSymbol, max_eq_right ha, min_eq_right haD,
    min_eq_left hD, max_eq_right ht₀, max_eq_right hx, min_eq_right hxHi,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.sqrt_mul (mul_nonneg (div_nonneg hℓ₀.le he.le) ht₀)]
  congr 1
  rcases ht₀.eq_or_lt with htz | htp
  · have ha₀ : a = 0 := le_antisymm ((mul_le_mul_iff_right₀ he).mp (by
        simpa only [← htz, mul_comm e a, zero_mul, mul_zero] using ht)) ha
    simp [← htz, ha₀]
  · field_simp [he.ne', hℓ₀.ne', htp.ne']

theorem wickVertexDyadic_energyShell_commute {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {X : Type} [MeasurableSpace X] (A : ShellObservable X) {f : X → ℂ} {g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    (A.spectral S).bounded f ((S.fock ħ).energy.bounded g v) =
      (S.fock ħ).energy.bounded g ((A.spectral S).bounded f v) := by
  have he : (S.fock ħ).energy.bounded g = (S.fock ħ).charge.bounded (g ∘ Prod.fst) :=
    marginalBounded (S.fock ħ).charge measurable_fst hg
  rw [he]
  have hgb : IsBoundedBorel (g ∘ Prod.fst : Four → ℂ) := by
    obtain ⟨hm, C, hC⟩ := hg
    exact ⟨hm.comp measurable_fst, C, fun k => hC k.1⟩
  exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S A
    (ShellObservable.charge ħ) hf hgb).eq v

private theorem wickVertexDyadic_shellEnergy_bounded {H : Hilbert} (S : Sectors H)
    (ħ : ℝ) {g : ℝ → ℂ} (hg : IsBoundedBorel g) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock ħ).energy.bounded g v) k =
      g (freeTotal ħ k).1 • S.wave n v k :=
  (S.energy_graph hg.1 v ((S.fock ħ).energy.bounded g v)).mp
    (graphBounded (S.fock ħ).energy hg v) n

/-- Restore the native half-count by multiplying by the bounded energy
factor on the same sharp window. The equality holds on the entire
physical Fock space, including the vacuum and all spectator sectors. -/
theorem wickVertexDyadic_energyWeight_factor {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (u : H.E) :
    let E := (S.fock ħ).energy
    let Q := E.P (Iic D)
    let e := ħ/(24*r*ℓ)
    wickVertexDyadic_clippedCountWeight S ħ r ℓ D u =
      E.bounded (wickVertexDyadic_energyReturnSymbol e ℓ D)
        (wickVertexDyadic_energyWeight S ħ r ℓ (Q u)) := by
  intro E Q e
  have hℓ₀ : 0 < ℓ := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  let ann := wickVertexDyadic_annulus r ℓ
  let ha := wickVertexDyadic_annulus_measurable r ℓ
  let A := relativeEntry_countBandNumber ann ha
  let G := wickVertexDyadic_countAndCharge r ℓ (wickVertexDyadic_energyLabel ħ)
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  let g := wickVertexDyadic_overlapSymbol (e/ℓ)
  let b := wickVertexDyadic_energyReturnSymbol e ℓ D
  let w := Q u
  let v := wickVertexDyadic_energyWeight S ħ r ℓ w
  change (A.spectral S).bounded f w = E.bounded b v
  have hFloor : ∀ k ∈ ann, e ≤ ħ * ‖k‖ := by
    intro k hk
    have h := hk.1
    change 1/(24*r*ℓ) ≤ ‖k‖ at h
    have h' := mul_le_mul_of_nonneg_left h hħ.le
    simpa only [e, mul_one_div] using h'
  apply S.ext
  intro n
  have hQ := (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
    (measurable_fst measurableSet_Iic) n u
  filter_upwards [A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel _) n w,
    G.spectral_bounded S (wickVertexDyadic_overlapSymbol_borel _) n w,
    wickVertexDyadic_shellEnergy_bounded S ħ (wickVertexDyadic_energyReturnSymbol_borel e ℓ D he hℓ₀) n v,
    hQ] with k hA hG hE hQ
  change S.wave n v k = g (A.value n k, (freeTotal ħ k).1) • S.wave n w k at hG
  change S.wave n w k = if (freeTotal ħ k).1 ≤ D then S.wave n u k else 0 at hQ
  rw [hA, hE, hG, smul_smul]
  by_cases hD : (freeTotal ħ k).1 ≤ D
  · have hCount : 0 ≤ A.value n k := by
      simp only [A, relativeEntry_countBandNumber]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    rw [wickVertexDyadic_energyReturn_scalar he hℓ hCount
      (relativeEntry_countBand_energy hħ.le ha hFloor k) hD]
  · rw [hQ, ite_eq_right hD, smul_zero, smul_zero]

/-- An empty annulus is annihilated by the half-count. The lower end of
the occupied energy clip can therefore be imposed on both test vectors. -/
theorem wickVertexDyadic_clippedCountWeight_support {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D) (v : H.E) :
    let E := (S.fock ħ).energy
    let e := ħ/(24*r*ℓ)
    let P := E.P (Icc e D)
    wickVertexDyadic_clippedCountWeight S ħ r ℓ D (P v) =
      wickVertexDyadic_clippedCountWeight S ħ r ℓ D v := by
  intro E e P
  let ann := wickVertexDyadic_annulus r ℓ
  let ha := wickVertexDyadic_annulus_measurable r ℓ
  let A := relativeEntry_countBandNumber ann ha
  let f := wickVertexDyadic_annularWeightSymbol (D/e)
  let Q := E.P (Iic D)
  have hℓ₀ : 0 < ℓ := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hFloor : ∀ k ∈ ann, e ≤ ħ * ‖k‖ := by
    intro k hk
    have h := hk.1
    change 1/(24*r*ℓ) ≤ ‖k‖ at h
    have h' := mul_le_mul_of_nonneg_left h hħ.le
    simpa only [e, mul_one_div] using h'
  have hQP : Q (P v) = P v := by
    have hOp := E.inter (Iic D) (Icc e D) measurableSet_Iic measurableSet_Icc
    rw [inter_eq_right.mpr (show Icc e D ⊆ Iic D from fun _ h => h.2)] at hOp
    exact (DFunLike.congr_fun hOp v).symm
  change (A.spectral S).bounded f (Q (P v)) = (A.spectral S).bounded f (Q v)
  rw [hQP]
  apply S.ext
  intro n
  let H₀ := ShellObservable.charge ħ
  have hP := H₀.spectral_event S (Prod.fst ⁻¹' Icc e D)
    (measurable_fst measurableSet_Icc) n v
  have hQ := H₀.spectral_event S (Prod.fst ⁻¹' Iic D)
    (measurable_fst measurableSet_Iic) n v
  filter_upwards [A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel _) n (P v),
    A.spectral_bounded S (wickVertexDyadic_annularWeightSymbol_borel _) n (Q v), hP, hQ]
    with k hL hR hP hQ
  have hP' : S.wave n (P v) k = (if H₀.value n k ∈ Prod.fst ⁻¹' Icc e D then S.wave n v k else 0) := hP
  have hQ' : S.wave n (Q v) k = (if H₀.value n k ∈ Prod.fst ⁻¹' Iic D then S.wave n v k else 0) := hQ
  rw [hL, hR, hP', hQ']
  by_cases hED : H₀.value n k ∈ Prod.fst ⁻¹' Iic D
  · rw [ite_eq_left hED]
    by_cases heE : e ≤ (freeTotal ħ k).1
    · rw [ite_eq_left (show H₀.value n k ∈ Prod.fst ⁻¹' Icc e D from ⟨heE, hED⟩)]
    · rw [ite_eq_right (fun hk : H₀.value n k ∈ Prod.fst ⁻¹' Icc e D => heE hk.1), smul_zero]
      have hNone (j : Fin n) : k j ∉ ann := by
        intro hj
        apply heE
        refine (hFloor _ hj).trans ?_
        rw [freeTotal_time]
        exact Finset.single_le_sum (f := fun i : Fin n => ħ * ‖k i‖)
          (fun i _ => mul_nonneg hħ.le (norm_nonneg _)) (Finset.mem_univ j)
      have hCount : A.value n k = 0 := by simp [A, relativeEntry_countBandNumber, hNone]
      rw [hCount]
      have hf : wickVertexDyadic_annularWeightSymbol (D/e) 0 = 0 := by
        simp [wickVertexDyadic_annularWeightSymbol, min_eq_right (div_nonneg hD he.le)]
      rw [hf, zero_smul]
  · rw [ite_eq_right hED, ite_eq_right (fun hk : H₀.value n k ∈ Prod.fst ⁻¹' Icc e D => hED hk.2)]

/-- On a spectral interval bounded above by B, restoring the original
half-count costs at most the square root of the corresponding multiplier. -/
theorem wickVertexDyadic_energyWeight_on_event {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D b : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hb : 0 ≤ b)
    {s : Set ℝ} (hs : MeasurableSet s) (hUpper : ∀ x ∈ s, x ≤ b)
    {v : H.E} (hv : (S.fock ħ).energy.P s v = v) :
    let e := ħ/(24*r*ℓ)
    ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D v‖ ≤
      Real.sqrt ((ℓ/e)*b) * ‖wickVertexDyadic_energyWeight S ħ r ℓ v‖ := by
  intro e
  let E := (S.fock ħ).energy
  let X := wickVertexDyadic_energyWeight S ħ r ℓ
  let Q := E.P (Iic D)
  have hℓ₀ : 0 < ℓ := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hXCom {g : ℝ → ℂ} (hg : IsBoundedBorel g) (u : H.E) :
      X (E.bounded g u) = E.bounded g (X u) :=
    wickVertexDyadic_energyShell_commute S ħ _ (wickVertexDyadic_overlapSymbol_borel _) hg u
  have hQX : X (Q v) = Q (X v) := by
    change X (E.P (Iic D) v) = E.P (Iic D) (X v)
    rw [← boundedInd E measurableSet_Iic]
    exact hXCom (indBB measurableSet_Iic) _
  have hSX : E.P s (X v) = X v := by
    rw [← boundedInd E hs, ← hXCom (indBB hs), boundedInd E hs, hv]
  have hSQ : E.P s (X (Q v)) = X (Q v) := by
    rw [hQX]
    have heq : (E.P s).comp Q = Q.comp (E.P s) := by
      change E.P s * E.P (Iic D) = E.P (Iic D) * E.P s
      rw [← E.inter s (Iic D) hs measurableSet_Iic,
        ← E.inter (Iic D) s measurableSet_Iic hs, inter_comm]
    exact (DFunLike.congr_fun heq (X v)).trans (congrArg Q hSX)
  have hNorm : ‖X (Q v)‖ ≤ ‖X v‖ := by
    rw [hQX]
    exact (fromSpectral E).toEvents.contract measurableSet_Iic _
  rw [wickVertexDyadic_energyWeight_factor S hħ hr hℓ v]
  refine (wickVertexDyadic_norm_on_event E hs
    (wickVertexDyadic_energyReturnSymbol_borel e ℓ D he hℓ₀) (Real.sqrt_nonneg _) ?_ hSQ).trans
      (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))
  intro x hx
  rw [wickVertexDyadic_energyReturnSymbol, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (max_le hb ((min_le_left _ _).trans (hUpper x hx))) (div_nonneg hℓ₀.le he.le))

end QG.Scalar.Fields
