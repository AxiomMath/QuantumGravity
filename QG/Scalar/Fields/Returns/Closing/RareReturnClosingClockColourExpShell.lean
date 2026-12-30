import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

/-! The bounded exponential commutator on one literal energy-transfer shell. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private wickVertexDyadic_energyBin_pair_range
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

set_option maxHeartbeats 950000 in
/-- The exponential similarity error retains both clipped annular
half-counts. Its coefficient uses the true shell transfer width and is
independent of the parameter truncating the exponential weight. -/
theorem rareReturn_closing_colour_exp_shell {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D w : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D) (hw : 0 < w)
    (T : Op H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x y : H.E, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖))
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) →
      ((S.fock ħ).energy.P s).comp (T.comp ((S.fock ħ).energy.P t)) = 0)
    {θ U : ℝ} (hθ : 0 ≤ θ) (x y : H.E) :
    let E := (S.fock ħ).energy
    let F := E.bounded (fun z : ℝ => (Real.exp (θ * min z U) : ℂ))
    let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤
      (6 * δ * (Real.exp (2*θ*w) - 1)) * (‖B x‖ * ‖B (F y)‖) := by
  intro E F B
  let e := ħ/(24*r*ℓ)
  let Q := E.P (Icc e D)
  let f (z : ℝ) := Real.exp (θ * min z U)
  let g (z : ℝ) : ℂ := (f z : ℂ)
  let i (z : ℝ) : ℂ := ((f (max e z))⁻¹ : ℝ)
  let R := E.bounded i
  let η := Real.exp (2*θ*w) - 1
  let C := 2*δ*η
  have hη : 0 ≤ η := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hMono : Monotone f := fun _ _ h =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_min_right U h) hθ)
  have hPos (z : ℝ) : 0 < f z := Real.exp_pos _
  have hf : Measurable f := by unfold f; fun_prop
  have hg : IsBoundedBorel g := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hf, f U, fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (hPos z).le]
    exact Real.exp_le_exp.mpr (by
      simpa only [min_self] using mul_le_mul_of_nonneg_left (min_le_right z U) hθ)
  have hi : IsBoundedBorel i := by
    refine ⟨Complex.continuous_ofReal.measurable.comp ((hf.comp (measurable_const.max measurable_id)).inv),
      (f e)⁻¹, fun z => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hPos _).le)]
    exact inv_anti₀ (hPos e) (hMono (le_max_left _ _))
  have hG : star g = g := by ext z; exact Complex.conj_ofReal _
  have hFull : ∀ u v : H.E, ⟪u,T v⟫_ℂ = ⟪Q u,T (Q v)⟫_ℂ :=
    wickVertexDyadic_support_of_form T B Q
      (wickVertexDyadic_clippedCountWeight_support S hħ hr hℓ hD) hT
  have hComB {g' : ℝ → ℂ} (hg' : IsBoundedBorel g') (v : H.E) :
      B (E.bounded g' v) = E.bounded g' (B v) := by
    let P₀ := E.P (Iic D)
    let A := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    let f₀ := wickVertexDyadic_annularWeightSymbol (D/e)
    change (A.spectral S).bounded f₀ (P₀ (E.bounded g' v)) =
      E.bounded g' ((A.spectral S).bounded f₀ (P₀ v))
    rw [wickVertexDyadic_event_multiplier E measurableSet_Iic hg']
    exact wickVertexDyadic_energyShell_commute S ħ A
      (wickVertexDyadic_annularWeightSymbol_borel _) hg' (P₀ v)
  obtain ⟨M, hM⟩ := exists_nat_gt (D/w)
  have hMW : D < w*M := by
    have h := (div_lt_iff₀ hw).mp hM
    simpa only [mul_comm] using h
  let S₀ := Finset.range M
  let J (j : ℕ) := wickVertexDyadic_energyBin w e D j
  let P (j : ℕ) := E.P (J j)
  let edge (m n : ℕ) := m ≤ n+1 ∧ n ≤ m+1
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hInv (v : H.E) : Q (R (F v)) = Q v := by
    apply wickVertexDyadic_event_inverse E measurableSet_Icc hg hi _ v
    intro z hz
    change (↑((f (max e z))⁻¹) : ℂ) * ↑(f z) = 1
    rw [max_eq_right hz.1, ← Complex.ofReal_mul, inv_mul_cancel₀ (hPos z).ne',
      Complex.ofReal_one]
  have hBessel (v : H.E) : ∑ j ∈ S₀, ‖B (P j v)‖^2 ≤ ‖B v‖^2 := by
    have hXP (j : ℕ) : B (P j v) = P j (B v) := by
      unfold P
      rw [← boundedInd E (hJ j)]
      exact hComB (indBB (hJ j)) _
    simp only [hXP]
    have hSum := (wickVertexDyadic_energyBin_resolution E hw he.le hMW (B v)).2
    change (∑ j ∈ Finset.range M, ‖E.P (wickVertexDyadic_energyBin w e D j) (B v)‖ ^ 2) ≤ _
    rw [hSum]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fromSpectral E).toEvents.contract measurableSet_Icc _) 2
  have hRow (m : ℕ) (_ : m ∈ S₀) : (S₀.filter (edge m)).card ≤ 3 := by
    simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree S₀ m
  have hCol (n : ℕ) (_ : n ∈ S₀) : (S₀.filter (fun m => edge m n)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree S₀ n
  have hZero (m n : ℕ) (_ : m ∈ S₀) (_ : n ∈ S₀) (hmn : ¬edge m n)
      (u v : H.E) : ⟪P m u, T (P n v)⟫_ℂ = 0 := by
    have hSelf : (P m).adjoint = P m := E.symm _ (hJ m)
    rw [← hSelf, ContinuousLinearMap.adjoint_inner_left]
    have h := DFunLike.congr_fun (hTransfer (hJ m) (hJ n)
      (wickVertexDyadic_energyBin_separated hw hmn)) v
    change P m (T (P n v)) = 0 at h
    rw [h, inner_zero_right]
  have hBlock (m n : ℕ) (_ : m ∈ S₀) (_ : n ∈ S₀) (hmn : edge m n) (u v : H.E) :
      ‖⟪P m u, F (T (R (P n v))) - T (P n v)⟫_ℂ‖ ≤
        C * (‖B (P m u)‖ * ‖B (P n v)‖) := by
    let a := max e (w * min (m : ℝ) n)
    let b := a+2*w
    have ha : e ≤ a := le_max_left _ _
    have hab : a ≤ b := by dsimp [b]; linarith
    obtain ⟨hLeft, hRight⟩ := wickVertexDyadic_energyBin_pair_range hw.le hmn
    have hfb : f b / f a - 1 ≤ η := by
      have hm : min b U - min a U ≤ b-a := by
        rcases le_total U a with h | h
        · rw [min_eq_right (h.trans hab), min_eq_right h, sub_self]
          linarith
        · rw [min_eq_left h]
          linarith [min_le_left b U]
      rw [show f b / f a = Real.exp (θ * (min b U - min a U)) by
        dsimp only [f]; rw [← Real.exp_sub]; congr 1; ring]
      apply sub_le_sub_right (Real.exp_le_exp.mpr _) _
      exact (mul_le_mul_of_nonneg_left hm hθ).trans_eq (by dsimp only [b]; ring)
    have hOsc (z : ℝ) (hz : z ∈ Icc a b) :=
      wickVertexDyadic_oscillation_bounds (fun _ _ _ _ h => hMono h) hz (hPos a) hfb
    have hProj (j : ℕ) (v : H.E) : E.P (J j) (P j v) = P j v := by
      have heq := E.inter (J j) (J j) (hJ j) (hJ j)
      rw [inter_self] at heq
      exact (DFunLike.congr_fun heq v).symm
    have h₁ (z : ℝ) (hz : z ∈ J m) : ‖g z - (f a : ℂ)‖ ≤ f a * η :=
      (hOsc z (hLeft hz)).1
    have h₂ (z : ℝ) (hz : z ∈ J n) : ‖(f a : ℂ) * i z - 1‖ ≤ η := by
      have hz' : e ≤ z := ha.trans (hRight hz).1
      simpa only [i, max_eq_right hz'] using (hOsc z (hRight hz)).2.1
    have h₃ (z : ℝ) (hz : z ∈ J n) : ‖i z‖ ≤ (f a)⁻¹ := by
      have hz' : e ≤ z := ha.trans (hRight hz).1
      simpa only [i, max_eq_right hz', Complex.norm_real] using (hOsc z (hRight hz)).2.2
    have hLocal := wickVertexDyadic_relativeSpectralBlock E T B (hJ m) (hJ n) hg hi hG
      hδ hη (hPos a) (fun hg' v => hComB hg' v) hT h₁ h₂ h₃
      (P m u) (P n v) (hProj m u) (hProj n v)
    exact hLocal
  have hResult := wickVertexDyadic_relativeCut_of_band S₀ P T B Q F R
    (by exact (boundedAdj E hg).trans (congrArg E.bounded hG))
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hg)
    (wickVertexDyadic_event_multiplier E measurableSet_Icc hi)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hg)
    (fun j _ => wickVertexDyadic_event_multiplier E (hJ j) hi)
    hInv (fun v => (wickVertexDyadic_energyBin_resolution E hw he.le hMW v).1)
    hFull hBessel edge 3
    (fun j hj => by
      convert hRow j hj using 1
      rw [Finset.filter_congr_decidable])
    (fun j hj => by
      convert hCol j hj using 1
      rw [Finset.filter_congr_decidable])
    (show 0 ≤ C by dsimp [C]; positivity)
    (fun m hm n hn hmn u v => hZero m n hm hn hmn u v)
    (fun m hm n hn hmn u v => hBlock m n hm hn hmn u v) x y
  refine hResult.trans_eq ?_
  dsimp only [C, η]
  push_cast
  ring

end QG.Scalar.Fields
