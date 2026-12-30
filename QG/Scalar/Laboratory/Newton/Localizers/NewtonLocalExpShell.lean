import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy

/-! The relative commutator of a physical shell with the clipped exponential. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private wickVertexDyadic_energyBin_pair_range from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative

set_option autoImplicit false

private theorem exp_sub_one_le_mul_exp (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_nonneg t)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private theorem clipped_exponential_oscillation {d σ w a : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 ≤ a) :
    let clip (z : ℝ) := min (max 0 z) (4*d)
    let b := a+2*w
    let κ := Real.exp (min (σ * clip a) (σ * clip b))
    let η := if 4*d ≤ a then 0 else 2*w*Real.exp (2*w)
    ∀ z ∈ Icc a b,
      ‖newtonColourWeight d σ z - (κ : ℂ)‖ ≤ κ * η ∧
      ‖(κ : ℂ) * newtonColourWeight d (-σ) z - 1‖ ≤ η ∧
      ‖newtonColourWeight d (-σ) z‖ ≤ κ⁻¹ := by
  intro clip b κ η z hz
  let t (u : ℝ) := σ * clip u
  let p := min (t a) (t b)
  let q := max (t a) (t b)
  have hMono : Monotone clip := fun _ _ h => min_le_min (max_le_max le_rfl h) le_rfl
  have hSigned : Monotone t ∨ Antitone t := by
    rcases hσ with hs | hs
    · exact Or.inl (by simpa only [t, hs, one_mul] using hMono)
    · right
      intro u v huv
      simpa only [t, hs, neg_one_mul, neg_le_neg_iff] using hMono huv
  have hIn : t z ∈ Icc p q := by
    rcases hSigned with ht | ht
    · exact ⟨(min_le_left _ _).trans (ht hz.1), (ht hz.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ht hz.2), (ht hz.1).trans (le_max_left _ _)⟩
  have hab := hz.1.trans hz.2
  have hGap : q-p = clip b - clip a := by
    have h := hMono hab
    rcases hσ with hs | hs
    · simp only [q, p, t, hs, one_mul, max_eq_right h, min_eq_left h]
    · simp only [q, p, t, hs, neg_one_mul, max_eq_left (neg_le_neg h), min_eq_right (neg_le_neg h)]
      ring
  have hRatio : Real.exp q / Real.exp p - 1 ≤ η := by
    rw [← Real.exp_sub, hGap]
    by_cases hFlat : 4*d ≤ a
    · have hClip (u : ℝ) (hu : a ≤ u) : clip u = 4*d :=
        min_eq_right ((hFlat.trans hu).trans (le_max_right _ _))
      simp only [η, ite_eq_left hFlat, hClip b hab, hClip a le_rfl, sub_self, Real.exp_zero, le_refl]
    · have hClipA : clip a = a := by
        dsimp [clip]
        rw [max_eq_right ha, min_eq_left (le_of_lt (lt_of_not_ge hFlat))]
      have hClipB : clip b ≤ b := by
        dsimp [clip]
        rw [max_eq_right (ha.trans hab)]
        exact min_le_left _ _
      have hDiff : clip b - clip a ≤ 2*w := by
        rw [hClipA]
        dsimp [b] at hClipB
        linarith only [hClipB]
      exact (sub_le_sub_right (Real.exp_le_exp.mpr hDiff) 1).trans
        (by simpa only [η, ite_eq_right hFlat] using exp_sub_one_le_mul_exp (2*w))
  have hOsc := wickVertexDyadic_oscillation_bounds (f := Real.exp)
    (fun _ _ _ _ h => Real.exp_le_exp.mpr h) hIn (Real.exp_pos _) hRatio
  simpa only [newtonColourWeight, t, neg_mul, Real.exp_neg, Complex.norm_real] using hOsc

set_option maxHeartbeats 1250000 in
/-- The degree-three shell sum preserves the two energy-normalized annular
weights in the commutator with the physical clipped exponential. -/
theorem newton_local_exp_shell {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D w : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D) (hw : 0 < w)
    (T : Op H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x y : H.E, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖))
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) →
      ((S.fock ħ).energy.P s).comp (T.comp ((S.fock ħ).energy.P t)) = 0)
    {d σ : ℝ} (hd : 0 < d) (hw' : w ≤ d) (hσ : σ = 1 ∨ σ = -1) (x y : H.E) :
    let e := ħ/(24*r*ℓ)
    let E := (S.fock ħ).energy
    let F := E.bounded (newtonColourWeight d σ)
    let X := wickVertexDyadic_energyWeight S ħ r ℓ
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤
      (72 * δ * w * Real.exp (2*w) * (ℓ/e) * d) * (‖X x‖ * ‖X (F y)‖) := by
  intro e E F X
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  let Q := E.P (Icc e D)
  let g := newtonColourWeight d σ
  let i := newtonColourWeight d (-σ)
  let R := E.bounded i
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by dsimp [e]; positivity
  have hg : IsBoundedBorel g := colour_weight_bb hd σ
  have hi : IsBoundedBorel i := colour_weight_bb hd (-σ)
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
  have hComX {g' : ℝ → ℂ} (hg' : IsBoundedBorel g') (v : H.E) :
      X (E.bounded g' v) = E.bounded g' (X v) :=
    wickVertexDyadic_energyShell_commute S ħ _ (wickVertexDyadic_overlapSymbol_borel _) hg' v
  obtain ⟨M, hM⟩ := exists_nat_gt (D/w)
  have hMW : D < w*M := by
    have h := (div_lt_iff₀ hw).mp hM
    simpa only [mul_comm] using h
  let S₀ := Finset.range M
  let J (j : ℕ) := wickVertexDyadic_energyBin w e D j
  let P (j : ℕ) := E.P (J j)
  let edge (m n : ℕ) := m ≤ n+1 ∧ n ≤ m+1
  let C : ℝ := 24 * δ * w * Real.exp (2*w) * (ℓ/e) * d
  have hC : 0 ≤ C := by unfold C; positivity
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hInv (v : H.E) : Q (R (F v)) = Q v := by
    apply wickVertexDyadic_event_inverse E measurableSet_Icc hg hi _ v
    intro z _
    simp only [i, g, newtonColourWeight, neg_mul, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hBessel (v : H.E) : ∑ j ∈ S₀, ‖X (P j v)‖^2 ≤ ‖X v‖^2 := by
    have hXP (j : ℕ) : X (P j v) = P j (X v) := by
      unfold P
      rw [← boundedInd E (hJ j)]
      exact hComX (indBB (hJ j)) _
    simp only [hXP]
    have hSum := (wickVertexDyadic_energyBin_resolution E hw he.le hMW (X v)).2
    change (∑ j ∈ Finset.range M, ‖E.P (wickVertexDyadic_energyBin w e D j) (X v)‖ ^ 2) ≤ _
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
        C * (‖X (P m u)‖ * ‖X (P n v)‖) := by
    let a := max e (w * min (m : ℝ) n)
    let b := a+2*w
    let clip (z : ℝ) := min (max 0 z) (4*d)
    let κ := Real.exp (min (σ * clip a) (σ * clip b))
    let η := if 4*d ≤ a then 0 else 2*w*Real.exp (2*w)
    have ha : 0 < a := he.trans_le (le_max_left _ _)
    have hb₀ : 0 ≤ b := by unfold b; positivity
    have hη : 0 ≤ η := by unfold η; split <;> positivity
    obtain ⟨hLeft, hRight⟩ := wickVertexDyadic_energyBin_pair_range hw.le hmn
    have hOsc := clipped_exponential_oscillation (d := d) (w := w) hσ ha.le
    have hProj (j : ℕ) (v : H.E) : E.P (J j) (P j v) = P j v := by
      have heq := E.inter (J j) (J j) (hJ j) (hJ j)
      rw [inter_self] at heq
      exact (DFunLike.congr_fun heq v).symm
    have hLocal := wickVertexDyadic_relativeSpectralBlock E T B (hJ m) (hJ n) hg hi hG (a := κ)
      hδ hη (Real.exp_pos _) (fun hg' v => hComB hg' v) hT
      (fun z hz => (hOsc z (hLeft hz)).1)
      (fun z hz => (hOsc z (hRight hz)).2.1)
      (fun z hz => (hOsc z (hRight hz)).2.2)
      (P m u) (P n v) (hProj m u) (hProj n v)
    have hm := wickVertexDyadic_energyWeight_on_event S (D := D) hħ hr hℓ hb₀ (hJ m)
      (fun _ hz => (hLeft hz).2) (hProj m u)
    have hn := wickVertexDyadic_energyWeight_on_event S (D := D) hħ hr hℓ hb₀ (hJ n)
      (fun _ hz => (hRight hz).2) (hProj n v)
    change ‖B (P m u)‖ ≤ Real.sqrt ((ℓ/e)*b) * ‖X (P m u)‖ at hm
    change ‖B (P n v)‖ ≤ Real.sqrt ((ℓ/e)*b) * ‖X (P n v)‖ at hn
    have hProd := mul_le_mul hm hn (norm_nonneg _) (by positivity)
    refine hLocal.trans ((mul_le_mul_of_nonneg_left hProd (by positivity)).trans ?_)
    rw [show (Real.sqrt (ℓ/e*b) * ‖X (P m u)‖) * (Real.sqrt (ℓ/e*b) * ‖X (P n v)‖) =
      (Real.sqrt (ℓ/e*b))^2 * (‖X (P m u)‖ * ‖X (P n v)‖) by ring,
      Real.sq_sqrt (by positivity), ← mul_assoc]
    have hPrice : (2*δ*η) * ((ℓ/e)*b) ≤ C := by
      by_cases hFlat : 4*d ≤ a
      · simpa only [η, ite_eq_left hFlat, mul_zero, zero_mul] using hC
      · have hb : b ≤ 6*d := by
          unfold b
          linarith only [lt_of_not_ge hFlat, hw']
        rw [show η = 2*w*Real.exp (2*w) by simp only [η, ite_eq_right hFlat]]
        calc
          _ ≤ (2*δ*(2*w*Real.exp (2*w))) * ((ℓ/e)*(6*d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
          _ = C := by unfold C; ring
    exact mul_le_mul_of_nonneg_right hPrice (by positivity)
  have hResult := wickVertexDyadic_relativeCut_of_band S₀ P T X Q F R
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
    hC
    (fun m hm n hn hmn u v => hZero m n hm hn hmn u v)
    (fun m hm n hn hmn u v => hBlock m n hm hn hmn u v) x y
  refine hResult.trans_eq ?_
  dsimp [C]
  ring

end QG.Scalar.Laboratory
