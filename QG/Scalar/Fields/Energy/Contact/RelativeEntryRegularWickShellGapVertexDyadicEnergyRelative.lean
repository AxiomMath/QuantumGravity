import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffOscillation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffAssembly

/-! The exact relative energy commutator of one signed shell. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

private theorem wickVertexDyadic_energyBin_pair_range {w e D : ℝ} (hw : 0 ≤ w)
    {i j : ℕ} (h : i ≤ j+1 ∧ j ≤ i+1) :
    let a := max e (w * min (i : ℝ) j)
    let b := a + 2*w
    wickVertexDyadic_energyBin w e D i ⊆ Icc a b ∧
      wickVertexDyadic_energyBin w e D j ⊆ Icc a b := by
  intro a b
  have hi : (i : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast h.1
  have hj : (j : ℝ) ≤ (i : ℝ)+1 := by exact_mod_cast h.2
  have hW : w * min (i : ℝ) j ≤ a := le_max_right _ _
  have hI : (i : ℝ) + 1 ≤ min (i : ℝ) j + 2 := by
    rw [← min_add_add_right, le_min_iff]
    constructor <;> linarith
  have hJ : (j : ℝ) + 1 ≤ min (i : ℝ) j + 2 := by
    rw [← min_add_add_right, le_min_iff]
    constructor <;> linarith
  have hI' : w * ((i : ℝ)+1) ≤ b := by
    have h' := mul_le_mul_of_nonneg_left hI hw
    dsimp only [b]
    nlinarith only [h', hW]
  have hJ' : w * ((j : ℝ)+1) ≤ b := by
    have h' := mul_le_mul_of_nonneg_left hJ hw
    dsimp only [b]
    nlinarith only [h', hW]
  constructor
  · intro x hx
    refine ⟨max_le hx.1.1 ?_, hx.2.2.le.trans hI'⟩
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hw).trans hx.2.1
  · intro x hx
    refine ⟨max_le hx.1.1 ?_, hx.2.2.le.trans hJ'⟩
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hw).trans hx.2.1

private theorem wickVertexDyadic_energyRelative_localPrice {δ w e ℓ a b : ℝ}
    (hδ : 0 ≤ δ) (hw : 0 < w) (he : 0 < e) (hℓ : 0 < ℓ)
    (ha : e ≤ a) (hb : b = a+2*w) (q : ℕ) :
    (2*δ*((q : ℝ)*((b-a)/a)*(b/a)^q)) * ((ℓ/e)*b) ≤
      4 * δ * (q : ℝ) * w * (ℓ/e) * (1+2*w/e)^(q+1) := by
  have ha₀ : 0 < a := he.trans_le ha
  have hPos : 0 ≤ b/a := div_nonneg (by linarith [hb]) ha₀.le
  have hUpper : b/a ≤ 1+2*w/e := by
    rw [hb, add_div, div_self ha₀.ne']
    gcongr
  have hPrice : (2*δ*((q : ℝ)*((b-a)/a)*(b/a)^q)) * ((ℓ/e)*b) =
      4 * δ * (q : ℝ) * w * (ℓ/e) * (b/a)^(q+1) := by
    rw [pow_succ]
    field_simp
    rw [hb]
    ring
  rw [hPrice]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPos hUpper _) (by positivity)

set_option maxHeartbeats 850000 in
/-- On the physical energy spectrum, the one-shell relative commutator
retains the two energy-normalized annular weights. -/
theorem wickVertexDyadic_energyRelative_shell {H : Hilbert} (S : Sectors H)
    {ħ r ℓ D w : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D) (hw : 0 < w)
    (T : Op H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ x y : H.E, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖))
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) →
      ((S.fock ħ).energy.P s).comp (T.comp ((S.fock ħ).energy.P t)) = 0)
    {p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (q : ℕ) (hq : p ≤ (q : ℝ))
    (x y : H.E) :
    let e := ħ/(24*r*ℓ)
    let E := (S.fock ħ).energy
    let F := E.bounded (wickVertexDyadic_homogeneousCut p L)
    let X := wickVertexDyadic_energyWeight S ħ r ℓ
    ‖⟪x,F (T y) - T (F y)⟫_ℂ‖ ≤
      (12 * δ * (q : ℝ) * w * (ℓ/e) * (1+2*w/e)^(q+1)) *
        (‖X x‖ * ‖X (F y)‖) := by
  intro e E F X
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  let Q := E.P (Icc e D)
  let f (z : ℝ) : ℝ := min (|z|^p) L
  let g (z : ℝ) : ℂ := (f z : ℂ)
  let i (z : ℝ) : ℂ := ((f (max e z))⁻¹ : ℝ)
  let R := E.bounded i
  have hℓ₀ : 0 < ℓ := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hMono : MonotoneOn f (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change min (|a|^p) L ≤ min (|b|^p) L
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact min_le_min (Real.rpow_le_rpow ha hab hp) le_rfl
  have hPos (z : ℝ) (hz : 0 < z) : 0 < f z := by
    exact lt_min (Real.rpow_pos_of_pos (abs_pos.mpr hz.ne') _) hL
  have hf : Measurable f :=
    (((Real.continuous_rpow_const hp).comp continuous_abs).min continuous_const).measurable
  have hg : IsBoundedBorel g := by
    change IsBoundedBorel (wickVertexDyadic_homogeneousCut p L)
    simpa only [max_eq_right hL.le] using
      wickVertexDyadic_homogeneousCut_borel hp L
  have hi : IsBoundedBorel i := by
    refine ⟨Complex.continuous_ofReal.measurable.comp ((hf.comp (measurable_const.max measurable_id)).inv),
      (f e)⁻¹, fun z => ?_⟩
    have hP := hPos e he
    have hMono' : f e ≤ f (max e z) := hMono he.le (he.le.trans (le_max_left _ _)) (le_max_left _ _)
    change ‖(((f (max e z))⁻¹ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hP.le.trans hMono'))]
    exact inv_anti₀ hP hMono'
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
  let C : ℝ := 4 * δ * (q : ℝ) * w * (ℓ/e) * (1+2*w/e)^(q+1)
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hInv (v : H.E) : Q (R (F v)) = Q v := by
    apply wickVertexDyadic_event_inverse E measurableSet_Icc hg hi _ v
    intro z hz
    change (↑((f (max e z))⁻¹) : ℂ) * ↑(f z) = 1
    rw [max_eq_right hz.1, ← Complex.ofReal_mul, inv_mul_cancel₀ (hPos z (he.trans_le hz.1)).ne',
      Complex.ofReal_one]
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
    let η := (q : ℝ) * ((b-a)/a) * (b/a)^q
    have ha : e ≤ a := le_max_left _ _
    have ha₀ : 0 < a := he.trans_le ha
    have hab : a ≤ b := by dsimp [b]; linarith
    have hb₀ : 0 ≤ b := ha₀.le.trans hab
    have hη : 0 ≤ η := by unfold η; positivity
    obtain ⟨hLeft, hRight⟩ := wickVertexDyadic_energyBin_pair_range hw.le hmn
    have hfb : f b / f a - 1 ≤ η := by
      simpa only [f, abs_of_nonneg ha₀.le, abs_of_nonneg hb₀] using
        wickVertexDyadic_capRatio hp ha₀ hab hL q hq
    have hOsc (z : ℝ) (hz : z ∈ Icc a b) :=
      wickVertexDyadic_oscillation_bounds (fun _ hs₁ _ hs₂ h =>
        hMono (ha₀.le.trans hs₁.1) (ha₀.le.trans hs₂.1) h) hz (hPos a ha₀) hfb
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
      hδ hη (hPos a ha₀) (fun hg' v => hComB hg' v) hT h₁ h₂ h₃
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
    exact mul_le_mul_of_nonneg_right
      (wickVertexDyadic_energyRelative_localPrice hδ hw he hℓ₀ ha rfl q) (by positivity)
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
    (show 0 ≤ C by dsimp [C]; positivity)
    (fun m hm n hn hmn u v => hZero m n hm hn hmn u v)
    (fun m hm n hn hmn u v => hBlock m n hm hn hmn u v) x y
  refine hResult.trans_eq ?_
  dsimp [C]
  ring

end QG.Scalar.Fields
