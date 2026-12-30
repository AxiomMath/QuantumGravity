import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare

/-! Exponential shell bounds for the square below momentum two. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Dynamics.Radiation
open private colourSpectatorExp colourSpectatorExp_borel
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private wickVertexDyadic_energyBin_pair_range
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative
open private wickVertexDyadic_observable_event_comp
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false

variable {H : Hilbert}

set_option maxHeartbeats 950000 in
private theorem square_spectral_exp_shell (E : Spectrum H)
    {D w δ θ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (T B : Op H)
    (hSupport : ∀ z, B (E.P (Icc 0 D) z) = B z)
    (hComB : ∀ {g : ℝ → ℂ}, IsBoundedBorel g →
      ∀ v : H.E, B (E.bounded g v) = E.bounded g (B v))
    (hT : ∀ x y : H.E, ‖⟪x, T y⟫_ℂ‖ ≤ δ * (‖B x‖ * ‖B y‖))
    (hTransfer : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, w ≤ |x-y|) → (E.P s).comp (T.comp (E.P t)) = 0)
    (x y : H.E) :
    let F := E.bounded (closingColourExpSymbol D θ)
    ‖⟪x, F (T y) - T (F y)⟫_ℂ‖ ≤
      (6 * δ * (Real.exp (2*θ*w) - 1)) * (‖B x‖ * ‖B (F y)‖) := by
  intro F
  let e : ℝ := 0
  let U := D
  let Q := E.P (Icc e D)
  let f (z : ℝ) := Real.exp (θ * min z U)
  let g (z : ℝ) : ℂ := (f z : ℂ)
  let i (z : ℝ) : ℂ := ((f (max e z))⁻¹ : ℝ)
  let R := E.bounded i
  let η := Real.exp (2*θ*w) - 1
  let C := 2*δ*η
  have hη : 0 ≤ η := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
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
  have hFull := wickVertexDyadic_support_of_form T B Q hSupport hT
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
    have hSum := (wickVertexDyadic_energyBin_resolution E hw (show 0 ≤ e from le_rfl) hMW (B v)).2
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
    hInv (fun v => (wickVertexDyadic_energyBin_resolution E hw (show 0 ≤ e from le_rfl) hMW v).1)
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
  dsimp only [C, η]
  push_cast
  ring

private def squareExteriorLeg (ħ : ℝ) (k : Space3) : ℝ :=
  (ħ * ‖k‖)^2 - clippedSquareLeg ħ k

private theorem squareExteriorLeg_measurable (ħ : ℝ) : Measurable (squareExteriorLeg ħ) :=
  ((measurable_const.mul measurable_norm).pow_const 2).sub (clippedSquareLeg_measurable ħ)

private def squareExterior (ħ : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable _ (squareExteriorLeg_measurable ħ)

private theorem squareExterior_nonneg (ħ : ℝ) {n : ℕ} (k : Shell n) :
    0 ≤ (squareExterior ħ).value n k := by
  change 0 ≤ ∑ i, squareExteriorLeg ħ (k i)
  refine Finset.sum_nonneg fun i _ => ?_
  unfold squareExteriorLeg clippedSquareLeg
  split
  · simp
  · simpa only [sub_zero] using sq_nonneg (ħ * ‖k i‖)

private theorem clipped_add_exterior (ħ : ℝ) {n : ℕ} (k : Shell n) :
    (clippedSquare ħ).value n k + (squareExterior ħ).value n k =
      (relativeEntry_countSquareEnergy ħ).value n k := by
  change (∑ i, clippedSquareLeg ħ (k i)) + (∑ i, squareExteriorLeg ħ (k i)) =
    ∑ i, (ħ * ‖k i‖)^2
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_sub_cancel _ _

private theorem total_square_mem {ħ D : ℝ} (hħ : 0 ≤ ħ) (hD : 0 ≤ D) {n : ℕ} (k : Shell n)
    (hCap : (freeTotal ħ k).1 ≤ D) :
    (relativeEntry_countSquareEnergy ħ).value n k ∈ Icc 0 (D^2) := by
  rw [freeTotal_time] at hCap
  change (0 ≤ ∑ i, (ħ * ‖k i‖)^2) ∧ (∑ i, (ħ * ‖k i‖)^2) ≤ D^2
  have hNonneg (i : Fin n) : 0 ≤ ħ * ‖k i‖ := mul_nonneg hħ (norm_nonneg _)
  exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hNonneg i).trans
      ((sq_le_sq₀ (Finset.sum_nonneg fun i _ => hNonneg i) hD).mpr hCap)⟩

private theorem square_total_window (S : Sectors H) {ħ D : ℝ} (hħ : 0 ≤ ħ) (hD : 0 ≤ D)
    (v : H.E) :
    let P := (S.fock ħ).energy.P (Iic D)
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    Sq.P (Icc 0 (D^2)) (P v) = P v := by
  intro P Sq
  apply S.ext
  intro n
  filter_upwards [(relativeEntry_countSquareEnergy ħ).spectral_event S (Icc 0 (D^2))
    measurableSet_Icc n (P v), (ShellObservable.charge ħ).spectral_event S
    (Prod.fst ⁻¹' Iic D) (measurable_fst measurableSet_Iic) n v] with k hSq hP
  change S.wave n (P v) k = (if (freeTotal ħ k).1 ≤ D then S.wave n v k else 0) at hP
  rw [hSq, hP]
  by_cases hk : (freeTotal ħ k).1 ≤ D
  · simp only [ite_eq_left hk, ite_eq_left (total_square_mem hħ hD k hk)]
  · simp [hk]

private theorem square_exp_active_clip (S : Sectors H) {ħ D θ : ℝ}
    (hħ : 0 ≤ ħ) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (v : H.E) :
    let P := (S.fock ħ).energy.P (Iic D)
    let G := (clippedSquareSpectrum S ħ).bounded (closingColourExpSymbol (2*ħ*D) θ)
    let F := ((relativeEntry_countSquareEnergy ħ).spectral S).bounded (closingColourExpSymbol (D^2) θ)
    let L := ((squareExterior ħ).spectral S).bounded (colourSpectatorExp θ)
    P (G v) = P (F (L v)) := by
  intro P G F L
  let A := clippedSquare ħ
  let J := squareExterior ħ
  let Sq := relativeEntry_countSquareEnergy ħ
  let g := closingColourExpSymbol (2*ħ*D) θ
  let f := closingColourExpSymbol (D^2) θ
  let b := colourSpectatorExp θ
  apply S.ext
  intro n
  have hP (z : H.E) : ∀ᵐ k ∂volume, S.wave n (P z) k =
      if (freeTotal ħ k).1 ≤ D then S.wave n z k else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) n z
  filter_upwards [hP (G v), hP (F (L v)),
    A.spectral_bounded S (closingColourExpSymbol_borel (2*ħ*D) hθ) n v,
    J.spectral_bounded S (colourSpectatorExp_borel hθ) n v,
    Sq.spectral_bounded S (closingColourExpSymbol_borel (D^2) hθ) n (L v)]
    with k hPG hPF hG hL hF
  change S.wave n (G v) k = g (A.value n k) • S.wave n v k at hG
  change S.wave n (L v) k = b (J.value n k) • S.wave n v k at hL
  change S.wave n (F (L v)) k = f (Sq.value n k) • S.wave n (L v) k at hF
  rw [hPG, hPF, hG, hF, hL, smul_smul]
  by_cases hk : (freeTotal ħ k).1 ≤ D
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hA : A.value n k ≤ 2*ħ*D := (clippedSquare_le hħ k).trans
      (mul_le_mul_of_nonneg_left hk (by positivity))
    have hSq : Sq.value n k ≤ D^2 := (total_square_mem hħ hD k hk).2
    have hJ : 0 ≤ J.value n k := squareExterior_nonneg ħ k
    congr 1
    simp only [g, f, b, closingColourExpSymbol, colourSpectatorExp, min_eq_left hA,
      min_eq_left hSq, max_eq_right hJ, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    have hAdd : A.value n k + J.value n k = Sq.value n k := clipped_add_exterior ħ k
    rw [← hAdd]
    ring
  · simp [hk]

set_option maxHeartbeats 950000 in
/-- On a shell whose active annulus lies below momentum two, the clipped
square exponential costs the square transfer width and both annular half-counts. -/
theorem clipped_square_exp_shell {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (S : Sectors H)
    {r ℓ D wE wSq δ θ : ℝ} (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D)
    (hwE : 0 < wE) (hwSq : 0 < wSq) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ i ∈ I, ∃ k ∈ i.region, k ∈ wickVertexPhysicalShell r ℓ)
    (cap : ℕ) (p : ℕ → ℝ) (U : Op H)
    (hU : ∀ x y, ⟪x, U y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ I S cap p D x y)
    (hann : wickVertexDyadic_annulus r ℓ ⊆ {k | ‖k‖ ≤ 2}) :
    let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    let W := wickVertexDyadic_clippedCountWeight S c.hbar r ℓ D
    let G := (clippedSquareSpectrum S c.hbar).bounded (closingColourExpSymbol (2*c.hbar*D) θ)
    (∀ x y, ‖⟪x, T y⟫_ℂ‖ ≤ δ * (‖W x‖ * ‖W y‖)) →
    ∀ x y, ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤
      (6 * δ * (Real.exp (2*θ*(2*wSq)) - 1)) * (‖W x‖ * ‖W (G y)‖) := by
  intro T W G hForm x y
  let E := (S.fock c.hbar).energy
  let P := E.P (Iic D)
  let A := clippedSquare c.hbar
  let B := relativeEntry_countSquareEnergy c.hbar
  let Sq := B.spectral S
  let Q := Sq.P (Icc 0 (D^2))
  let F := Sq.bounded (closingColourExpSymbol (D^2) θ)
  let L := ((squareExterior c.hbar).spectral S).bounded (colourSpectatorExp θ)
  have hPId (z : H.E) : P (P z) = P z := by
    have he := E.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at he
    exact DFunLike.congr_fun he.symm z
  have hWP (z : H.E) : W (P z) = W z := by
    simp only [W, wickVertexDyadic_clippedCountWeight, ContinuousLinearMap.comp_apply]
    exact congrArg _ (hPId z)
  have hWQ (z : H.E) : W (Q z) = W z := by
    have hPQ : P (Q z) = Q (P z) :=
      DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
        B (measurableSet_Iic.preimage measurable_fst) measurableSet_Icc) z
    simp only [W, wickVertexDyadic_clippedCountWeight, ContinuousLinearMap.comp_apply]
    exact congrArg _ (hPQ.trans (square_total_window S c.quantum.le hD z))
  have hWF {g : ℝ → ℂ} (hg : IsBoundedBorel g) (z : H.E) :
      W (Sq.bounded g z) = Sq.bounded g (W z) := by
    let K := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    let f := wickVertexDyadic_annularWeightSymbol (D/(c.hbar/(24*r*ℓ)))
    have hPCom : P (Sq.bounded g z) = Sq.bounded g (P z) := by
      have h := wickVertexDyadic_energyShell_commute S c.hbar B hg
        (indBB (measurableSet_Iic (a := D))) z
      rw [boundedInd _ measurableSet_Iic] at h
      exact h.symm
    change (K.spectral S).bounded f (P (Sq.bounded g z)) =
      Sq.bounded g ((K.spectral S).bounded f (P z))
    rw [hPCom]
    exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S K B
      (wickVertexDyadic_annularWeightSymbol_borel _) hg).eq (P z)
  have hFormP := wickVertexDyadic_support_of_form T W P hWP hForm
  have hPT (z : H.E) : P (T (P z)) = T z := by
    apply ext_inner_left ℂ
    intro u
    rw [← ContinuousLinearMap.adjoint_inner_left P (T (P z)) u,
      show P.adjoint = P from E.symm _ measurableSet_Iic]
    exact (hFormP u z).symm
  have hTP (z : H.E) : T (P z) = T z := by
    calc
      _ = P (T (P (P z))) := (hPT (P z)).symm
      _ = T z := by rw [hPId, hPT]
  have hPT' (z : H.E) : P (T z) = T z :=
    (congrArg P (hTP z).symm).trans (hPT z)
  have hPF (z : H.E) : P (F z) = F (P z) := by
    have h := wickVertexDyadic_energyShell_commute S c.hbar B
      (closingColourExpSymbol_borel (D^2) hθ) (indBB (measurableSet_Iic (a := D))) z
    rw [boundedInd _ measurableSet_Iic] at h
    exact h.symm
  have hPG (z : H.E) : P (G z) = G (P z) := by
    have h := wickVertexDyadic_energyShell_commute S c.hbar A
      (closingColourExpSymbol_borel (2*c.hbar*D) hθ) (indBB (measurableSet_Iic (a := D))) z
    rw [boundedInd _ measurableSet_Iic] at h
    exact h.symm
  have hTL (z : H.E) : T (L z) = L (T z) := by
    have hComm : Commute T L :=
      bounded_commutes_of_events ((squareExterior c.hbar).spectral S) T
        (fun V hV => colour_projectedShell_additive_event C c R ρ hr hℓ I hI S cap p D wE wSq U hU
          (squareExteriorLeg_measurable c.hbar)
          (fun k hk => by
            have hLow : ‖k‖ ≤ 2 := hann hk
            simp [squareExteriorLeg, clippedSquareLeg, hLow])
          (fun k l hkl => by simp [squareExteriorLeg, clippedSquareLeg, hkl]) hV)
        (colourSpectatorExp_borel hθ)
    exact DFunLike.congr_fun hComm.eq z
  have hRead (z : H.E) : P (G z) = P (F (L z)) := square_exp_active_clip S c.quantum.le hD hθ z
  have hLeft : G (T y) = F (T (L y)) := by
    calc
      _ = P (G (T y)) := by rw [hPG, hPT']
      _ = F (T (L y)) := by rw [hRead, hPF, ← hTL, hPT']
  have hRight : T (G y) = T (F (L y)) := by
    rw [← hTP (G y), hRead, hTP]
  have hWeight : W (F (L y)) = W (G y) := by
    rw [← hWP (F (L y)), ← hRead, hWP]
  rw [hLeft, hRight, ← hWeight]
  exact square_spectral_exp_shell Sq (mul_pos (by norm_num) hwSq) hδ hθ T W hWQ hWF hForm
    (wickVertexShellOrdered_transfer S c.hbar hwE hwSq
      (wickVertexDyadic_physicalSymmetry S (U + U.adjoint))).2 x (L y)

end QG.Scalar.Fields
