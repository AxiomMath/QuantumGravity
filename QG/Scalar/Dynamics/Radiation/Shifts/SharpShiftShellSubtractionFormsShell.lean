import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive

/-! The capped-power estimate on the literal projected Wick shell. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields
open private impulseActiveObservable impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private active_total_cut_commute active_fixed_of_total
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsAdditive

set_option autoImplicit false

private theorem shell_compressed_active_form {H : Hilbert} (S : Sectors H) {ħ : ℝ}
    (hħ : 0 ≤ ħ) {V : Set Space3} (hV : MeasurableSet V) (T : Op H) (D : ℝ)
    (hQ : let Q := (S.fock ħ).energy.P (Iic D); Q * T * Q = T) (x y : H.E) :
    let X := (impulseActiveEnergy S ħ hV).P (Icc 0 D)
    ⟪x,T y⟫_ℂ = ⟪X x,T (X y)⟫_ℂ := by
  intro X
  let E := (S.fock ħ).energy
  let Q := E.P (Iic D)
  have hXQ (z : H.E) : X (Q z) = Q z := active_fixed_of_total S hħ hV D z
  have hQX (z : H.E) : Q (X z) = Q z :=
    (DFunLike.congr_fun (active_total_cut_commute S ħ hV measurableSet_Icc
      (measurableSet_Iic (a := D))).eq.symm z).trans (hXQ z)
  have hRead (a b : H.E) : ⟪a,T b⟫_ℂ = ⟪Q a,T (Q b)⟫_ℂ := by
    have heq : Q (T (Q b)) = T b := DFunLike.congr_fun hQ b
    rw [← heq, ← Q.adjoint_inner_left, (E.symm _ measurableSet_Iic).adjoint_eq]
  rw [hRead (X x) (X y), hQX, hQX]
  exact hRead x y

private theorem projected_shell_total_support {H : Hilbert} (S : Sectors H) (ħ r ℓ D : ℝ)
    (T : Op H) (δ : ℝ)
    (hForm : ∀ x y, ‖⟪x,T y⟫_ℂ‖ ≤ δ *
      (‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D x‖ *
        ‖wickVertexDyadic_clippedCountWeight S ħ r ℓ D y‖)) :
    let Q := (S.fock ħ).energy.P (Iic D)
    Q * T * Q = T := by
  intro Q
  let E := (S.fock ħ).energy
  let B := wickVertexDyadic_clippedCountWeight S ħ r ℓ D
  have hId (z : H.E) : Q (Q z) = Q z := by
    have h := E.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact DFunLike.congr_fun h.symm z
  have hB (v : H.E) : B (Q v) = B v := by
    simp only [B, wickVertexDyadic_clippedCountWeight, ContinuousLinearMap.comp_apply]
    exact congrArg _ (hId v)
  have hRead := wickVertexDyadic_support_of_form T B Q hB hForm
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,Q (T (Q v))⟫_ℂ = ⟪u,T v⟫_ℂ
  rw [← Q.adjoint_inner_left, (E.symm _ measurableSet_Iic).adjoint_eq]
  exact (hRead u v).symm

set_option maxHeartbeats 850000 in
/-- For the physical shell with both averages, a capped outside-energy
power costs the true shell width and two normalized active half-counts.
The bound is independent of the cap and of the total-energy window. -/
theorem shell_subtraction_power_wick_shell {H : Hilbert} (S : Sectors H)
    {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    {r ℓ D wE wSq δ : ℝ} (hr : 0 < r) (hℓ : 1 ≤ ℓ)
    (hwE : 0 < wE) (hwSq : 0 < wSq) (hSmall : 8*wE ≤ 1) (hδ : 0 ≤ δ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ i ∈ I, ∃ k ∈ i.region, k ∈ wickVertexPhysicalShell r ℓ)
    (cap : ℕ) (p : ℕ → ℝ) (U : Op H)
    (hU : ∀ x y, ⟪x, U y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ I S cap p D x y)
    {V : Set Space3} (hV : MeasurableSet V)
    (hRadial : ∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ V ↔ l ∈ V))
    (hAnn : wickVertexDyadic_annulus r ℓ ⊆ V)
    (b : ℝ) (m : ℕ) (x y : H.E) :
    let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    let B := wickVertexDyadic_clippedCountWeight S c.hbar r ℓ D
    let X := colourActiveWeight S c.hbar r ℓ hV
    let W := (impulseActiveEnergy S c.hbar hV).bounded (shellSubtractionWeight b m)
    (∀ v z, ‖⟪v,T z⟫_ℂ‖ ≤ δ * (‖B v‖ * ‖B z‖)) →
    ‖⟪x,W (T y) - T (W y)⟫_ℂ‖ ≤
      (12 * δ * (m : ℝ) * (4*wE) * (ℓ / (c.hbar/(24*r*ℓ))) * 2^(m+1)) *
        (‖X x‖ * ‖X (W y)‖) := by
  intro T B X W hForm
  let E := (S.fock c.hbar).energy
  let F := impulseActiveEnergy S c.hbar hV
  let L := impulseActiveObservable c.hbar hV
  let Q := E.P (Iic D)
  let e := c.hbar/(24*r*ℓ)
  let A := ℓ/e
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have he : 0 < e := by dsimp [e]; positivity [c.quantum]
  have hA : 0 ≤ A := div_nonneg hℓ₀.le he.le
  have hQ := projected_shell_total_support S c.hbar r ℓ D T δ hForm
  have hX {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
      X (F.bounded g v) = F.bounded g (X v) :=
    DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S
      (wickVertexDyadic_countAndCharge r ℓ L) L (wickVertexDyadic_overlapSymbol_borel _) hg).eq v
  have hQF {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
      Q (F.bounded g v) = F.bounded g (Q v) := by
    have h := wickVertexDyadic_energyShell_commute S c.hbar L hg
      (indBB (measurableSet_Iic (a := D))) v
    rw [boundedInd _ measurableSet_Iic] at h
    exact h.symm
  have hB {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
      B (F.bounded g v) = F.bounded g (B v) := by
    let K := relativeEntry_countBandNumber (wickVertexDyadic_annulus r ℓ)
      (wickVertexDyadic_annulus_measurable _ _)
    let f := wickVertexDyadic_annularWeightSymbol (D/e)
    change (K.spectral S).bounded f (Q (F.bounded g v)) =
      F.bounded g ((K.spectral S).bounded f (Q v))
    rw [hQF hg]
    exact DFunLike.congr_fun (wickVertexDyadic_shellMultipliers_commute S K L
      (wickVertexDyadic_annularWeightSymbol_borel _) hg).eq (Q v)
  have hHalf {s : Set ℝ} (hs : MeasurableSet s) {z : ℝ} (hz : 0 ≤ z)
      (hsz : s ⊆ Iic z) (v : H.E) (hv : F.P s v = v) :
      ‖B v‖ ≤ Real.sqrt (A*(1+z)) * ‖X v‖ := by
    have hXQ : X (Q v) = Q (X v) := by
      have h := wickVertexDyadic_energyShell_commute S c.hbar
        (wickVertexDyadic_countAndCharge r ℓ L) (wickVertexDyadic_overlapSymbol_borel (e/ℓ))
        (indBB (measurableSet_Iic (a := D))) v
      rwa [boundedInd _ measurableSet_Iic] at h
    have hQX : F.P s (X (Q v)) = X (Q v) := by
      have hS : F.P s (X v) = X v := by
        rw [← boundedInd F hs, ← hX (indBB hs), boundedInd F hs, hv]
      rw [hXQ]
      exact (DFunLike.congr_fun (active_total_cut_commute S c.hbar hV hs measurableSet_Iic).eq
        (X v)).trans (congrArg Q hS)
    let g := closingColourHalfEnergySymbol D
    have hg : IsBoundedBorel g := closingColourHalfEnergySymbol_borel D
    have hNorm := wickVertexDyadic_norm_on_event F hs hg (Real.sqrt_nonneg z)
      (fun k hk => show ‖g k‖ ≤ Real.sqrt z by
        change ‖closingColourHalfEnergySymbol D k‖ ≤ _
        rw [closingColourHalfEnergySymbol, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (max_le hz ((min_le_left _ _).trans (hsz hk)))) hQX
    have hQNorm : ‖X (Q v)‖ ≤ ‖X v‖ := by
      rw [hXQ]
      exact (fromSpectral E).toEvents.contract measurableSet_Iic _
    rw [show B v = (Real.sqrt A : ℂ) • X (Q (F.bounded g v)) from
      colour_activeWeight_factor S c.quantum hr hℓ hV hAnn v,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hQF hg, hX hg]
    have hPrice : Real.sqrt A * Real.sqrt z ≤ Real.sqrt (A*(1+z)) := by
      rw [← Real.sqrt_mul hA]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hA)
    calc
      _ ≤ Real.sqrt A * (Real.sqrt z * ‖X (Q v)‖) :=
        mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)
      _ = (Real.sqrt A * Real.sqrt z) * ‖X (Q v)‖ := by ring
      _ ≤ _ := mul_le_mul hPrice hQNorm (norm_nonneg _) (Real.sqrt_nonneg _)
  have hSpec {s : Set ℝ} (hs : MeasurableSet s) :
    Commute T ((impulseActiveEnergy S c.hbar hV.compl).P s) :=
      colour_projectedShell_additive_event C c R ρ hr hℓ I hI S cap p D wE wSq U hU
        (impulseActiveWeight_measurable c.hbar hV.compl)
        (fun k hk => indicator_of_notMem (notMem_compl_iff.mpr (hAnn hk)) _)
        (fun k l hkl => by
          simp only [impulseActiveWeight, indicator_apply, mem_compl_iff, hRadial k l hkl, hkl]) hs
  have hTotal {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hSep : ∀ x ∈ s, ∀ y ∈ t, 2*wE ≤ |x-y|) : (E.P s).comp (T.comp (E.P t)) = 0 :=
    (wickVertexShellOrdered_transfer S c.hbar hwE hwSq
      (wickVertexDyadic_physicalSymmetry S (U + U.adjoint))).1 hs ht hSep
  have hTransfer {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hSep : ∀ x ∈ s, ∀ y ∈ t, 4*wE ≤ |x-y|) :
      (F.P s).comp (T.comp (F.P t)) = 0 :=
    shell_subtraction_active_transfer S c.quantum.le hV T (u := 2*wE) (by positivity)
      hQ hSpec hTotal hs ht (by simpa only [← mul_assoc, show (2:ℝ)*2 = 4 by norm_num] using hSep)
  exact shell_subtraction_power_band F T B X (by positivity : 0 < 4*wE)
    (by linarith only [hSmall]) hδ hA hForm
    (shell_compressed_active_form S c.quantum.le hV T D hQ) hTransfer hB hX hHalf b m x y

end QG.Scalar.Dynamics.Radiation
