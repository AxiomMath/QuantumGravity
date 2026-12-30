import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditive
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveWeights
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

/-! Removal of the spectator energy from the exponential shell weight. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private impulseActiveObservable impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private wickVertexDyadic_shellEnergy_bounded from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization

variable {H : Hilbert}

private def colourSpectatorExp (θ x : ℝ) : ℂ := (Real.exp (-θ * max 0 x) : ℝ)

private theorem colourSpectatorExp_borel {θ : ℝ} (hθ : 0 ≤ θ) :
    IsBoundedBorel (colourSpectatorExp θ) := by
  refine ⟨by unfold colourSpectatorExp; fun_prop, 1, fun x => ?_⟩
  simp only [colourSpectatorExp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (le_max_left _ _))

private theorem colour_active_add_exterior (ħ : ℝ) {V : Set Space3} (hV : MeasurableSet V)
    (m : ℕ) (k : Shell m) :
    (impulseActiveObservable ħ hV).value m k + (impulseActiveObservable ħ hV.compl).value m k =
      (freeTotal ħ k).1 := by
  rw [freeTotal_time]
  change (∑ i : Fin m, impulseActiveWeight ħ V (k i)) +
    (∑ i : Fin m, impulseActiveWeight ħ Vᶜ (k i)) = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : k i ∈ V <;> simp [impulseActiveWeight, hi]

private theorem colour_activeEnergy_value_nonneg {ħ : ℝ} (hħ : 0 ≤ ħ)
    {V : Set Space3} (hV : MeasurableSet V) (m : ℕ) (k : Shell m) :
    0 ≤ (impulseActiveObservable ħ hV).value m k := by
  change 0 ≤ ∑ i : Fin m, impulseActiveWeight ħ V (k i)
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun p _ => mul_nonneg hħ (norm_nonneg p)) _

private theorem colour_exp_active_clip (S : Sectors H) {ħ D θ : ℝ}
    (hħ : 0 ≤ ħ) (hθ : 0 ≤ θ) {V : Set Space3} (hV : MeasurableSet V) (v : H.E) :
    let P := (S.fock ħ).energy.P (Iic D)
    let G := (impulseActiveEnergy S ħ hV).bounded (closingColourExpSymbol D θ)
    let F := (S.fock ħ).energy.bounded (closingColourExpSymbol D θ)
    let L := (impulseActiveEnergy S ħ hV.compl).bounded (colourSpectatorExp θ)
    P (G v) = P (F (L v)) := by
  intro P G F L
  let E := impulseActiveObservable ħ hV
  let J := impulseActiveObservable ħ hV.compl
  let a := closingColourExpSymbol D θ
  let b := colourSpectatorExp θ
  have ha := closingColourExpSymbol_borel D hθ
  have hb := colourSpectatorExp_borel hθ
  apply S.ext
  intro m
  have hP (z : H.E) : ∀ᵐ k ∂volume, S.wave m (P z) k =
      if (freeTotal ħ k).1 ≤ D then S.wave m z k else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurable_fst measurableSet_Iic) m z
  filter_upwards [hP (G v), hP (F (L v)), E.spectral_bounded S ha m v,
    J.spectral_bounded S hb m v, wickVertexDyadic_shellEnergy_bounded S ħ ha m (L v)]
    with k hPG hPF hG hL hF
  change S.wave m (G v) k = a (E.value m k) • S.wave m v k at hG
  change S.wave m (L v) k = b (J.value m k) • S.wave m v k at hL
  change S.wave m (F (L v)) k = a (freeTotal ħ k).1 • S.wave m (L v) k at hF
  rw [hPG, hPF, hG, hF, hL, smul_smul]
  by_cases hk : (freeTotal ħ k).1 ≤ D
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hAdd := colour_active_add_exterior ħ hV m k
    have hJ : 0 ≤ J.value m k := colour_activeEnergy_value_nonneg hħ hV.compl m k
    have hE : E.value m k ≤ D := by dsimp only [E, J] at *; linarith
    change a (E.value m k) • S.wave m v k =
      (a (freeTotal ħ k).1 * b (J.value m k)) • S.wave m v k
    congr 1
    simp only [a, b, closingColourExpSymbol, colourSpectatorExp, min_eq_left hk,
      min_eq_left hE, max_eq_right hJ, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    change E.value m k + J.value m k = _ at hAdd
    rw [← hAdd]
    ring
  · simp [hk]

set_option maxHeartbeats 800000 in
/-- For an annulus inside the active region, the physical shell commutator
has the same coefficient with exponential weights of the active energy. -/
theorem colour_active_exp_shell {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (S : Sectors H)
    {r ℓ D wE wSq δ θ : ℝ} (hr : 0 < r) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D)
    (hwE : 0 < wE) (hwSq : 0 < wSq) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ i ∈ I, ∃ k ∈ i.region, k ∈ wickVertexPhysicalShell r ℓ)
    (cap : ℕ) (p : ℕ → ℝ) (U : Op H)
    (hU : ∀ x y, ⟪x, U y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ r ℓ I S cap p D x y)
    {B : Set ℝ} (hB : MeasurableSet B)
    (hAnn : wickVertexDyadic_annulus r ℓ ⊆ {k | ‖k‖ ∈ B}) :
    let T := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    let W := wickVertexDyadic_clippedCountWeight S c.hbar r ℓ D
    let G := (impulseActiveEnergy S c.hbar (hB.preimage continuous_norm.measurable)).bounded
      (closingColourExpSymbol D θ)
    (∀ x y, ‖⟪x, T y⟫_ℂ‖ ≤ δ * (‖W x‖ * ‖W y‖)) →
    ∀ x y, ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤
      (6 * δ * (Real.exp (2*θ*(2*wE)) - 1)) * (‖W x‖ * ‖W (G y)‖) := by
  intro T W G hForm x y
  let V : Set Space3 := {k | ‖k‖ ∈ B}
  let hV : MeasurableSet V := hB.preimage continuous_norm.measurable
  let E := (S.fock c.hbar).energy
  let P := E.P (Iic D)
  let F := E.bounded (closingColourExpSymbol D θ)
  let L := (impulseActiveEnergy S c.hbar hV.compl).bounded (colourSpectatorExp θ)
  have hPId (z : H.E) : P (P z) = P z := by
    have he := E.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at he
    exact DFunLike.congr_fun he.symm z
  have hWP (z : H.E) : W (P z) = W z := by
    simp only [W, wickVertexDyadic_clippedCountWeight, ContinuousLinearMap.comp_apply]
    exact congrArg _ (hPId z)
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
  have hPF (z : H.E) : P (F z) = F (P z) :=
    wickVertexDyadic_event_multiplier E measurableSet_Iic (closingColourExpSymbol_borel D hθ) z
  have hPG (z : H.E) : P (G z) = G (P z) := by
    have hh := wickVertexDyadic_energyShell_commute S c.hbar
      (impulseActiveObservable c.hbar hV) (closingColourExpSymbol_borel D hθ)
      (indBB (measurableSet_Iic (a := D))) z
    rw [boundedInd _ measurableSet_Iic] at hh
    exact hh.symm
  have hTL (z : H.E) : T (L z) = L (T z) := by
    have hComm : Commute T L :=
      bounded_commutes_of_events (impulseActiveEnergy S c.hbar hV.compl) T
        (fun A hA => colour_projectedShell_additive_event C c R ρ hr hℓ I hI S cap p D wE wSq U hU
          (impulseActiveWeight_measurable c.hbar hV.compl)
          (fun k hk => indicator_of_notMem (notMem_compl_iff.mpr (hAnn hk)) _)
          (fun k l hkl => by simp [impulseActiveWeight, V, hkl, indicator_apply]) hA)
        (colourSpectatorExp_borel hθ)
    exact DFunLike.congr_fun hComm.eq z
  have hRead (z : H.E) : P (G z) = P (F (L z)) := colour_exp_active_clip S c.quantum.le hθ hV z
  have hLeft : G (T y) = F (T (L y)) := by
    calc
      _ = P (G (T y)) := by rw [hPG, hPT']
      _ = F (T (L y)) := by rw [hRead, hPF, ← hTL, hPT']
  have hRight : T (G y) = T (F (L y)) := by
    rw [← hTP (G y), hRead, hTP]
  have hWeight : W (F (L y)) = W (G y) := by
    rw [← hWP (F (L y)), ← hRead, hWP]
  rw [hLeft, hRight, ← hWeight]
  exact rareReturn_closing_colour_exp_shell S c.quantum hr hℓ hD (mul_pos (by norm_num) hwE)
    T hδ hForm (wickVertexShellOrdered_transfer S c.hbar hwE hwSq
      (wickVertexDyadic_physicalSymmetry S (U + U.adjoint))).1 (U := D) hθ x (L y)

end QG.Scalar.Dynamics.Radiation
