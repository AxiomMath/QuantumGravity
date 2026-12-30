import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBoseLocalization
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilatedExterior
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowKineticRead

/-! The exterior read of the literal final window on the coherent physical Bose menu. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Laboratory
open scoped Classical FourierTransform SchwartzMap

namespace QG.Scalar.Binding.PressureFillingWindowedBoseRead

open PressureFillingBinMenu (balancedOccupation balancedOccupation_degree)
open PressureFillingBoseLocalization (fullBank fullBank_short_flight physicalMenu_eq_column)
open PressureFillingDilation (momentumDilation)
open PressureFillingDilatedExterior (test_dilated_short_flight)
open PressureFillingEnergyFilter (energyFilter)
open PressureFillingFinalWindow (windowOp)
open PressureFillingMomentumBump (momentumBump)
open PressureFillingNeutralFilter (filtered)
open PressureFillingNeutralOperators (neutralBound)
open PressureFillingNeutralSpectral (translation rotation)
open PressureFillingOccupationLocalization (column test test_norm)
open PressureFillingPhysicalBoseMenu
open PressureFillingWindowFourier (windowKernel)
open PressureFillingWindowKineticRead (final_read)
open private chart_pos from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

variable {c : Constants} {x : Realized c} {b ξ K A lower upper entropy : ℝ}
  {z g : ℝ → ℝ} {hA : 0 < A}
  {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
  {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ}
  (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (tail i) hA)
  (hK : 0 < K) (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)

private theorem short_flight_read {s r t : ℝ} (hs : 0 < s) (hTime : ∀ i, |t| ≤ τ i)
    (y : Space3) (hRadius : b + ‖y‖ ≤ r) (g : VacancySO3)
    (N : ℕ) (hTail : ∀ i, 0 ≤ tail i N) {v : x.H.E}
    (hv : v ∈ Submodule.span ℂ (range (physicalMenu B hK hFloor))) :
    let degree := 2 * (∑ i, oneDatePrefilterPopulation D ξ K i)
    ‖test x (div_pos (chart_pos c hA) hs) r degree (momentumDilation x s
      (translation x (A • y) (x.F.free (A * c.length * t) (rotation x g v))))‖ ≤
      ((degree : ℝ) * (Fintype.card Component : ℝ) * ((∑ i, tail i N) * (K ^ N)⁻¹)) * ‖v‖ := by
  intro degree
  let occ := balancedOccupation (localOccupation D _ hFloor)
  have hOcc i : (occ i).sum (fun _ m => m) = degree :=
    balancedOccupation_degree _ _ (localOccupation_population D _ hFloor) i
  have hMem : v ∈ Submodule.span ℂ (range (fun i => column x (chart_pos c hA) (fullBank B hK) (occ i))) := by
    simpa only [occ, ← physicalMenu_eq_column B hK hFloor] using hv
  have hCancel : (-(c.length / (A * c.length)) : ℝ) * A = -1 := by
    have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    field_simp [hA.ne', hLength.ne']
  have hShift : b + ‖(-(c.length / (A * c.length)) • (A • y) : Space3)‖ ≤ r := by
    rw [smul_smul, hCancel, neg_smul, one_smul, norm_neg]
    exact hRadius
  have hErr : 0 ≤ (∑ i, tail i N) * (K ^ N)⁻¹ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => hTail i) (inv_nonneg.mpr (pow_nonneg hK.le _))
  have hb := test_dilated_short_flight x (fullBank B hK) (chart_pos c hA) hs
    (A * c.length * t) r g (A • y) hErr hShift occ hOcc
    (fullBank_short_flight B hK c.quantum N hTail hTime) hMem
  have hSpin : Real.sqrt (Fintype.card Component : ℝ) ^ 2 = (Fintype.card Component : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  calc
    _ ≤ _ := hb
    _ = ((degree : ℝ) * Real.sqrt (Fintype.card Component : ℝ) ^ 2 *
        ((∑ i, tail i N) * (K ^ N)⁻¹)) * ‖v‖ := by ring
    _ = _ := by rw [hSpin]

/-- One comoving time and displacement budget gives a single estimate
on every coherent input, including the preliminary filters and the final shell. -/
theorem windowed_menu_read {δ collar : ℝ} (hδ : 0 < δ) (hCollar : 0 < collar) (p : ℕ) :
    ∃ C ≥ 0, ∀ {R σ A K b ξ lower upper entropy : ℝ} {z g : ℝ → ℝ}
      {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
      {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ} (hA : 0 < A)
      (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (tail i) hA)
      (hK : 0 < K) (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E),
      1 ≤ R → 0 < σ → R ^ δ ≤ A * σ →
      ∀ {s S r time radius centre target : ℝ} (hs : 0 < s), s ≤ S → ∀ (hr : 0 < r), 0 ≤ time →
        (∀ i, 2 * Real.pi * time + S * collar ≤ τ i) → b + (r + S * collar) ≤ radius →
        ∀ (η : 𝓢(ℝ, ℂ)), tsupport η ⊆ Icc (-time) time →
          (∀ u, ‖(𝓕 η : 𝓢(ℝ, ℂ)) u‖ ≤ (neutralBound hr)⁻¹) →
          ∀ (N : ℕ), (∀ i, 0 ≤ tail i N) →
          ∀ {v : x.H.E}, v ∈ Submodule.span ℂ (range (physicalMenu B hK hFloor)) →
            let degree := 2 * (∑ i, oneDatePrefilterPopulation D ξ K i)
            let L := (∫ z, ‖windowKernel z‖) * ((∫ t, ‖η t‖) * (∫ z, momentumBump r z))
            ‖test x (div_pos (chart_pos c hA) hs) radius degree
              (windowOp x target σ (momentumDilation x s (energyFilter x η A centre (filtered x r A v))))‖ ≤
              (L * ((degree : ℝ) * (Fintype.card Component : ℝ) * ((∑ i, tail i N) * (K ^ N)⁻¹))
                + C / R ^ p) * ‖v‖ := by
  obtain ⟨C, hC, hRead⟩ := final_read x hδ hCollar p
  refine ⟨C, hC, ?_⟩
  intro R σ A K b ξ lower upper entropy z g D τ ρ M tail hA B hK hFloor hR hσ hWidth s S r time radius centre target hs hS hr hTime hTimes hRadius η hη hNorm N hTail v hv degree L
  let T := test x (div_pos (chart_pos c hA) hs) radius degree
  let E := (degree : ℝ) * (Fintype.card Component : ℝ) * ((∑ i, tail i N) * (K ^ N)⁻¹)
  have hE : 0 ≤ E := by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Finset.sum_nonneg fun i _ => hTail i) (inv_nonneg.mpr (pow_nonneg hK.le _)))
  have hLocal t y g (ht : |t| ≤ 2 * Real.pi * time + S * collar) (hy : ‖y‖ ≤ r + S * collar) :=
    short_flight_read B hK hFloor hs (fun i => ht.trans (hTimes i)) y
      ((add_le_add_right hy b).trans hRadius) g N hTail hv
  have h := hRead hR hA hσ hWidth T (e := centre) (target := target) hs hS hr hTime (mul_nonneg hE (norm_nonneg _)) η hη hNorm v hLocal
  have hC' : 0 ≤ C / R ^ p := div_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)
  calc
    _ ≤ _ := h
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (test_norm x (div_pos (chart_pos c hA) hs) radius degree) hC') (norm_nonneg _)) _
    _ = _ := by simp only [one_mul]; dsimp [L, E]; ring

end QG.Scalar.Binding.PressureFillingWindowedBoseRead
