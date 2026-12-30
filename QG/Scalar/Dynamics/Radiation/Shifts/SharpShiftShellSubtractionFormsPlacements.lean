import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsOverlap
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

/-! The common carrier and both literal placements of the subtracted
interior give the row forms with their original spectral projections. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow
open QG.Scalar.Integration.RegisteredSubtraction (middle)

namespace QG.Scalar.Dynamics.Radiation

open private wideSupport wideSupport_measurable narrowSquare_borel narrowSquare_selfAdjoint
  wide_selfAdjoint narrowSquare_norm_le_projection window_norm_le_projection wide_off_support
  wide_norm_le_one from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private visibleProjection_star visibleProjection_finiteCount
  from QG.Scalar.Integration.LocalTests.RegisteredColourVisible

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem real_pair_of_symmetric {H : Hilbert} (x y : H.E)
    (h : ⟪y,x⟫_ℂ = ⟪x,y⟫_ℂ) : (⟪x,y⟫_ℂ).im = 0 := by
  have he := congrArg Complex.im ((inner_conj_symm x y).trans h.symm)
  simp only [Complex.conj_im] at he
  linarith only [he, congrArg Complex.im h]

theorem shell_subtraction_common_row_form {c : Constants} {visible j n : ℕ}
    {stage : ℕ → ℕ} {K : ℕ → ℕ → Op completedHilbert} {C : ℝ} (hK : Hidden c visible K C)
    (hj : visible ≤ j) (W : Op completedHilbert) (v : completedHilbert.E) (_hv : finiteCount (base c) n v)
    (hWV : finiteCount (base c) n (W v)) {κ : ℝ}
    (hWK : let P := outerVisibleCarrierProjection completedSectors c visible j stage
      ‖⟪P (W v),W (K n j (P v)) - K n j (W (P v))⟫_ℂ‖ ≤ κ * ‖P (W v)‖^2)
    (hWP : Commute W (outerVisibleCarrierProjection completedSectors c visible j stage)) :
    |(⟪W v,W (Complex.I • commonTerm c visible stage K n j v)⟫_ℂ).re| ≤
      κ*‖outerVisibleCarrierProjection completedSectors c visible j stage (W v)‖^2 := by
  let P := outerVisibleCarrierProjection completedSectors c visible j stage
  let T := P * K n j * P
  have hP : P.adjoint = P := (visibleProjection_star c visible j stage).isSelfAdjoint.adjoint_eq
  have hWP' (z : completedHilbert.E) : W (P z) = P (W z) := DFunLike.congr_fun hWP.eq z
  have hPV := visibleProjection_finiteCount c visible j stage hWV
  have hReal : (⟪W v,T (W v)⟫_ℂ).im = 0 := by
    change (⟪W v,P (K n j (P (W v)))⟫_ℂ).im = 0
    rw [← P.adjoint_inner_left, hP]
    exact real_pair_of_symmetric _ _ (hK.symmetric j hj n n _ _ hPV hPV)
  refine (shell_subtraction_real_form_le_commutator W T v hReal).trans ?_
  change ‖⟪W v,W (P (K n j (P v))) - P (K n j (P (W v)))⟫_ℂ‖ ≤ _
  rw [hWP', ← map_sub, ← P.adjoint_inner_left, hP]
  change ‖⟪P (W v),W (K n j (P v)) - K n j (W (P v))⟫_ℂ‖ ≤ _ at hWK
  rw [hWP' v] at hWK
  exact hWK

private theorem window_range {c : Constants} {j : ℕ} {g : ℝ → ℂ} (hg : IsBoundedBorel g)
    (hZero : ∀ e ∉ wideSupport c j, g e = 0) (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    E.P (Icc (c.mass*r j/4) (4*(c.mass*r j))) (E.bounded g v) = E.bounded g v := by
  intro E
  let B := Icc (c.mass*r j/4) (4*(c.mass*r j))
  have hMul : ind B * g = g := by
    funext e
    by_cases he : e ∈ B
    · simp [ind, he]
    · have hz := hZero e (fun h => he ⟨h.1.le, h.2.le⟩)
      simp [ind, he, hz]
  rw [← boundedInd E (measurableSet_Icc (a := c.mass*r j/4) (b := 4*(c.mass*r j))),
    boundedMul E (indBB (measurableSet_Icc (a := c.mass*r j/4) (b := 4*(c.mass*r j)))) hg, hMul]

theorem shell_subtraction_polarized_row_form {c : Constants} {s : Schedule} {visible first j n : ℕ}
    {stage : ℕ → ℕ} {near T : ℕ → Op completedHilbert} {C : ℝ}
    (hNear : Position c first near) (hT : Difference c visible first stage T C)
    (hj : first ≤ j) (W : Op completedHilbert) (v : completedHilbert.E) (hv : finiteCount (base c) n v)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let A := interior c visible stage near T j
    let B := Icc (c.mass*r j/4) (4*(c.mass*r j))
    (∀ {g : ℝ → ℂ}, IsBoundedBorel g → Commute W (E.bounded g)) →
    (∀ x y : completedHilbert.E, finiteCount (base c) n y → E.P B x = x → E.P B y = y →
      ‖⟪x,W (A y) - A (W y)⟫_ℂ‖ ≤ κ * (‖x‖ * ‖W y‖)) →
    |(⟪W v,W (Complex.I • subtractedTerm c s visible stage near (middle c visible stage) T j v)⟫_ℂ).re|
      ≤ κ * ‖E.P (wideSupport c j) (W v)‖^2 := by
  intro E A B hDiag hA
  let Z := polarized c s j A
  let f (e : ℝ) := narrow c s j e * narrow c s j e
  let N := E.bounded f
  let U := E.bounded (wide c j)
  let P := E.P (wideSupport c j)
  have hf : IsBoundedBorel f := narrowSquare_borel c s j
  have hg : IsBoundedBorel (wide c j) := wide_borel c j
  have hN (u : completedHilbert.E) : ‖N u‖ ≤ ‖P u‖ := narrowSquare_norm_le_projection c s j u
  have hU (u : completedHilbert.E) : ‖U u‖ ≤ ‖P u‖ := window_norm_le_projection c j hg
    (wide_norm_le_one c j) (fun _ he => wide_off_support he) u
  have hNAdj : N.adjoint = N := (narrowSquare_selfAdjoint c s j).adjoint_eq
  have hUAdj : U.adjoint = U := (wide_selfAdjoint c j).adjoint_eq
  have hNW (u : completedHilbert.E) : W (N u) = N (W u) := DFunLike.congr_fun (hDiag hf).eq u
  have hUW (u : completedHilbert.E) : W (U u) = U (W u) := DFunLike.congr_fun (hDiag hg).eq u
  have hNBand (u : completedHilbert.E) : E.P B (N u) = N u :=
    window_range hf (fun e he => by
      have hNone : narrow c s j e = 0 := by
        by_contra hNonzero
        exact zero_ne_one ((wide_off_support he).symm.trans (wide_of_narrow hNonzero))
      simp [f, hNone]) u
  have hUBand (u : completedHilbert.E) : E.P B (U u) = U u :=
    window_range hg (fun _ he => wide_off_support he) u
  have hSelf := (polarized_selfAdjoint c s j (interior_self hNear hT hj)).adjoint_eq
  have hReal : (⟪W v,Z (W v)⟫_ℂ).im = 0 := by
    apply real_pair_of_symmetric
    rw [← Z.adjoint_inner_left, hSelf]
  have hPair₁ := hA (N (W v)) (U v) (outer_energy_multiplier_finiteCount hg hv)
    (hNBand _) (hUBand _)
  have hPair₂ := hA (U (W v)) (N v) (outer_energy_multiplier_finiteCount hf hv)
    (hUBand _) (hNBand _)
  refine (shell_subtraction_real_form_le_commutator W Z v hReal).trans ?_
  have hExpand : W (Z v) - Z (W v) =
      (1/2 : ℂ) • (N (W (A (U v)) - A (W (U v))) +
        U (W (A (N v)) - A (W (N v)))) := by
    change W ((1/2 : ℂ) • (N (A (U v)) + U (A (N v)))) -
      (1/2 : ℂ) • (N (A (U (W v))) + U (A (N (W v)))) = _
    simp only [map_smul, map_add, hNW, hUW, map_sub, ← smul_sub]
    abel
  rw [hExpand, inner_smul_right, inner_add_right, ← N.adjoint_inner_left, hNAdj,
    ← U.adjoint_inner_left, hUAdj, norm_mul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
  rw [hUW] at hPair₁
  rw [hNW] at hPair₂
  rw [hUW, hNW]
  have hNfit := hN (W v)
  have hUfit := hU (W v)
  have h₁ := hPair₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hNfit hUfit (norm_nonneg _) (norm_nonneg _)) hκ)
  have h₂ := hPair₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hUfit hNfit (norm_nonneg _) (norm_nonneg _)) hκ)
  calc
    _ ≤ (1/2 : ℝ) * (κ * (‖P (W v)‖ * ‖P (W v)‖) +
        κ * (‖P (W v)‖ * ‖P (W v)‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)
    _ = _ := by change _ = κ * ‖P (W v)‖^2; ring

end QG.Scalar.Dynamics.Radiation
