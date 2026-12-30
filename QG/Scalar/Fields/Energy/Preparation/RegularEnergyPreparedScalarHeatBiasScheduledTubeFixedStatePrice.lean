import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInverseCoordinates
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeStateSlicePrice
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDirichletPrice

/-! The fixed-radius state jet on the actual installed scalar chart. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry Dirichlet NativeAperture NativeRadialRatio NativeCoefficientPlacedCover

open private scheduledTube_selected_dirichlet_extension
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDirichletPrice
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement

set_option maxHeartbeats 1300000

private abbrev fixedStateDilationPrice : ℝ := 1024 * (4 : ℝ) ^ (6 : ℕ)

private theorem fixedStateDilationPrice_ge : 1 ≤ fixedStateDilationPrice := by
  norm_num [fixedStateDilationPrice]

private theorem regularHeatScheduledTube_state_eq_of_solves
    {q : Amp} {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hScalar : ScalarOnly (toEnergy units q)) (hRadial : radialScalar q) {r : ℝ} (hr : 0 < r) :
    (ψ₁ r, deriv ψ₁ r, radialAngularMomentum q a₁ ψ₁ r) =
      (ψ₂ r, deriv ψ₂ r, radialAngularMomentum q a₂ ψ₂ r) := by
  have hψ := (regularSolve_radial_observables_eq h₁ h₂ hScalar hRadial).1
  have hEq : ψ₁ =ᶠ[𝓝 r] ψ₂ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact hψ (mem_Ici.mpr (mem_Ioi.mp ht).le)
  exact Prod.ext hEq.eq_of_nhds
    (Prod.ext hEq.deriv_eq (regularSolve_radialAngularMomentum_eq h₁ h₂ hScalar hRadial hr))

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem scheduledTube_fixed_state_price_at_date
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    {b : ℝ} (hb : 0 < b) {D : ℕ → ℝ}
    (hBranch : QG.Canonical.BH.onBranch (A.y t) (A.a t) 6 b D (A.solve t)) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 → ∀ {I : Set (Coeff S)}, IsOpen I →
      (∀ p ∈ I, amplitude S p ∈ S.tube ∧
        xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
      ContDiffOn ℝ n (fun p => coordinates (n + 5) (toEnergy units (datum S p))) I →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ d, 1 ≤ d → d ≤ n → ∀ p ∈ I,
        ‖iteratedFDeriv ℝ d (fun q => coordinates (n + 5) (toEnergy units (datum S q))) p‖ ≤ B ^ d) →
      ∀ r > (0 : ℝ),
        let u (p : Coeff S) := radialConstraintState (datum S) (S.solve ∘ datum S) (conformalTrace S) (p, r)
        ContDiffOn ℝ n u I ∧
        ∀ d ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ d u p‖ ≤ C * (fixedStateDilationPrice * B) ^ d := by
  obtain ⟨ε₁, hε₁, C₀, hC₀, Z, hZ, hZJet, hZRep⟩ :=
    scheduledTube_selected_dirichlet_extension A t n hb hBranch
  obtain ⟨ε₂, hε₂, hSolve⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hb hBranch
  obtain ⟨C, hC, hSlice⟩ := regularHeatScheduledTube_state_slice_price n
    (mul_nonneg (Nat.cast_nonneg (n !)) hC₀)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, C, hC, ?_⟩
  intro s j S hValid L hL I hI hNear hCoord B hB hJet r hr u
  let e := fun p => toEnergy units (datum S p)
  let Y := fun p => dilatedEnergy L⁻¹ (e p)
  let a := fun p => dilatedSolve L (A.solve t) (e p)
  let ψ := fun p => radialFourthRoot (a p)
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hLi : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · exact (le_inv_comm₀ (by norm_num) hL₀).mpr (by simpa using hL.2)
    · apply (inv_le_iff_one_le_mul₀ hL₀).mpr
      linarith [hL.1]
  have hSmooth (p : Coeff S) : SmoothEnergy (e p) :=
    stage_radialData_smoothEnergy S (amplitude_valid S p)
  have hScalar (p : Coeff S) : ScalarOnly (e p) := scalarOnly_spherical_energy _
  have hRadial (p : Coeff S) : radialScalar (datum S p) := spherical_is_radial _
  have hY (p : Coeff S) : SmoothEnergy (Y p) ∧ ScalarOnly (Y p) :=
    ⟨fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hL₀) (hSmooth p m)).1,
      dilatedEnergy_scalarOnly (inv_ne_zero hL₀.ne') (hScalar p)⟩
  have hSel (p : Coeff S) (hp : p ∈ I) :
      regularSolve (datum S p) (a p) (ψ p) :=
    hSolve hL₀ (hRadial p) (hScalar p) (hSmooth p) (hY p).1
      ((hNear p hp).2.trans_le (min_le_right _ _))
  have hOld (p : Coeff S) (hp : p ∈ I) :
      regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) := by
    obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
    exact (hLaw _ (hNear p hp).1).2.2.2.2.1
  let q := fun p => coordinates 6 (Y p) - coordinates 6 (A.y t)
  have hqMap : MapsTo q I (ball 0 ε₁) := by
    intro p hp
    rw [mem_ball, dist_zero_right, show q p = coordinates 6 (Y p) - coordinates 6 (A.y t) from rfl,
      ← coordinates_sub ((hY p).1 6) ((A.lift t).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub ((hY p).1 6) ((A.lift t).2.1 6))).trans_lt
      ((hNear p hp).2.trans_le (min_le_left _ _))
  obtain ⟨T, hT, hTApply⟩ := regularHeatScheduledTube_inverse_coordinate_map hLi
    (show 6 ≤ n + 5 by omega)
  have hQEq : q = fun p => T (coordinates (n + 5) (e p)) - coordinates 6 (A.y t) :=
    funext fun p => congrArg (· - coordinates 6 (A.y t)) (hTApply _ (hSmooth p)).symm
  have hq : ContDiffOn ℝ n q I := by
    rw [hQEq]
    exact (T.contDiff.comp_contDiffOn hCoord).sub contDiffOn_const
  let B₀ := fixedStateDilationPrice * B
  have hB₀ : 0 ≤ B₀ := mul_nonneg (zero_le_one.trans fixedStateDilationPrice_ge) (zero_le_one.trans hB)
  have hqJet (d : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ n) (p : Coeff S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ d q p‖ ≤ B₀ ^ d := by
    have hd' : (d : ℕ∞ω) ≤ n := by exact_mod_cast hd
    have hAt := hCoord.contDiffAt (hI.mem_nhds hp)
    have hReg := T.contDiff.contDiffAt.comp p (hAt.of_le hd')
    rw [hQEq]
    change ‖iteratedFDeriv ℝ d
      ((T ∘ (fun p => coordinates (n + 5) (e p))) - fun _ => coordinates 6 (A.y t)) p‖ ≤ B₀ ^ d
    rw [iteratedFDeriv_sub_apply hReg contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    refine (T.norm_iteratedFDeriv_comp_left hAt hd').trans ?_
    rw [show B₀ = fixedStateDilationPrice * B from rfl, mul_pow]
    exact mul_le_mul (hT.trans (le_self_pow₀ fixedStateDilationPrice_ge (by omega)))
      (hJet d hd₀ hd p hp) (norm_nonneg _) (by positivity [fixedStateDilationPrice_ge])
  let W := Z ∘ q
  have hW := hZ.comp hq hqMap
  have hWJet (d : ℕ) (hd : d ≤ n) (p : Coeff S) (hp : p ∈ I) :
      ‖iteratedFDeriv ℝ d W p‖ ≤ ((n ! : ℝ) * C₀) * B₀ ^ d := by
    have hChain := norm_iteratedFDerivWithin_comp_le hZ hq (n := d) (by exact_mod_cast hd)
      isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hqMap hp
      (fun k hk => by
        rw [iteratedFDerivWithin_of_isOpen k isOpen_ball (hqMap hp)]
        exact hZJet k (hk.trans hd) _ (hqMap hp))
      (fun k hk₁ hk => by
        rw [iteratedFDerivWithin_of_isOpen k hI hp]
        exact hqJet k hk₁ (hk.trans hd) p hp)
    rw [iteratedFDerivWithin_of_isOpen d hI hp] at hChain
    exact hChain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le hd) hC₀) (pow_nonneg hB₀ _))
  have hRep (p : Coeff S) (hp : p ∈ I) (i : AuxiliarySlot) (x : Space3) :
      auxiliarySlot (a p) i x = dirichletValue 4 (W p i) (L⁻¹ • x) := by
    have h := hZRep (Y p) (hY p).1 (hY p).2 ((hNear p hp).2.trans_le (min_le_left _ _))
      i (L⁻¹ • x)
    refine Eq.trans ?_ h
    rcases i with ⟨f, i⟩
    cases f <;> cases i <;> rfl
  obtain ⟨hReg, hPrice⟩ := hSlice hI hL.1 hr hW
    (fun p hp => ⟨hSel p hp, hScalar p, hRadial p⟩) hRep hB₀ hWJet
  have hAgree (p : Coeff S) (hp : p ∈ I) :
      radialConstraintState (datum S) a ψ (p, r) = u p :=
    regularHeatScheduledTube_state_eq_of_solves (hSel p hp) (hOld p hp) (hScalar p) (hRadial p) hr
  refine ⟨hReg.congr (fun p hp => (hAgree p hp).symm), fun d hd p hp => ?_⟩
  have hEv : (fun q => radialConstraintState (datum S) a ψ (q, r)) =ᶠ[𝓝 p] u := by
    filter_upwards [hI.mem_nhds hp] with q hq using hAgree q hq
  rw [← (hEv.iteratedFDeriv ℝ d).eq_of_nhds]
  exact hPrice d hd p hp

/-- A compact set of original dates supplies one full fixed-radius state price
and one entrance width. The auxiliary chosen on the comparison chart represents
the installed solve's state by uniqueness of the scalar constraints. -/
theorem regularHeatScheduledTube_compact_fixed_state_price
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (t : K) {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 → ∀ {I : Set (Coeff S)}, IsOpen I →
      (∀ p ∈ I, amplitude S p ∈ S.tube ∧
        xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
      ContDiffOn ℝ n (fun p => coordinates (n + 5) (toEnergy units (datum S p))) I →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ d, 1 ≤ d → d ≤ n → ∀ p ∈ I,
        ‖iteratedFDeriv ℝ d (fun q => coordinates (n + 5) (toEnergy units (datum S q))) p‖ ≤ B ^ d) →
      ∀ r > (0 : ℝ),
        let u (p : Coeff S) := radialConstraintState (datum S) (S.solve ∘ datum S) (conformalTrace S) (p, r)
        ContDiffOn ℝ n u I ∧
        ∀ d ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ d u p‖ ≤ C * (fixedStateDilationPrice * B) ^ d := by
  classical
  obtain ⟨U, _, _, hKU, _, _, _, b, hb, _, _, _, ⟨D, hBranch⟩, _⟩ := A.moves K hK
  choose e he C hC hOpen using fun t : K =>
    scheduledTube_fixed_state_price_at_date A t n hn hb (hBranch t (hKU t.property))
  obtain ⟨ε, hε, F, hCover⟩ := continuation_compact_selected_charts A hK hKn e he
  refine ⟨ε, hε, ∑ t ∈ F, C t, Finset.sum_nonneg (fun t _ => hC t), ?_⟩
  intro t s j S hValid L hL I hI hNear hCoord B hB hJet r hr u
  obtain ⟨τ, hτ, hOverlap⟩ := hCover t
  have hY (p : Coeff S) : SmoothEnergy (dilatedEnergy L⁻¹ (toEnergy units (datum S p))) :=
    fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1))
      (stage_radialData_smoothEnergy S (amplitude_valid S p) m)).1
  obtain ⟨hDiff, hPrice⟩ := hOpen τ S hValid hL hI
    (fun p hp => ⟨(hNear p hp).1, hOverlap _ (hY p) (hNear p hp).2⟩) hCoord hB hJet r hr
  refine ⟨hDiff, fun d hd p hp => (hPrice d hd p hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun t _ => hC t) hτ)
    (pow_nonneg (mul_nonneg (zero_le_one.trans fixedStateDilationPrice_ge) (zero_le_one.trans hB)) _)

end QG.Scalar.Fields
