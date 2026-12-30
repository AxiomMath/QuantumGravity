import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds
import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateEntrance

/-! Compact-date action prices before choosing a mesh or bandwidth. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Nat

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeCoefficientPlacedCover
open ScalarModel.BH (Schedule units)

open private scheduledTube_deriv_price_on_smaller_ball
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds
open private regularEnergyInverseShear_recentered_action
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For each compact entrance-date set, a finite collection of phase charts
gives one derivative bound through the chosen order. Both the radius and
this bound are chosen before specifying the coefficient space. -/
theorem regularEnergySelectedAction_compact_phase_price
    (A : Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T : Finset K, ∀ t : K,
      ∃ τ ∈ T, ∃ r > (0 : ℝ), ∃ H : Phase → ℝ, ContDiffOn ℝ k H (ball 0 r) ∧
        (∀ n ≤ k, ∀ p ∈ ball 0 r, ‖iteratedFDeriv ℝ n H p‖ ≤ C) ∧
        ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
          xNorm 6 (y - A.y τ) < r ∧
          H (coordinates 6 y - coordinates 6 (A.y τ)) = Energy.action units y 0 (A.solve τ y) := by
  classical
  choose e he H hH hSelected using fun τ : K => regularEnergySelectedAction_phase (k := k) A τ
  choose r hr hr₀ C hC hPrice using fun τ : K =>
    scheduledTube_deriv_price_on_smaller_ball (he τ) (hH τ)
  obtain ⟨ε, hε, T, hCover⟩ := continuation_compact_selected_charts A hK hKn r hr
  refine ⟨ε, hε, ∑ τ ∈ T, C τ, Finset.sum_nonneg (fun τ _ => hC τ), T, fun t => ?_⟩
  obtain ⟨τ, hτ, hNear⟩ := hCover t
  refine ⟨τ, hτ, r τ, hr τ, H τ, (hH τ).mono (ball_subset_ball (hr₀ τ)), ?_, ?_⟩
  · intro n hn p hp
    exact (hPrice τ n hn p hp).trans (Finset.single_le_sum (fun i _ => hC i) hτ)
  · intro y hy hyNear
    have hτNear := hNear y hy hyNear
    exact ⟨hτNear, hSelected τ y hy (hτNear.trans_le (hr₀ τ))⟩

/-- The numerator derivative price on a selected action germ is the
phase-chart price times a polynomial in the coordinate derivative price,
plus the explicit tapered free quadratic price. -/
theorem regularEnergyInverseShear_numerator_jet_bound_of_pos {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hLpos : 0 < L) {K : ℝ} (hLmax : L ≤ K) {k : ℕ} {ε C B R : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ)
    (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) (hpCoeff : ‖p‖ ≤ R) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    let η (q : Coeff S) := coordinates 6 (y q) - coordinates 6 (A.y t)
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    (∀ n ≤ k, ‖iteratedFDeriv ℝ n H (η p)‖ ≤ C) →
    (∀ n, 1 ≤ n → n ≤ k → ‖iteratedFDeriv ℝ n η p‖ ≤ B ^ n) →
    ∀ n ≤ k, ‖iteratedFDeriv ℝ n (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p‖ ≤
        K * ((n ! : ℝ) * C * B ^ n) +
          (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
            (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 R ^ 2 := by
  intro prepare y η hp hF hPrice hJet n hn
  obtain ⟨hy, hCoord⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D (inv_pos.mpr hLpos) x
  have hη : ContDiff ℝ k η := ((hCoord 6).sub contDiff_const).of_le (by simp)
  have hNorm (q : Coeff S) : phaseXTwo (η q) = xNorm 6 (y q - A.y t) := by
    unfold η phaseXTwo
    rw [← coordinates_sub (hy q 6) ((A.lift t).2.1 6),
      ← xNorm_sq (x_sub (hy q 6) ((A.lift t).2.1 6)), Real.sqrt_sq (xNorm_nonneg _ _)]
  let I := {q : Coeff S | phaseXTwo (η q) < ε}
  have hI : IsOpen I := isOpen_lt (phaseXTwo_continuous.comp hη.continuous) continuous_const
  have hpI : p ∈ I := (hNorm p).trans_lt hp
  have hMap : MapsTo η I (ball 0 ε) := by
    intro q hq
    rw [mem_ball, dist_zero_right, show η q = coordinates 6 (y q - A.y t) from
      (coordinates_sub (hy q 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub (hy q 6) ((A.lift t).2.1 6))).trans_lt
      ((hNorm q).symm.trans_lt hq)
  have hLocal (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i η I p‖ ≤ B ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hI hpI]
    exact hJet i hi₁ (hi.trans hn)
  have hUpper (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i H (ball 0 ε) (η p)‖ ≤ C := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hMap hpI)]
    exact hPrice i (hi.trans hn)
  have hChain := norm_iteratedFDerivWithin_comp_le hH hη.contDiffOn (n := n) (by exact_mod_cast hn)
    isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hMap hpI hUpper hLocal
  rw [iteratedFDerivWithin_of_isOpen n hI hpI] at hChain
  let T : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ
  have hT : ‖T‖ ≤ K := by
    rw [norm_smul, Real.norm_of_nonneg hLpos.le]
    exact (mul_le_of_le_one_right hLpos.le ContinuousLinearMap.norm_id_le).trans hLmax
  have hComp := ((hH.comp hη.contDiffOn hMap).contDiffAt (hI.mem_nhds hpI))
  have hGerm : (fun q : Coeff S => F (amplitude S q)) =ᶠ[𝓝 p] T ∘ (H ∘ η) := by
    filter_upwards [hI.mem_nhds hpI, hF] with q hq hFq
    change F (amplitude S q) = L * H (η q)
    have hSel : H (η q) = Energy.action units (y q) 0 (A.solve t (y q)) :=
      hSelected (y q) (hy q) ((hNorm q).symm.trans_lt hq)
    rw [hSel]
    exact hFq.trans (regularEnergyInverseShear_recentered_action S D hLpos A t x (amplitude S q))
  have hFree : ContDiffAt ℝ n (fun q : Coeff S => regularEnergyNativeFree S (amplitude S q)) p :=
    ((regularEnergyNativeFree_coeff_price S).1.of_le (by simp)).contDiffAt
  have hA : ContDiffAt ℝ n (fun q : Coeff S => F (amplitude S q)) p :=
    (T.contDiff.contDiffAt.comp p (hComp.of_le (by exact_mod_cast hn))).congr_of_eventuallyEq hGerm
  change ‖iteratedFDeriv ℝ n ((fun q : Coeff S => F (amplitude S q)) -
    fun q => regularEnergyNativeFree S (amplitude S q)) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply hA hFree, (hGerm.iteratedFDeriv ℝ n).eq_of_nhds]
  exact (norm_sub_le _ _).trans (add_le_add
    ((T.norm_iteratedFDeriv_comp_left hComp (by exact_mod_cast hn)).trans
      (mul_le_mul hT hChain (norm_nonneg _) (hLpos.le.trans hLmax))) ((regularEnergyNativeFree_coeff_price S).2 n p hpCoeff))

theorem regularEnergyInverseShear_numerator_jet_bound {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4) {k : ℕ} {ε C B R : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ)
    (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) (hpCoeff : ‖p‖ ≤ R) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    let η (q : Coeff S) := coordinates 6 (y q) - coordinates 6 (A.y t)
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    (∀ n ≤ k, ‖iteratedFDeriv ℝ n H (η p)‖ ≤ C) →
    (∀ n, 1 ≤ n → n ≤ k → ‖iteratedFDeriv ℝ n η p‖ ≤ B ^ n) →
    ∀ n ≤ k, ‖iteratedFDeriv ℝ n (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p‖ ≤
        4 * ((n ! : ℝ) * C * B ^ n) +
          (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
            (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 R ^ 2 := by
  have hLpos : 0 < L := inv_pos.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1)
  have hLmax : L ≤ 4 := by
    have h := (le_div_iff₀ hLpos).mp (show (1 / 4 : ℝ) ≤ 1 / L by simpa using hL.1)
    linarith
  exact regularEnergyInverseShear_numerator_jet_bound_of_pos S D hLpos hLmax A t hH hSelected x F p hpCoeff

end QG.Scalar.Fields
