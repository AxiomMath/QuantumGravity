import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioCharts
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Mesh-independent selected ADM prices in order-six phase coordinates. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry Dirichlet NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open private inverse_dilated_regularSolve from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedADM
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- All derivatives up to the requested order are bounded on one
smaller phase ball. This only uses continuity at its centre, so the
phase space need not be locally compact. -/
private theorem scheduledTube_deriv_price_on_smaller_ball
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {F : E → V}
    {d : ℝ} (hd : 0 < d) (hF : ContDiffOn ℝ n F (ball 0 d)) :
    ∃ r > (0 : ℝ), r ≤ d ∧ ∃ C ≥ (0 : ℝ),
      ∀ k ≤ n, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ k F x‖ ≤ C := by
  let B (k : Fin (n+1)) := ‖iteratedFDeriv ℝ k.val F 0‖ + 1
  have hAt : ContDiffAt ℝ n F (0 : E) := hF.contDiffAt (ball_mem_nhds 0 hd)
  have hEv (k : Fin (n+1)) :
      ∀ᶠ x in 𝓝 (0 : E), ‖iteratedFDeriv ℝ k.val F x‖ < B k := by
    have hC := (hAt.continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).norm
    exact hC.preimage_mem_nhds (Iio_mem_nhds (by dsimp [B]; linarith))
  obtain ⟨r, hr, hR⟩ := eventually_nhds_iff_ball.mp (eventually_all.mpr hEv)
  let C := ∑ k, B k
  have hB (k : Fin (n+1)) : 0 ≤ B k := by dsimp [B]; positivity
  refine ⟨min r d, lt_min hr hd, min_le_right _ _, C, Finset.sum_nonneg (fun k _ => hB k), ?_⟩
  intro k hk x hx
  let i : Fin (n+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  exact ((hR x (ball_subset_ball (min_le_left _ _) hx) i).le).trans
    (Finset.single_le_sum (fun w _ => hB w) (Finset.mem_univ i))

/-- At a chosen date, ADM has an extension to one weighted Fourier
phase ball with bounded derivatives through order `n`. The physical
mass is its exact value multiplied by the constant dilation `L`. -/
private theorem scheduledTube_selected_ADM_extension
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ F : Phase → ℝ,
      ContDiffOn ℝ n F (ball 0 r) ∧
      (∀ k ≤ n, ∀ p ∈ ball 0 r, ‖iteratedFDeriv ℝ k F p‖ ≤ C) ∧
      ∀ {q : Amp} {L : ℝ} {ψ : ℝ → ℝ}, 0 < L →
        radialScalar q → regularSolve q (dilatedSolve L (A.solve t) (toEnergy units q)) ψ →
        let Y := dilatedEnergy L⁻¹ (toEnergy units q)
        SmoothEnergy Y → ScalarOnly Y → xNorm 6 (Y - A.y t) < r →
        mass ψ = L * F (coordinates 6 Y - coordinates 6 (A.y t)) := by
  obtain ⟨e, he, M, hM, hMEq⟩ := continuation_radialADM_smooth_extension A t n
  obtain ⟨r₀, hr₀, K, Z, hZ₀, hZ, hLip, hRep⟩ := continuation_selected_scalar_strong_ball A t n hd chart
  let F (p : Phase) := M (p, Z p)
  have hF : ContDiffOn ℝ n F (ball 0 r₀) := hM.comp_contDiffOn (contDiffOn_id.prodMk hZ)
  obtain ⟨r₁, hr₁, hr₁₀, C, hC, hPrice⟩ := scheduledTube_deriv_price_on_smaller_ball hr₀ hF
  let r := min r₁ (min d (e / ((K : ℝ) + 1)))
  have hDen : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨r, lt_min hr₁ (lt_min hd (div_pos he hDen)), C, hC, F,
    hF.mono (ball_subset_ball ((min_le_left _ _).trans hr₁₀)),
    fun k hk p hp => hPrice k hk p (ball_subset_ball (min_le_left _ _) hp), ?_⟩
  intro q L ψ hL hRad hSol Y hy hScalar hNear
  let p := coordinates 6 Y - coordinates 6 (A.y t)
  let U : StrongPhaseSixParameter := (p, Z p)
  have hpNear : ‖p‖ < r := by
    rw [show p = coordinates 6 (Y - A.y t) from
      (coordinates_sub (hy 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub (hy 6) ((A.lift t).2.1 6))).trans_lt hNear
  have hpMap : p ∈ ball 0 r₀ := by
    rw [mem_ball, dist_zero_right]
    exact hpNear.trans_le ((min_le_left _ _).trans hr₁₀)
  have hAux : phaseSixAuxiliary (A.a t) U = A.solve t Y :=
    hRep _ hy hScalar (hNear.trans_le ((min_le_left _ _).trans hr₁₀))
  have hU : U ∈ ball (0 : StrongPhaseSixParameter) e := by
    have hZ' := hLip.dist_le_mul p hpMap 0 (mem_ball_self hr₀)
    rw [hZ₀, dist_zero_right, dist_zero_right] at hZ'
    have hPrice' : ‖p‖ * ((K : ℝ) + 1) < e :=
      (lt_div_iff₀ hDen).mp (hpNear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by nlinarith [K.coe_nonneg, norm_nonneg p], by nlinarith [norm_nonneg p]⟩
  let Q := toAmp units Y
  let Φ (r : ℝ) := ψ (L * r)
  have hNearD := hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _) : r ≤ d)
  have hBack := inverse_dilated_regularSolve hL hRad hSol hy hScalar (chart.2 _ hy hNearD).1
    (fun i j => onBranch_partialD_tendsto_cobounded chart hy hNearD (false, some i) j)
  have hSol' : regularSolve Q (phaseSixAuxiliary (A.a t) U) Φ := by
    rw [hAux]
    exact hBack
  have hQ : toEnergy units Q =ᵐ[volume] Y := energy_amp_ae _
  have hS : ScalarOnly (toEnergy units Q) := by
    filter_upwards [hQ, hScalar] with k hk hsk
    exact hk.symm ▸ hsk
  have hInput : coordinates 6 (A.y t) + U.1 = coordinates 6 (toEnergy units Q) := by
    change coordinates 6 (A.y t) + (coordinates 6 Y - coordinates 6 (A.y t)) = _
    rw [show coordinates 6 (A.y t) + (coordinates 6 Y - coordinates 6 (A.y t)) =
      coordinates 6 Y by abel]
    exact QG.Canonical.SmallBranch.coordinates_congr (hy 6) (hSol'.1 6) hQ.symm
  change mass ψ = L * M U
  rw [hMEq _ hU Q Φ hInput hS hSol']
  have hScale := radialADM_dilation (inv_pos.mpr hL) ψ
  rw [inv_inv] at hScale
  change _ = L * mass Φ
  rw [hScale, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- On any admitted installed coefficient chart at a compact set of
dates, the only derivative price required for ADM is that of the
inverse-dilated order-six Fourier coordinate map. The extension bound
is chosen before the finite mesh and is shared over all these dates. -/
theorem regularHeatScheduledTube_compact_ADM_price
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) (hKn : K.Nonempty) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (t : K)
      {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 → ∀ {I : Set (Coeff S)}, IsOpen I →
        let Y (p : Coeff S) := dilatedEnergy L⁻¹ (toEnergy units (datum S p))
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧ xNorm 6 (Y p - A.y t) < ε) →
        ContDiffOn ℝ n (fun p => coordinates 6 (Y p)) I →
        ∀ {B : ℝ}, 0 ≤ B →
        (∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ I,
          ‖iteratedFDeriv ℝ k (fun p => coordinates 6 (Y p)) p‖ ≤ B ^ k) →
        ContDiffOn ℝ n (adm S) I ∧
        ∀ k ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ k (adm S) p‖ ≤ 4 * ((k ! : ℝ) * C * B ^ k) := by
  classical
  obtain ⟨U, _, _, hKU, _, _, _, b, hb, _, _, _, ⟨C₀, hBranch⟩, _⟩ := A.moves K hK
  let chart (t : K) := hBranch t (hKU t.property)
  choose r hr C hC F hF hJet hEq using fun t : K =>
    scheduledTube_selected_ADM_extension A t n hb (chart t)
  choose d hd hSolve using fun t : K => continuation_selected_radialSolve_of_inverse_overlap A t hb (chart t)
  obtain ⟨ε, hε, A₀, hCover⟩ := continuation_compact_selected_charts A hK hKn
    (fun t => min (r t) (d t)) (fun t => lt_min (hr t) (hd t))
  let C₁ := ∑ t ∈ A₀, C t
  refine ⟨ε, hε, C₁, Finset.sum_nonneg (fun t _ => hC t), ?_⟩
  intro t s j S hValid L hL I hI Y hNear hCoord B hB hCoordJet
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  obtain ⟨τ, hτ, hτNear⟩ := hCover t
  let Q (p : Coeff S) := coordinates 6 (Y p) - coordinates 6 (A.y τ)
  have hSmooth (p : Coeff S) : SmoothEnergy (toEnergy units (datum S p)) :=
    stage_radialData_smoothEnergy S (amplitude_valid S p)
  have hInv (p : Coeff S) : SmoothEnergy (Y p) :=
    fun k => (dilatedEnergy_X_of_pos (inv_pos.mpr hL₀) (hSmooth p k)).1
  have hScalar (p : Coeff S) : ScalarOnly (toEnergy units (datum S p)) := scalarOnly_spherical_energy _
  have hInvScalar (p : Coeff S) : ScalarOnly (Y p) :=
    dilatedEnergy_scalarOnly (inv_ne_zero hL₀.ne') (hScalar p)
  have hN (p : Coeff S) (hp : p ∈ I) : xNorm 6 (Y p - A.y τ) < min (r τ) (d τ) :=
    hτNear _ (hInv p) (hNear p hp).2
  have hMap : MapsTo Q I (ball 0 (r τ)) := by
    intro p hp
    rw [mem_ball, dist_zero_right]
    change ‖coordinates 6 (Y p) - coordinates 6 (A.y τ)‖ < r τ
    rw [← coordinates_sub (hInv p 6) ((A.lift τ).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub (hInv p 6) ((A.lift τ).2.1 6))).trans_lt
      ((hN p hp).trans_le (min_le_left _ _))
  have hQ : ContDiffOn ℝ n Q I := hCoord.sub contDiffOn_const
  have hA : EqOn (adm S) (fun p => L * F τ (Q p)) I := by
    intro p hp
    let q := datum S p
    let ψ := radialFourthRoot (dilatedSolve L ((A.solve τ)) (toEnergy units q))
    have hRad : radialScalar q := spherical_is_radial _
    have hSol := hSolve τ hL₀ hRad (hScalar p) (hSmooth p) (hInv p)
      ((hN p hp).trans_le (min_le_right _ _))
    obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
    have hInstalled := (hLaw _ (hNear p hp).1).2.2.2.2.1
    exact (regularSolve_radial_observables_eq hInstalled hSol (hScalar p) hRad).2.1.trans
      (hEq τ hL₀ hRad hSol (hInv p) (hInvScalar p) ((hN p hp).trans_le (min_le_left _ _)))
  have hComp := (hF τ).comp hQ hMap
  have hConst : ContDiffOn ℝ n (fun p => L * F τ (Q p)) I := contDiffOn_const.mul hComp
  refine ⟨hConst.congr fun _ hp => hA hp, fun k hk p hp => ?_⟩
  have hNbh : ∀ᶠ q in 𝓝 p, q ∈ I := hI.mem_nhds hp
  have hGerm : (adm S) =ᶠ[𝓝 p] fun q => L * F τ (Q q) :=
    hNbh.mono fun _ hq => hA hq
  have hLocal (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i Q I p‖ ≤ B ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hI hp]
    have hDiff := (hCoord.contDiffAt (hI.mem_nhds hp)).of_le
      (by exact_mod_cast hi.trans hk : (i : ℕ∞ω) ≤ n)
    change ‖iteratedFDeriv ℝ i ((fun q => coordinates 6 (Y q)) - fun _ => coordinates 6 (A.y τ)) p‖ ≤ B ^ i
    rw [iteratedFDeriv_sub_apply hDiff contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, sub_zero]
    exact hCoordJet i hi₁ (hi.trans hk) p hp
  have hBound (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i (F τ) (ball 0 (r τ)) (Q p)‖ ≤ C₁ := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hMap hp)]
    exact (hJet τ i (hi.trans hk) _ (hMap hp)).trans
      (Finset.single_le_sum (fun t _ => hC t) hτ)
  have hChain := norm_iteratedFDerivWithin_comp_le (hF τ) hQ (n := k) (by exact_mod_cast hk)
    isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hMap hp hBound hLocal
  rw [iteratedFDerivWithin_of_isOpen k hI hp] at hChain
  let T : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ
  have hT : ‖T‖ ≤ 4 := by
    rw [norm_smul, Real.norm_of_nonneg hL₀.le]
    exact (mul_le_of_le_one_right hL₀.le ContinuousLinearMap.norm_id_le).trans hL.2
  rw [(hGerm.iteratedFDeriv ℝ k).eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (T ∘ (F τ ∘ Q)) p‖ ≤ _
  exact (T.norm_iteratedFDeriv_comp_left (hComp.contDiffAt (hI.mem_nhds hp))
    (by exact_mod_cast hk)).trans
      (mul_le_mul hT hChain (norm_nonneg _) (by norm_num))

end QG.Scalar.Fields
