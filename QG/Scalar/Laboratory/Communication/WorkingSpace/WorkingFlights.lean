import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingCompact
import QG.Scalar.Laboratory.Communication.Offers.CircleOpenedCost
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! Compact tests and a uniform state tail for the two unit centre waits. -/

noncomputable section

open Filter Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition OccupationSeries

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι I : Type} [Finite I]

private def workingFlightColumn (d : Op x.H) (hd : IsSelfAdjoint d)
    (v : x.H.E) (p : Op x.H × ℝ × ℝ) : x.H.E :=
  circleWait d hd p.2.2 (p.1 (circleWait d hd (p.2.1 + 1) v))

private theorem workingFlightColumn_continuous (d : Op x.H) (hd : IsSelfAdjoint d)
    (v : x.H.E) : Continuous (workingFlightColumn d hd v) := by
  have hOrbit (z : x.H.E) : Continuous (fun t => circleWait d hd t z) :=
    continuous_iff_continuousAt.mpr fun t => (QG.Scalar.Laboratory.faceClippedUnitary_deriv _ _ z t).continuousAt
  unfold workingFlightColumn
  apply continuousAction (fun p : Op x.H × ℝ × ℝ => circleWait d hd p.2.2)
    (fun z => (hOrbit z).comp continuous_snd.snd)
  apply continuous_fst.clm_apply
  exact continuousAction (fun p : Op x.H × ℝ × ℝ => circleWait d hd (p.2.1 + 1))
    (fun z => (hOrbit z).comp (continuous_snd.fst.add continuous_const)) continuous_const

private theorem workingFlightColumn_norm_le (d : Op x.H) (hd : IsSelfAdjoint d)
    (v : x.H.E) {p : Op x.H × ℝ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    ‖workingFlightColumn d hd v p‖ ≤ ‖v‖ := by
  rw [workingFlightColumn, LinearIsometryEquiv.norm_map]
  exact (p.1.le_of_opNorm_le hp _).trans_eq (by rw [LinearIsometryEquiv.norm_map, one_mul])

/-- Matrix-unit tests imply a uniform bound on the full centred list of
every unit flight through the compact family of ordinary returns. -/
theorem eventually_workingFlight_columns
    (D : Columns x.H (ι → ℕ)) (d : Op x.H) (hd : IsSelfAdjoint d) (τ : I → State x.H)
    (V : Set (Op x.H)) (hV : IsCompact V) (hVNorm : ∀ R ∈ V, ‖R‖ ≤ 1)
    (F : ℕ → Set (Op x.H)) (hNorm : ∀ j, ∀ Q ∈ F j, ‖Q‖ ≤ 1)
    (hComm : ∀ (b : ι → ℕ) (v : D.rem.E), ∀ γ > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ Q ∈ F j, ‖(Q * matrixUnit D b 0 - matrixUnit D b 0 * Q) (D.V 0 v)‖ ≤ γ)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ j in atTop, ∀ Q ∈ F j, ∀ (s : I) (R : Op x.H), R ∈ returns V →
      ∀ t ∈ Icc (-1 : ℝ) 4, ∀ h : ℝ, |h| ≤ 5 →
        let u (i : ℕ) := circleWait d hd h (R (circleWait d hd (t + 1) ((τ s).vec i)))
        centreColumnError (Q ∘ u) (workingSpectator D (workingZeroCompression D Q) ∘ u) ≤
          ENNReal.ofReal B := by
  let mass (s : I) (i : ℕ) := ENNReal.ofReal (‖(τ s).vec i‖ ^ 2)
  have hTail (s : I) : ∀ᶠ N : Finset ℕ in atTop,
      (∑' i : {i // i ∉ N}, mass s i) < ENNReal.ofReal (B / 8) := by
    have hFinite : (∑' i, mass s i) ≠ ∞ := by
      unfold mass
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (τ s).trace_one.summable]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.tendsto_tsum_compl_atTop_zero hFinite).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨N, hTail⟩ := (eventually_all.mpr hTail).exists
  let δ := Real.sqrt (B / 2 / ((N.card : ℝ) + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let parameters := returns V ×ˢ Icc (-1 : ℝ) 4 ×ˢ Icc (-5 : ℝ) 5
  let K := ⋃ s, ⋃ i ∈ N, workingFlightColumn d hd ((τ s).vec i) '' parameters
  have hParameters : IsCompact parameters :=
    (returns_compact hV).prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact K := isCompact_iUnion fun s => N.finite_toSet.isCompact_biUnion
    (fun i _ => hParameters.image (workingFlightColumn_continuous d hd ((τ s).vec i)))
  filter_upwards [workingSpectator_eventually_uniform_on_compact D F hNorm hComm hK hδ]
    with j hj
  intro Q hQ s R hR t ht h hh
  let W := workingSpectator D (workingZeroCompression D Q)
  let u (i : ℕ) := workingFlightColumn d hd ((τ s).vec i) (R, t, h)
  let a (i : ℕ) := ENNReal.ofReal (‖Q (u i) - W (u i)‖ ^ 2)
  have hW : ‖W‖ ≤ 1 :=
    (workingSpectator_norm_le D _).trans ((workingZeroCompression_norm_le D Q).trans (hNorm j Q hQ))
  have hDifference (v : x.H.E) : ‖Q v - W v‖ ≤ 2 * ‖v‖ := by
    calc
      _ ≤ ‖Q v‖ + ‖W v‖ := norm_sub_le _ _
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ :=
        add_le_add (Q.le_of_opNorm_le (hNorm j Q hQ) v) (W.le_of_opNorm_le hW v)
      _ = _ := by ring
  have hHead : (∑ i ∈ N, a i) ≤ ENNReal.ofReal (B / 2) := by
    calc
      _ ≤ ∑ _ ∈ N, ENNReal.ofReal (δ ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal ?_
        have hMem : u i ∈ K := mem_iUnion.mpr ⟨s, mem_iUnion₂.mpr
          ⟨i, hi, (R, t, h), ⟨hR, ht, abs_le.mp hh⟩, rfl⟩⟩
        exact pow_le_pow_left₀ (norm_nonneg _) (hj Q hQ _ hMem) 2
      _ = ENNReal.ofReal ((N.card : ℝ) * δ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg δ)]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show δ ^ 2 = B / 2 / ((N.card : ℝ) + 1) from Real.sq_sqrt (by positivity)]
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hRest : (∑' i : {i // i ∉ N}, a i) ≤ ENNReal.ofReal (B / 2) := by
    calc
      _ ≤ ∑' i : {i // i ∉ N}, ENNReal.ofReal 4 * mass s i := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        have hFlight := workingFlightColumn_norm_le d hd ((τ s).vec i) (p := (R, t, h))
          (returns_norm hVNorm R hR)
        have hBound := (hDifference (u i)).trans (mul_le_mul_of_nonneg_left hFlight zero_le_two)
        unfold mass
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal
          ((pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans_eq (by ring))
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (B / 8) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hTail s).le _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
  change (∑' i, a i) ≤ _
  rw [← ENNReal.sum_add_tsum_compl N a]
  exact (add_le_add hHead hRest).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

end QG.Scalar.Measurements.Laboratory
