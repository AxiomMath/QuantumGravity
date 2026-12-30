import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateSelectedAction
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearNumeratorPrice

/-! Order-three phase charts for the action already selected by the launch. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeCoefficientPlacedCover
open ScalarModel.BH (Schedule units)

open private regularEnergyInverseShear_recentered_action
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator
open private compactScale_pos
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private scheduledTube_deriv_price_on_smaller_ball
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The recentered preparation used at the installed projected label. -/
def nativeCollarPrepared {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (L : ℝ) (x : Space3) (p : Coeff S) : Amp :=
  DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹
    (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p)))

/-- Local phase representation and jet prices for one selected action. -/
def NativeCollarPhaseCover {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (n : ℕ) (H ε C : ℝ) {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (F : Amp → ℝ) : Prop :=
  let K (i : Bool) := regularEnergyActivationDates a n i
  let A (i : Bool) := (a.ref i).evolution
  let Y := nativeCollarPrepared S D
  ∀ i (t : K i) (L : ℝ) (x : Space3), L⁻¹ ∈ Icc H⁻¹ H →
    ∀ p : Coeff S, xNorm 6 (Y L x p - (A i).y t) < ε →
      ∃ (τ : K i) (ρ : ℝ) (f : Phase → ℝ),
        let η (q : Coeff S) := coordinates 6 (Y L x q) - coordinates 6 ((A i).y τ)
        0 < ρ ∧ ContDiffOn ℝ 3 f (ball 0 ρ) ∧ η p ∈ ball 0 ρ ∧
          (∀ m ≤ 3, ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ m f z‖ ≤ C) ∧
          (∀ᶠ q in 𝓝 p, F (amplitude S q) = L * f (η q))

/-- A finite phase cover at order three gives a common entrance and jet bound
before specifying the mesh or the annular inverse. For any action with the
original launch germ, the phase representation holds as a germ of that action. -/
theorem nativeCollarPhase {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ)
    {H e : ℝ} (hH : 1 ≤ H) (he : 0 < e) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (F : Amp → ℝ),
      regularEnergyGateActionGerm a n H e S D F → NativeCollarPhaseCover a n H ε C S D F := by
  classical
  let K (i : Bool) := regularEnergyActivationDates a n i
  let A (i : Bool) := (a.ref i).evolution
  have hK (i : Bool) : IsCompact (K i) := isCompact_Icc
  have hKn (i : Bool) : (K i).Nonempty := by
    refine ⟨(A i).launch 8, le_rfl, le_add_of_nonneg_right ?_⟩
    exact mul_nonneg (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 100) (le_max_left _ _))
  choose d hd f hf hSelected using fun (i : Bool) (t : K i) =>
    regularEnergySelectedAction_phase (k := 3) (A i) t
  choose ρ hρ hρd C hC hPrice using fun (i : Bool) (t : K i) =>
    scheduledTube_deriv_price_on_smaller_ball (hd i t) (hf i t)
  let radius (i : Bool) (t : K i) := min e (ρ i t)
  choose δ hδ anchors hCover using fun i =>
    continuation_compact_selected_charts (A i) (hK i) (hKn i) (radius i)
      (fun t => lt_min he (hρ i t))
  let M := ∑ i : Bool, ∑ t ∈ anchors i, C i t
  refine ⟨min (δ false) (δ true), lt_min (hδ false) (hδ true), M,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ => hC i t)), ?_⟩
  intro s j S lo hi D F hF
  unfold NativeCollarPhaseCover
  intro K' A' Y i t L x hL p hp
  have hLinv := compactScale_pos hH hL
  obtain ⟨hY, hc⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D hLinv (-(L⁻¹ • x))
  have hδ' : min (δ false) (δ true) ≤ δ i := by cases i <;> simp
  obtain ⟨τ, hτ, hNear⟩ := hCover i t
  have hClose := hNear (Y L x p) (hY p) (hp.trans_le hδ')
  let η (q : Coeff S) := coordinates 6 (Y L x q) - coordinates 6 ((A i).y τ)
  have hX (q : Coeff S) : X 6 (Y L x q - (A i).y τ) := x_sub (hY q 6) (((A i).lift τ).2.1 6)
  have hDiff (q : Coeff S) : η q = coordinates 6 (Y L x q - (A i).y τ) :=
    (coordinates_sub (hY q 6) (((A i).lift τ).2.1 6)).symm
  have hη : Continuous η := (hc 6).continuous.sub continuous_const
  have hNorm (q : Coeff S) : phaseXTwo (η q) = xNorm 6 (Y L x q - (A i).y τ) := by
    rw [hDiff, phaseXTwo, ← xNorm_sq (hX q), Real.sqrt_sq (xNorm_nonneg _ _)]
  have hBall : η p ∈ ball 0 (ρ i τ) := by
    rw [mem_ball, dist_zero_right, hDiff]
    exact (coordinates_norm_le_xNorm (hX p)).trans_lt (hClose.trans_le (min_le_right _ _))
  refine ⟨τ, ρ i τ, f i τ, hρ i τ, (hf i τ).mono (ball_subset_ball (hρd i τ)),
    hBall, ?_, ?_⟩
  · intro m hm z hz
    exact (hPrice i τ m hm z hz).trans
      ((Finset.single_le_sum (fun u _ => hC i u) hτ).trans
        (Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun u _ => hC b u))
          (Finset.mem_univ i)))
  · have hAnchor := hF i τ L x hL p (hClose.trans_le (min_le_left _ _))
    have hOpen : {q | phaseXTwo (η q) < ρ i τ} ∈ 𝓝 p :=
      (isOpen_lt (phaseXTwo_continuous.comp hη) continuous_const).mem_nhds
        (show phaseXTwo (η p) < ρ i τ by
          rw [hNorm]
          exact hClose.trans_le (min_le_right _ _))
    filter_upwards [hAnchor, hOpen] with q hAction hq
    have hq' : xNorm 6 (Y L x q - (A i).y τ) < ρ i τ :=
      (hNorm q) ▸ (show phaseXTwo (η q) < ρ i τ from hq)
    have hEq := hSelected i τ (Y L x q) (hY q) (hq'.trans_le (hρd i τ))
    exact hAction.trans
      ((regularEnergyInverseShear_recentered_action S D (inv_pos.mp hLinv)
        (A i) τ (-(L⁻¹ • x)) (amplitude S q)).trans (congrArg (L * ·) hEq.symm))

end QG.Scalar.Fields
