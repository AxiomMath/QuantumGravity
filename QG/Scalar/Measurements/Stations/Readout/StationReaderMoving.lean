import QG.Scalar.Measurements.Stations.Pulses.StationCorrectedSynthesis
import QG.Scalar.Measurements.Stations.StationPriorGroupTaylor
import QG.Scalar.Measurements.Stations.Readout.StationReaderEnergy
import QG.Scalar.Measurements.Stations.Optics.StationInverseDifference
import QG.Scalar.Measurements.Stations.Optics.StationInverseGraph

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open Set Metric

set_option autoImplicit false

open scoped Classical
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_sum x_smul)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 3072

/-- The same fitted, installed row supplies the Taylor tests and the
between-member discrepancy throughout any admissible offset interval. -/
theorem stationReaderMoving {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hS : Canonical.Linearizes e S) (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p),
    (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∃ R ≥ (1:ℝ), ∀ {C₀ : ℝ} {H : Harmonics} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse H (B.D θ) true C₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {w : Field x} {N : ℕ} {k : Scale N} {L C : ℝ} {A : Slots P k}
      {T : PilotPlan w P N L C} (D : Reader w S A T) (r : Record), r ∈ T.records →
    Nonempty (StationEquatorFamily (P.D (T.estimate r).val)) →
    ∀ (i : QG.Canonical.StationRows.Group k A.layout.rows) {ω m a : ℝ},
    0 < L → 0 ≤ ω → 0 ≤ m → D.approximationError ≤ 1 → 0 < a →
    (∀ s ∈ Icc (-a) a, D.date r i + s ∈ Ioo 0 P.time) →
    let g := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r i j.1 j.2).axis
    stationSynthesisBound g m →
    (∀ u : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, u j • g j)
      ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ m*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (u j)^2)) →
    let f := fun θ : P.box => returnedGroup w S (P.z θ.val) L (D.date r i)
      (D.frame r i) (A.layout.group i)
    ∀ β : P.box, StationPulseTaylor (f β) a ω (K*m) ∧
      ∀ s ∈ Icc (-a) a, stationSynthesisBound (f β s - f (T.estimate r) s)
        (R*m*(1+ω)*‖(T.estimate r).val-β.val‖) := by
  classical
  obtain ⟨dT, hdT, K, hK, hTaylor⟩ := stationPrior_groupTaylor hΦ
  obtain ⟨dG, hdG, hGraph⟩ := stationInverseGraph hΦ hτ
  let d := min dT (min dG (stationVaryCap hΦ hS hτ))
  have hd : 0 < d := lt_min hdT (lt_min hdG (stationVaryCap_pos hΦ hS hτ))
  refine ⟨d, hd, K*2, by linarith only [hK], ?_⟩
  intro χ hχ p b B hSize
  obtain ⟨K₁, hK₁, hInverse⟩ := stationInverseDifference hΦ hS hτ B
    (fun θ hθ => (hSize θ hθ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨K₂, hK₂, hWeighted⟩ := hGraph B
    (fun θ hθ => (hSize θ hθ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hK₂₀ := zero_le_one.trans hK₂
  let R := K₁*K₂*2
  have hR : 1 ≤ R := by
    exact (hK₁.trans (le_mul_of_one_le_right (zero_le_one.trans hK₁) hK₂)).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK₁) hK₂₀) (by norm_num))
  refine ⟨R, hR, ?_⟩
  intro C₀ H V I hI P w N k L C A T D r hr hU i ω m a hL hω hm hε ha hInterior g hNorm hEnergy f β
  let installed (j : AxisIndex ↥(A.layout.group i)) :=
    dilate L⁻¹ (axis (D.frame r i) (j.1.val,j.2))
  have hRaw (j : AxisIndex ↥(A.layout.group i)) : SmoothEnergy (toEnergy c (g j)) :=
    stationCompactAxis_regular hΦ (T.estimate r) hU hL
      (Ioo_subset_Icc_self (stationReader_inside D r hr i)) (D.sources r i j.1 j.2)
  obtain ⟨hSmooth, hInstalledNorm, _, hMoment⟩ :=
    stationCorrected_synthesisGraph c hL hm hω (installed := fun j : AxisIndex ↥(A.layout.group i) =>
      axis (D.frame r i) (j.1.val,j.2)) (D.setup r hr i).2.2.1 hε hRaw hNorm hEnergy
  have hSmall : xNorm 6 (energyData c (P.z β.val)) ≤ dT :=
    (hSize β.val β.property).le.trans (min_le_left _ _)
  have hInstalledValid (j : AxisIndex ↥(A.layout.group i)) : Amplitude (installed j) :=
    dilate_valid (inv_pos.mpr hL) (stationAxis_valid (D.frame r i).skew (j.1.val,j.2))
  have hSumSmooth (u : AxisIndex ↥(A.layout.group i) → ℝ) :
      SmoothEnergy (toEnergy c (∑ j, u j • installed j)) := by
    have he : toEnergy c (∑ j, u j • installed j) = ∑ j, u j • toEnergy c (installed j) := by
      funext k l
      simp only [toEnergy, weightedAmp, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    exact fun n => (coordinates_sum Finset.univ (fun j => x_smul (u j) (hSmooth j n))).1
  have hHalf (u : AxisIndex ↥(A.layout.group i) → ℝ) :
      let q := toEnergy c (∑ j, u j • installed j)
      Real.sqrt (xNorm 0 q * xNorm 1 q) ≤ (2*m*ω)*Real.sqrt (∑ j, (u j)^2) := by
    have h := Real.sqrt_le_sqrt (hMoment u 0 (by decide))
    simpa only [Nat.zero_add, pow_one, Real.sqrt_mul (sq_nonneg (2*m*ω)),
      Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hm) hω)] using h
  have hNonneg : 0 ≤ 2*m := mul_nonneg zero_le_two hm
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using hTaylor β hSmall (D.frame r i) (A.layout.group i)
      hL ha hω hNonneg hInterior hSmooth hInstalledNorm hMoment
  · intro s hs
    let t := D.date r i+s
    have ht : t ∈ Icc 0 P.time := Ioo_subset_Icc_self (hInterior s hs)
    let R₀ := K₂*2*m*(1+ω)
    have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
    have hInput (u : AxisIndex ↥(A.layout.group i) → ℝ) :
        let z := (S [(P.z (T.estimate r).val,t)]).inverse (∑ j, u j • installed j)
        let y := weightedAmp z (fun p => 1+b*‖p‖)
        Amplitude y ∧ normAmp y ≤ R₀*Real.sqrt (∑ j, (u j)^2) := by
      let q := ∑ j, u j • installed j
      have hq : Amplitude q := (stationAxis_sum installed hInstalledValid u).1
      obtain ⟨hy, hNorm⟩ := hWeighted (T.estimate r).val (T.estimate r).property t ht q hq (hSumSmooth u)
      refine ⟨hy, hNorm.trans ?_⟩
      calc
        _ ≤ K₂*((2*m)*Real.sqrt (∑ j, (u j)^2) + (2*m*ω)*Real.sqrt (∑ j, (u j)^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hInstalledNorm u) (hHalf u)) hK₂₀
        _ = _ := by dsimp only [R₀]; ring
    have h := hInverse V I hI β (T.estimate r) t ht installed hInstalledValid hR₀ hInput
    rw [show K₁*R₀ = R*m*(1+ω) by dsimp only [R₀, R]; ring] at h
    exact h

end QG.Scalar.Measurements.Stations
