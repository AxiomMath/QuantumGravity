import QG.Scalar.Integration.Calibration.NativeGaussianInputPower
import QG.Scalar.Integration.Calibration.CompactCalibrationLabels
import QG.Scalar.Integration.Calibration.CalibrationPolynomialBudget
import QG.Scalar.Integration.Calibration.SelectedRecenteringBudget
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial

/-! The actual fitted read frames on the full and ordinary count-projected
native Gaussian columns. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration QG.Spectral
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private densityColumns densityColumns_norm from QG.Scalar.Integration.Calibration.CalibrationStaticGraph
open private columnSquareSummable from QG.Scalar.Integration.Calibration.CalibrationCountGraph

set_option autoImplicit false

private theorem pulledColumns_of_powerBound {H : Hilbert} {E : Spectrum H}
    (U : Unitary H H) (v y : lp (fun _ : ℕ => H.E) 2) {q C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ j, Graph (E.power q) (v j) (y j))
    (hU : ∀ {u w : H.E}, Graph (E.power q) u w → E.graphBound 1 (U u) (C * ‖w‖)) :
    ∃ z : lp (fun _ : ℕ => H.E) 2,
      (∀ j, Graph E.operator (U (v j)) (U (z j))) ∧ ‖z‖ ≤ ‖v‖ + C * ‖y‖ := by
  choose w hw hwNorm using fun j => hU (hy j)
  have hSum : Summable (fun j => ‖w j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
      ((columnSquareSummable y).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwNorm j) 2
  let r : lp (fun _ : ℕ => H.E) 2 :=
    ⟨fun j => U.symm (w j), memℓp_gen (by simpa [U.symm.norm_map] using hSum)⟩
  have hr : ‖r‖ ≤ C * ‖y‖ := by
    simpa only [sub_zero] using operatorRemainder_norm_le r (0 : lp (fun _ : ℕ => H.E) 2) y hC
      (fun j => by simpa [r, U.symm.norm_map] using hwNorm j)
  refine ⟨r - v, fun j => ?_, (norm_sub_le _ _).trans ?_⟩
  · have hImage : U ((r - v) j) = w j - U (v j) := by
      change U (U.symm (w j) - v j) = _
      rw [map_sub, U.apply_symm_apply]
    rw [hImage]
    exact (powerOne E _ _).mp (by simpa only [sub_add_cancel] using hw j)
  · exact (add_le_add hr (le_refl ‖v‖)).trans_eq (add_comm _ _)

set_option maxHeartbeats 2700000 in
/-- At the selected integer order both physical read frames have the
same graph budget on the original Gaussian and on every ordinary count
projection of its columns. The occupation input concerns just that Gaussian. -/
theorem nativePair_controlledGraphs_of_weightedOccupation {c : Constants} {x : Realized c}
    (J₀ : Unitary x.H x.H) (hJ₀ : GraphControl x.F.energy J₀)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {J : ℝ} (P : Canonical.BH.Pair J) (K : Bool → Set ℝ)
    (hK : ∀ i, IsCompact (K i)) (n : ℕ) {w : Field x}
    (T : ∀ i a, Control prior w (P.ref i).evolution a n)
    (iso : ∀ i a, normAmp ((P.ref i).evolution.y a) = 0 →
      ∀ f, Amplitude f → normAmp (((P.ref i).evolution.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ i a, normAmp ((P.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((P.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((P.ref i).evolution.tangent a prior.date).inverse
        (Complex.I • prior.e j))))
    (hNative : ∀ i a, (T i a).diff =
      nativeCalibrationDifference (P.ref i).evolution prior a n (iso i a) (reg i a))
    (hScale : ∀ i a, a ∈ K i → scaleGen (toAmp units ((P.ref i).evolution.y a)) (T i a).velocity)
    (hSmooth : ∀ i a, a ∈ K i → SmoothEnergy (toEnergy units (T i a).velocity)) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {C U V W : ℝ}, 0 ≤ C → 0 ≤ U → 0 ≤ V → 0 ≤ W →
      GaussianWeightedOccupationBound x.F (fun i a => (T i a).diff) K m C →
      (∀ i a, a ∈ K i →
        normAmp (weightAmp (labelWeight (m+2)) (toAmp units ((P.ref i).evolution.y a))) ≤ U) →
      (∀ i a, a ∈ K i → normAmp (weightAmp (labelWeight (m+2)) (T i a).velocity) ≤ V) →
      (∀ i a, a ∈ K i → |multiplier (T i a).diff (T i a).mass| ≤ W) →
      ∃ A ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ (κ : Density (fockCarrier x.F (carrier (T i a).diff))),
        (∀ g, Amplitude g → ampLp g ∈ carrier (T i a).diff →
          κ.read (carrierWeyl x.F (carrier (T i a).diff) g) =
            Complex.exp (-(gaussian prior n ((P.ref i).evolution.tangent a prior.date) g / 2 : ℝ) : ℂ)) →
        ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R → ∀ {s : Amp}, recentered (T i a).diff x R s →
        let f := calibrationReferenceLabel (c := c) R ((P.ref i).evolution.y a)
        let b := calibrationMoveLabel (T i a) R
        let ρ := installCarrierDensity x.F (carrier (T i a).diff) κ (length c R)
        ∀ g ∈ ({f, f + b} : Set Amp),
          let read := ((x.F.D (dilate (length c R) s)).trans (E.W S B g)).trans J₀
          (∃ z : lp (fun _ : ℕ => x.H.E) 2,
            (∀ j, Graph x.F.energy.operator (read (ρ.vec j)) (read (z j))) ∧ ‖z‖ ≤ 1 + A * R ^ (14*m)) ∧
          ∀ {D : Set ℝ}, MeasurableSet D → ∃ z : lp (fun _ : ℕ => x.H.E) 2,
            (∀ j, Graph x.F.energy.operator (read (x.F.number.P D (ρ.vec j))) (read (z j))) ∧
              ‖z‖ ≤ 1 + A * R ^ (14*m) := by
  obtain ⟨m, hm, A, hA, hFit⟩ := calibrationControlled_powerOrder J₀ hJ₀
  refine ⟨m, hm, ?_⟩
  intro C U V W hC hU hV hW hOccupation hMacro hVelocity hMultiplier
  obtain ⟨M, hM, hInput⟩ := nativePair_powerColumns_of_weightedOccupation P prior K hK n m
    (fun i a => (T i a).diff) x.F c.quantum hC hOccupation
  choose F hF₀ hRecNorm using fun i => nativeRecentering_weighted_uniform x (P.ref i).evolution n
    (K i) (hK i) (m+2) (iso i) (reg i)
  let F₀ := max (F false) (F true)
  have hFF (i : Bool) : F i ≤ F₀ := by cases i <;> simp [F₀]
  have hF₀' : 0 ≤ F₀ := (hF₀ false).trans (hFF false)
  obtain ⟨U₀, hU₀, hOrdinary⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  obtain ⟨Q, hQ, hWeyl⟩ := cutWeyl_powerPolynomial E S B m
  have hFock : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hHbar : 0 ≤ c.hbar := c.quantum.le
  let C₀ := (1 + U₀ * F₀ + c.hbar * F₀ ^ 2) ^ m
  let L₀ := c.length * (U + W * V)
  have hLength₀ : 0 ≤ c.length := Real.sqrt_nonneg _
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  let Q₀ := Q * (1 + L₀) ^ (7*m)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  refine ⟨A * Q₀ * C₀ * M, by positivity, ?_⟩
  intro i a ha κ hκ R hR hLength s hs f b ρ g hg read
  have hR₀ := zero_le_one.trans hR
  have hR' := zero_lt_one.trans_le hR
  have hLength' := zero_lt_one.trans_le hLength
  let r := dilate (length c R) s
  obtain ⟨y, hy, hyN, hLow⟩ := hInput i a ha κ hκ hLength
  have hrN : normAmp (weightAmp (labelWeight (m+2)) r) ≤ F₀ := by
    have hsNative : recentered (nativeCalibrationDifference (P.ref i).evolution prior a n (iso i a) (reg i a)) x R s := by
      rwa [← hNative i a]
    exact (hRecNorm i a ha R hR' s hsNative).trans (hFF i)
  have hRecenter {v u : x.H.E} (hu : Graph (x.F.energy.power m) v u) :
      x.F.energy.graphBound m (x.F.D r v) (C₀ * ‖u‖) := by
    rw [hFock] at hu ⊢
    obtain ⟨z, hz, hzN⟩ := hOrdinary (dilate_valid hLength' hs.1)
      (recentered_weighted (T i a).diff hLength' hs (m+2)) hu
    refine ⟨z, hz, hzN.trans ?_⟩
    have hrN₀ : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) (dilate (length c R) s)) :=
      Real.sqrt_nonneg _
    dsimp only [C₀]
    gcongr
  have hCut {v u : x.H.E} (hu : Graph (x.F.energy.power m) v u) :
      x.F.energy.graphBound m (E.W S B g v) (Q₀ * R ^ (14*m) * ‖u‖) := by
    rw [hFock] at hu ⊢
    obtain ⟨hgA, hgW, hgN⟩ := calibrationPhysicalLabels_of_weightedRays (T i a) (m+2) hV hW
      (continuation_macro_labelWeight (P.ref i).evolution a (m+2)) (hMacro i a ha)
      (hScale i a ha).1 (continuation_scale_labelWeight (P.ref i).evolution a (hScale i a ha)
        (hSmooth i a ha) (m+2)) (hVelocity i a ha) (hMultiplier i a ha) hR hLength g hg
    obtain ⟨z, hz, hzN⟩ := hWeyl hgA hgW hu
    refine ⟨z, hz, hzN.trans ?_⟩
    have hPrice : 1 + normAmp (weightAmp (labelWeight (m+2)) g) ≤ (1 + L₀) * R ^ 2 := by
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ hR) hgN
    have hgN₀ : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) g) := Real.sqrt_nonneg _
    calc
      _ ≤ Q * ((1 + L₀) * R ^ 2) ^ (7*m) * ‖u‖ := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc, show 2 * (7*m) = 14*m by omega]
  let G := A * (Q₀ * R ^ (14*m)) * C₀
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hRead {v u : x.H.E} (hu : Graph (x.F.energy.power m) v u) :
      x.F.energy.graphBound 1 (read v) (G * ‖u‖) := by
    obtain ⟨u₁, hu₁, h₁⟩ := hRecenter hu
    obtain ⟨u₂, hu₂, h₂⟩ := hCut hu₁
    obtain ⟨z, hz, h₃⟩ := hFit hu₂
    refine ⟨z, hz, h₃.trans ?_⟩
    calc
      _ ≤ A * ((Q₀ * R ^ (14*m)) * (C₀ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (h₂.trans
          (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hQ₀ (pow_nonneg hR₀ _)))) hA.le
      _ = _ := by dsimp only [G]; ring
  have hTotal : 1 + G * M = 1 + (A * Q₀ * C₀ * M) * R ^ (14*m) := by
    dsimp only [G]
    ring
  constructor
  · obtain ⟨z, hz, hzN⟩ := state_pulledOperator_lp_of_powerBound read ρ hG y hy hRead
    exact ⟨z, hz, (hzN.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hyN hG))).trans_eq hTotal⟩
  · intro D hD
    let u := calibrationCountColumns x.F hD (densityColumns ρ)
    obtain ⟨hyD, hyDN⟩ := hLow hD
    obtain ⟨z, hz, hzN⟩ := pulledColumns_of_powerBound read u (calibrationCountColumns x.F hD y) hG hyD hRead
    have hu : ‖u‖ ≤ 1 := by
      rw [← densityColumns_norm ρ]
      have hId : ∀ j, Graph (x.F.energy.power 0) ((densityColumns ρ) j) ((densityColumns ρ) j) :=
        fun j => (powerZero x.F.energy _ _).mpr rfl
      exact (calibrationCountColumns_powerGraph x.F hD _ _ hId).2
    exact ⟨z, hz, (hzN.trans (add_le_add hu (mul_le_mul_of_nonneg_left hyDN hG))).trans_eq hTotal⟩

set_option maxHeartbeats 2700000 in
/-- At the assigned integer order both physical read frames have the
same graph budget on the original Gaussian and on every ordinary count
projection of its columns. The occupation input concerns just that Gaussian. -/
theorem nativePair_calibrationGraphs_of_weightedOccupation {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {J : ℝ} (P : Canonical.BH.Pair J) (K : Bool → Set ℝ)
    (hK : ∀ i, IsCompact (K i)) (n : ℕ) {w : Field x}
    (T : ∀ i a, Control prior w (P.ref i).evolution a n)
    (iso : ∀ i a, normAmp ((P.ref i).evolution.y a) = 0 →
      ∀ f, Amplitude f → normAmp (((P.ref i).evolution.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ i a, normAmp ((P.ref i).evolution.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units (((P.ref i).evolution.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units (((P.ref i).evolution.tangent a prior.date).inverse
        (Complex.I • prior.e j))))
    (hNative : ∀ i a, (T i a).diff =
      nativeCalibrationDifference (P.ref i).evolution prior a n (iso i a) (reg i a))
    (hScale : ∀ i a, a ∈ K i → scaleGen (toAmp units ((P.ref i).evolution.y a)) (T i a).velocity)
    (hSmooth : ∀ i a, a ∈ K i → SmoothEnergy (toEnergy units (T i a).velocity)) :
    ∃ m : ℕ, 0 < m ∧
      ∀ {C U V W : ℝ}, 0 ≤ C → 0 ≤ U → 0 ≤ V → 0 ≤ W →
      GaussianWeightedOccupationBound x.F (fun i a => (T i a).diff) K m C →
      (∀ i a, a ∈ K i →
        normAmp (weightAmp (labelWeight (m+2)) (toAmp units ((P.ref i).evolution.y a))) ≤ U) →
      (∀ i a, a ∈ K i → normAmp (weightAmp (labelWeight (m+2)) (T i a).velocity) ≤ V) →
      (∀ i a, a ∈ K i → |multiplier (T i a).diff (T i a).mass| ≤ W) →
      ∃ A ≥ (0 : ℝ), ∀ i a, a ∈ K i → ∀ (κ : Density (fockCarrier x.F (carrier (T i a).diff))),
        (∀ g, Amplitude g → ampLp g ∈ carrier (T i a).diff →
          κ.read (carrierWeyl x.F (carrier (T i a).diff) g) =
            Complex.exp (-(gaussian prior n ((P.ref i).evolution.tangent a prior.date) g / 2 : ℝ) : ℂ)) →
        ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R → ∀ {s : Amp}, recentered (T i a).diff x R s →
        let f := calibrationReferenceLabel (c := c) R ((P.ref i).evolution.y a)
        let b := calibrationMoveLabel (T i a) R
        let ρ := installCarrierDensity x.F (carrier (T i a).diff) κ (length c R)
        ∀ g ∈ ({f, f + b} : Set Amp),
          let read := calibrationReadFrame E S B g (dilate (length c R) s)
          (∃ z : lp (fun _ : ℕ => x.H.E) 2,
            (∀ j, Graph x.F.energy.operator (read (ρ.vec j)) (read (z j))) ∧ ‖z‖ ≤ 1 + A * R ^ (14*m)) ∧
          ∀ {D : Set ℝ}, MeasurableSet D → ∃ z : lp (fun _ : ℕ => x.H.E) 2,
            (∀ j, Graph x.F.energy.operator (read (x.F.number.P D (ρ.vec j))) (read (z j))) ∧
              ‖z‖ ≤ 1 + A * R ^ (14*m) :=
  nativePair_controlledGraphs_of_weightedOccupation (x.J.trans x.energyMap) hAssigned.2.2.2.1
    E S B hx P K hK n T iso reg hNative hScale hSmooth

end QG.Scalar.Integration
