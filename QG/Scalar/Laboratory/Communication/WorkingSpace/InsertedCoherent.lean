import QG.Scalar.Laboratory.Communication.Apertures.PacketMap
import QG.Scalar.Laboratory.Communication.Controllers.JointOrdinary
import QG.Scalar.Geometry.Normalization.LabelDilation
import QG.Boson.LabelBounds

/-! The low coherent vector has a joint graph and becomes a low Weyl
displacement of the vacuum under positive dyadic dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply Spectral
open private exterior_displacement_swap from QG.Scalar.Laboratory.Communication.Apertures.BandLocal
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

theorem boundedLabel_jointGraph (S : Sectors x.H) {z : Label} (hz : BoundedLabel c.hbar z) :
    ∃ C : ℝ, (S.jointEnergy c.hbar 1).graphBound 1 (S.expVec (amplitude c.hbar z)) C := by
  have hSpan : S.expVec (amplitude c.hbar z) ∈ S.annularSpan c.hbar :=
    Submodule.subset_span ⟨z, hz, rfl⟩
  have hDomain := (S.joint_power_core c.quantum zero_le_one zero_le_one).1 hSpan
  obtain ⟨u, hu⟩ := graphExists.mp hDomain
  exact ⟨‖u‖, u, hu, le_rfl⟩

private theorem dilate_support_ball {f : Amp} {L R : ℝ} (hL : 0 ≤ L)
    (hf : ∀ k, R < ‖k‖ → f k = 0) {k : Space3} (hk : R < L * ‖k‖) :
    dilate L f k = 0 := by
  have hz : f (L • k) = 0 := hf _ (by rwa [norm_smul, Real.norm_of_nonneg hL])
  funext i
  simp [dilate, hz]

theorem eventually_dilate_lowRegion {z : Label} (hz : BoundedLabel c.hbar z) :
    ∀ᶠ j : ℕ in atTop, ∀ k ∉ lowRegion x, dilate (physicalS j) (amplitude c.hbar z) k = 0 := by
  obtain ⟨R, hR⟩ := hz.2
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hScale : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hScale.eventually (eventually_gt_atTop (R * c.length))] with j hj k hk
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  have hOne : 1 ≤ c.length * ‖k‖ := (le_max_left _ _).trans (le_of_not_gt hk)
  apply dilate_support_ball hS hR
  have hProduct : R * c.length < (physicalS j * ‖k‖) * c.length := calc
    _ < physicalS j := hj
    _ ≤ physicalS j * (c.length * ‖k‖) := le_mul_of_one_le_right hS hOne
    _ = _ := by ring
  exact lt_of_not_ge fun h => hProduct.not_ge (mul_le_mul_of_nonneg_right h hLen.le)

private theorem bounded_jointWeight {g : Amp} (hg : Amplitude g) {R : ℝ} (hR : 0 ≤ R)
    (hBall : ∀ k, R < ‖k‖ → g k = 0) (m : ℕ) :
    Amplitude (weightAmp (jointLabelWeight m) g) ∧
      normAmp (weightAmp (jointLabelWeight m) g) ≤ (1 + R)^m * normAmp g := by
  let w := (Metric.closedBall (0 : Space3) R).indicator (jointLabelWeight m)
  have hMeas : Measurable w :=
    ((by unfold jointLabelWeight; fun_prop : Measurable (jointLabelWeight m))).indicator
      Metric.isClosed_closedBall.measurableSet
  have hOne : weightAmp (fun _ => 1) g = g := by
    funext k i
    simp [weightAmp]
  have hWeight : weightAmp w g = weightAmp (jointLabelWeight m) g := by
    funext k i
    by_cases hk : ‖k‖ ≤ R
    · simp [weightAmp, w, show k ∈ Metric.closedBall (0 : Space3) R by simpa using hk]
    · simp [weightAmp, hBall k (lt_of_not_ge hk)]
  have hMajor (k : Space3) : |w k| ≤ (1 + R)^m * |(1 : ℝ)| := by
    rw [abs_one, mul_one]
    by_cases hk : k ∈ Metric.closedBall (0 : Space3) R
    · simpa only [w, indicator_of_mem hk, jointLabelWeight, abs_of_nonneg (by positivity :
        0 ≤ (1 + ‖k‖)^m)] using pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖)
          (add_le_add le_rfl (by simpa using hk : ‖k‖ ≤ R)) m
    · simp only [w, indicator_of_notMem hk, abs_zero]
      positivity
  simpa only [hWeight, hOne] using
    weightAmp_budget hg hMeas (hOne.symm ▸ hg) (by positivity : 0 ≤ (1 + R)^m) hMajor

theorem boundedLabel_dilate_jointWeights {z : Label} (hz : BoundedLabel c.hbar z) :
    ∃ N ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      let g := dilate L (amplitude c.hbar z)
      Amplitude g ∧ Amplitude (weightAmp (labelWeight 2) g) ∧
        Amplitude (weightAmp (jointLabelWeight 3) g) ∧
        normAmp (weightAmp (jointLabelWeight 3) g) ≤ N := by
  obtain ⟨R, hR⟩ := hz.2
  let f := amplitude c.hbar z
  let R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  refine ⟨(1 + R₀)^3 * normAmp f, mul_nonneg (by positivity) (Real.sqrt_nonneg _), ?_⟩
  intro L hL g
  have hPos := zero_lt_one.trans_le hL
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hg : Amplitude g := dilate_valid hPos hf
  have hBall (k : Space3) (hk : R₀ < ‖k‖) : g k = 0 :=
    dilate_support_ball hPos.le hR
      ((le_max_left _ _).trans_lt (hk.trans_le (le_mul_of_one_le_left (norm_nonneg _) hL)))
  obtain ⟨hW, hN⟩ := bounded_jointWeight hg hR₀ hBall 3
  refine ⟨hg, Geometry.labelWeight_dilate_valid 2 hPos hf (weighted_amplitude_valid 2 c.quantum z),
    hW, ?_⟩
  simpa only [g, normAmp, dilate_pair hPos] using hN

theorem BandReader.insertPacket_dilate_expVec (S : Sectors x.H) {j : ℕ}
    {T : x.H.E →L[ℂ] FrameSpace x.H} (hT : BandReader x S j T) (E : Envelopes)
    {f : Amp} (hf : Amplitude f)
    (hLow : ∀ k ∉ lowRegion x, dilate (physicalS j) f k = 0) :
    insertPacket T E j (S.scaling (physicalS j) (S.expVec f)) =
      (Complex.exp (-pairAmp f f / 2))⁻¹ • S.displacement (dilate (physicalS j) f)
        (insertPacket T E j S.vac) := by
  let g := dilate (physicalS j) f
  have hPos : 0 < physicalS j := by unfold physicalS; positivity
  have hg : Amplitude g := dilate_valid hPos hf
  have hComm : BandCommutes S (lowRegion x) (unitaryOp (S.displacement g)) := by
    intro h hh hHigh v
    exact (exterior_displacement_swap S hh hg hHigh (ae_of_all _ hLow) v).symm
  have hSwap :
      insertPacket T E j (S.displacement g S.vac) =
        S.displacement g (insertPacket T E j S.vac) :=
    DFunLike.congr_fun (hT.insertPacket_commute E hComm).eq.symm S.vac
  have hW : S.displacement g S.vac = Complex.exp (-pairAmp f f / 2) • S.expVec g := by
    change S.displacement g (S.expVec 0) = _
    rw [S.displacement_vac hg, show pairAmp g g = pairAmp f f from dilate_pair hPos f f]
  rw [S.scalingLaw _ hPos _ hf, ← hSwap, hW, map_smul, smul_smul,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

end QG.Scalar.Measurements.Laboratory
