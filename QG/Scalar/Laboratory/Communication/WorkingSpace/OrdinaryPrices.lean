import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisUnits
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisWeight
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! Ordinary field and Weyl estimates on one finite family. All
occupation weights and input orders are fixed before any opening date. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Removal Recognition Approximation Fields Canonical.InstalledSupply
open private singleAxis_shift from QG.Scalar.Laboratory.Communication.WorkingSpace.AxisPlane

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

private theorem common_bound (a : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, a i ≤ C := by
  let s := (Finset.univ : Finset ι).image a
  obtain ⟨B,hB⟩ := s.bddAbove
  exact ⟨max 1 B, le_max_left _ _, fun i =>
    (hB (Finset.mem_image_of_mem a (Finset.mem_univ i))).trans (le_max_right _ _)⟩

/-- One domain loss suffices for any of the Stone axes on the same
joint graph. -/
theorem ordinary_field_orders {f : ι → Amp} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (hf : ∀ i, Amplitude (f i)) (hw : ∀ i, WeightedLabel (f i)) (Φ : Amp → Spectrum H)
    (hs : ∀ g, Amplitude g → Stone (Φ g) (fun t => S.displacement (t • g))) :
    PlanePrice.FieldOrders (S.jointEnergy h 1) (fun i => Φ (f i)) := by
  let E := S.jointEnergy h 1
  have hE := S.jointScale hh zero_le_one
  intro m
  obtain ⟨C, _, h⟩ := ordinary_linear_graph_on_scale S hh hE m
  obtain ⟨B, hB, hb⟩ := common_bound (fun i => C * normAmp (weightAmp (labelWeight (m+1)) (f i)))
  refine ⟨m+1, Nat.le_succ _, B, hB, ?_⟩
  rintro i v b ⟨z, hz, hn⟩
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := h (hf i) (hw i _) (hs _ (hf i))
  have hv := (graphInverse_iff hE.nonnegative (m+1) v z).mp hz
  rw [Nat.add_comm, graphInverse_add hE.nonnegative] at hv
  refine ⟨T (graphInverse E m z), by rw [hv]; exact hT _, U z,
    (graphInverse_iff hE.nonnegative m _ _).mpr (hTU z), ?_⟩
  exact (U.le_opNorm z).trans
    (mul_le_mul (hU.trans (hb i)) hn (norm_nonneg _) (zero_le_one.trans hB))

private theorem finite_displacement_price {Z : Type} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (m : ℕ) (f : ι → Z → Amp) (u : Z → ℝ) (hu : ∀ z, 0 ≤ u z)
    (a : ι → ℝ) (hf : ∀ i z, Amplitude (f i z))
    (hw : ∀ i z, Amplitude (weightAmp (labelWeight (m+2)) (f i z)) ∧
      normAmp (weightAmp (labelWeight (m+2)) (f i z)) ≤ u z * a i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i z, RowPrice (S.jointEnergy h 1) m m
      (C * (1 + u z) ^ (2*m)) (unitaryOp (S.displacement (f i z))) := by
  obtain ⟨A, hA, ha⟩ := common_bound a
  obtain ⟨K, hK, hW⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S hh m
  have hA₀ := zero_le_one.trans hA
  refine ⟨max 1 ((K * A^2)^m), le_max_left _ _, ?_⟩
  intro i z v b hv
  obtain ⟨w, hG, hb⟩ := hv
  obtain ⟨hw', hN⟩ := hw i z
  have hN₀ : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) (f i z)) := Real.sqrt_nonneg _
  have hPrice : 1 + normAmp (weightAmp (labelWeight (m+2)) (f i z)) ≤ A * (1 + u z) := by
    rw [mul_add, mul_one, mul_comm A]
    exact add_le_add hA (hN.trans (mul_le_mul_of_nonneg_left (ha i) (hu z)))
  refine PlanePrice.bound_enlarge (hW (hf i z) hw' hG) ?_
  calc
    _ ≤ (K * (A * (1 + u z))^2)^m * b := by gcongr
    _ = (K * A^2)^m * (1 + u z)^(2*m) * b := by rw [mul_pow A, ← mul_assoc, mul_pow, pow_mul]
    _ ≤ _ := by have := hu z; have := (norm_nonneg _).trans hb; gcongr; exact le_max_right _ _

theorem ordinary_line_prices {f : ι → Amp} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (hf : ∀ i, Amplitude (f i)) (hw : ∀ i, WeightedLabel (f i)) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ i (a : ℝ), RowPrice (S.jointEnergy h 1) m m
      (C * (1 + |a|) ^ d) (unitaryOp (S.displacement (a • f i))) := by
  let w := labelWeight (m+2)
  refine ⟨2*m, finite_displacement_price S hh m (fun i (a : ℝ) => a • f i) abs abs_nonneg
    (fun i => normAmp (weightAmp w (f i))) (fun i a => line_valid (hf i) a) ?_⟩
  intro i a
  have he : weightAmp w (a • f i) = (a : ℂ) • weightAmp w (f i) := by
    funext k j
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  change Amplitude (weightAmp w _) ∧ normAmp (weightAmp w _) ≤ _
  rw [he]
  have hi := hw i (m+2)
  have hu := amplitude_smul (a : ℂ) hi
  refine ⟨hu, ?_⟩
  rw [← ampLp_norm hu, ampLp_smul _ hi, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ampLp_norm hi]

/-- The elementary occupation estimates use the supplied columns,
including their multiplicity space. -/
theorem ordinary_unit_prices (S : Sectors x.H) {h : ℝ} (hh : 0 < h)
    (Φ : Amp → Spectrum x.H)
    (hs : ∀ g, Amplitude g → Stone (Φ g) (fun t => S.displacement (t • g)))
    {q p : ι → Amp} (hShift : Shift q p)
    (hw : ∀ i, WeightedLabel (q i) ∧ WeightedLabel (p i))
    (D : Columns x.H (ι → ℕ))
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Φ (q i)) (Φ (p i)) i)
    (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ OccupationSeries.UnitPrices (S.jointEnergy h 1) D m d C := by
  let w := labelWeight (m+2)
  let f (i : ι) := planeAmp (fun _ : Fin 1 => q i) (fun _ : Fin 1 => p i)
  obtain ⟨C, hC, hR⟩ := finite_displacement_price S hh m f (fun z => ‖z‖) norm_nonneg
    (fun i => normAmp (weightAmp w (q i)) + normAmp (weightAmp w (p i)))
    (fun i => planeAmp_valid (singleAxis_shift hShift i))
    (fun i => axisPlane_weightedAmp w ((hw i).1 _) ((hw i).2 _))
  obtain ⟨G, hG, hUnits⟩ := axisOccupation_unitPrices (2*m)
  exact ⟨_, _, one_le_pow₀ (one_le_mul_of_one_le_of_one_le hG hC),
    hUnits (x := x) _ (S.joint_nonnegative hh zero_le_one) m C hC S.displacement Φ hs
      (fun h => ⟨ordinaryPlane S h, fun _ => rfl⟩) hShift D hL hR⟩

end QG.Scalar.Measurements.Laboratory
