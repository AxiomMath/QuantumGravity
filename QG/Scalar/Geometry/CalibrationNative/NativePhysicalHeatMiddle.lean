import QG.Scalar.Geometry.CalibrationNative.NativeTranslatedHeatBias
import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairOperator
import QG.Scalar.Geometry.CalibrationNative.NativeMeshInputSymbol

/-! The actual physical mode dilation and compact corrected fraction middle. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal InnerProductSpace

namespace QG.Scalar.Geometry.NativePhysicalHeatMiddle

open ScalarModel ScalarModel.BH Boson Recognition NativeAntiWickCoherent NativeHeatCorrection NativeAntiWickBias
open QG.Canonical.BH.FractionSymbol NativePairCoherent
open NativeFractionPairOperator NativeCountPair NativeTranslatedHeatBias

open private dilate_translate_native from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent
open private expVec_eq from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickOperator
open private normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-- Physical length dilation transports the exact orthonormal mesh. -/
def physicalModes (P : DS.Modes) {L : ℝ} (hL : 0 < L) : DS.Modes where
  d := P.d
  b i := dilate L (P.b i)
  valid i := dilate_valid hL (P.valid i)
  ortho i k := (dilate_pair hL (P.b i) (P.b k)).trans (P.ortho i k)

/-- The scaled physical label is exactly the original pre-projection coordinate
at the corresponding stage translation. -/
theorem physical_label (P : DS.Modes) {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0)
    (z : Amp) (a : Space3) :
    r⁻¹ • label (physicalModes P hL) (DS.translate (L • a) (r • dilate L z)) =
      label P (DS.translate a z) := by
  have hMove :
      DS.translate (L • a) (r • dilate L z) =
        (r : ℂ) • dilate L (DS.translate a z) := by
    rw [dilate_translate_native]
    funext x i
    simp only [DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  ext i
  change Fin P.d at i
  change (r⁻¹ : ℝ) • pairAmp (dilate L (P.b i)) (DS.translate (L • a) (r • dilate L z)) =
    pairAmp (P.b i) (DS.translate a z)
  rw [hMove, pair_smul_right, dilate_pair hL, Complex.real_smul, ← mul_assoc]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, one_mul]

/-- The physical compact-symbol middle and the two legs exist on the original
Fock space with their joint sharp count cap. -/
theorem exists_corrected_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {s : Schedule} {j : ℕ}
    (D : Stage s j) {L r cap : ℝ} (hL : 0 < L) (hr : 0 < r) (hc : 0 ≤ cap)
    (B : MeshSpace D.modes → ℝ) (hB : ContDiff ℝ 2 B) (hBC : HasCompactSupport B)
    {M₀ M₂ : ℝ} (hM₀ : ∀ z, ‖B z‖ ≤ M₀)
    (hM₂ : ∀ z, ‖iteratedFDeriv ℝ 2 B z‖ ≤ M₂) :
    let P := physicalModes D.modes hL
    let S := NativeAntiWickOperator.sectors F
    let probe := fun i => dilate L (D.probe i)
    ∃ (M Z : Op H) (A : QG.Scalar.Fields.RegularCutPairAnalysis H (Fin D.count)),
      DS.antiWick (S.fock 1) P (fun w => corrected D.modes B r⁻¹ (r⁻¹ • label P w)) M ∧
      ‖M‖ ≤ M₀ + r⁻¹ ^ 2 * ((D.modes.d : ℝ) / 2 * M₂) ∧
      NativeCountPair.CountPairRealizes S (F.number.P (Iic cap)) r probe A ∧
      Z = NativeTranslatedPairFit.fractionPairOperator M (spatialTranslation S hbar)
        (spatialTranslation_cont S hbar) A ∧ IsSelfAdjoint Z := by
  let probe := fun i => dilate L (D.probe i)
  have hCont (i : Fin D.count) (p : Component) : Continuous (fun k => probe i k p) :=
    continuous_const.mul (((D.probes i).1.2.1 p 0).continuous.comp (continuous_id.const_smul L))
  have hLp (i : Fin D.count) (p : Component) : MemLp (fun k => probe i k p) 2 volume :=
    (dilate_valid hL (D.probes i).1.1).1 p
  have hPoint (i : Fin D.count) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k p, ‖probe i k p‖ ≤ C := by
    obtain ⟨a, b, _, _, hBand⟩ := (D.probes i).1.2.2
    have hC (p : Component) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖probe i k p‖ ≤ C := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Space3) (b / L)).image
        (hCont i p).norm).bddAbove
      refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
      by_cases hk : ‖k‖ ≤ b / L
      · exact (hC ⟨k, mem_closedBall_zero_iff.mpr hk, rfl⟩).trans (le_max_left _ _)
      · have ht : b < ‖L • k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hL.le]
          exact ((div_lt_iff₀ hL).mp (lt_of_not_ge hk)).trans_eq (mul_comm _ _)
        change ‖((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * D.probe i (L • k) p‖ ≤ _
        rw [hBand _ (fun h => (not_le_of_gt ht) h.2)]
        simp
    choose C hC₀ hC using hC
    refine ⟨∑ p, C p, Finset.sum_nonneg fun p _ => hC₀ p, fun k p => ?_⟩
    exact (hC p k).trans (Finset.single_le_sum (fun p _ => hC₀ p) (Finset.mem_univ p))
  choose C hC₀ hC using hPoint
  let E := M₀ + r⁻¹ ^ 2 * ((D.modes.d : ℝ) / 2 * M₂)
  have hE : 0 ≤ E := add_nonneg ((norm_nonneg _).trans (hM₀ 0))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hM₂ 0))))
  have hSymbol (z : MeshSpace D.modes) : |corrected D.modes B r⁻¹ z| ≤ E := by
    have hD := norm_iteratedFDeriv_delta_le D.modes (k := 0) hB z
    rw [norm_iteratedFDeriv_zero] at hD
    change ‖B z - r⁻¹ ^ 2 * delta D.modes B z‖ ≤ E
    refine (norm_sub_le _ _).trans (add_le_add (hM₀ _) ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (hD.trans (mul_le_mul_of_nonneg_left (hM₂ _) (by positivity))) (sq_nonneg _)
  obtain ⟨M, Z, A, hM, hMnorm, hA, hZ, hZadj, _⟩ :=
    NativeFractionPairOperator.exists_with_norm_physical F (physicalModes D.modes hL) hr hc
      (corrected D.modes B r⁻¹) (corrected_contDiff D.modes (k := 0) hB _).continuous
      (corrected_compactSupport D.modes hBC _) hE hSymbol probe C hC₀ hC
      (fun i p => (hCont i p).measurable) hLp
  exact ⟨M, Z, A, hM, hMnorm, hA, hZ, hZadj⟩

/-- Translation of the physical vacuum column has the same normalized Weyl
coefficient as the column with translated label. -/
theorem spatialTranslation_weyl {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (hh : 0 < hbar) {w : Amp} (hw : Amplitude w) (a : Space3) :
    spatialTranslation (NativeAntiWickOperator.sectors F) hbar a (F.D w F.o) =
      F.D (DS.translate a w) F.o := by
  let S := NativeAntiWickOperator.sectors F
  have hColumn {z : Amp} (hz : Amplitude z) :
      F.D z F.o = Complex.exp (-pairAmp z z / 2) • S.expVec z := by
    rw [Fock.o, F.ordinary z 0 hz zero_amplitude, add_zero, expVec_eq F hz]
    simp [pairAmp]
  have ha := translate_valid a hw
  have hPair : pairAmp (DS.translate a w) (DS.translate a w) = pairAmp w w := by
    rw [pair_norm_sq ha, pair_norm_sq hw, normAmp_translate_exact]
  rw [hColumn hw, hColumn ha, map_smul, hPair]
  exact congrArg (_ • ·) (spatialTranslation_exp S hbar hh a hw)

/-- On the uncapped translated physical column the installed middle reads the
normalized Gaussian on the prescribed stage label. -/
theorem physical_uncut_diagonal {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (hh : 0 < hbar) (D : DS.Modes) {L r : ℝ} (hL : 0 < L) (hr : r ≠ 0)
    {B : MeshSpace D → ℝ} {M : Op H}
    (hM : DS.antiWick ((NativeAntiWickOperator.sectors F).fock 1) (physicalModes D hL)
      (fun w => corrected D B r⁻¹ (r⁻¹ • label (physicalModes D hL) w)) M)
    {z : Amp} (hz : Amplitude z) (a : Space3) :
    let S := NativeAntiWickOperator.sectors F
    let u := F.D (r • dilate L z) F.o
    (ev (spatialTranslation S hbar (L • a) u) M).re =
      diagonal D B r⁻¹ (label D (DS.translate a z)) := by
  have hf : Amplitude (r • dilate L z) := amplitude_smul (r : ℂ) (dilate_valid hL hz)
  have ht := translate_valid (L • a) hf
  dsimp only
  rw [spatialTranslation_weyl F hh hf, ← unit_description_column F ht]
  rw [ev, antiWick_coherent_average _ _ hM ht, physical_label D hL hr]
  rfl

end QG.Scalar.Geometry.NativePhysicalHeatMiddle
