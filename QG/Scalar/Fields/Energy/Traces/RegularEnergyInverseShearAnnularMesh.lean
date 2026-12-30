import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularPreparation
import QG.Scalar.Geometry.Flow.TangentLaws

/-! Completed energy coordinates of the fixed annular preparation on the
original full coherent mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum)

open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws
open private modeVector_pair modeVector_valid from QG.Scalar.Fields.Energy.Traces.RegularCoherentProjection
open private regularEnergyRepresent from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularShift

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private def taperedDilatedEnergy {s : Schedule} {j : ℕ} (S : Stage s j)
    (L : ℝ) : Amp →ₗ[ℝ] Amp where
  toFun f := dilatedEnergy L (toEnergy units (weightedAmp f fun k => S.taper ‖k‖))
  map_add' f g := by
    funext k i
    simp only [dilatedEnergy, toEnergy, weightedAmp, Pi.add_apply, smul_add]
    simp only [mul_add]
  map_smul' t f := by
    funext k i
    simp only [dilatedEnergy, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      RingHom.id_apply]
    ring

private theorem taperedDilatedEnergy_congr {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) {f g : Amp} (h : f =ᵐ[volume] g) :
    taperedDilatedEnergy S L f =ᵐ[volume] taperedDilatedEnergy S L g := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h]
    with k hk
  funext i
  simp [taperedDilatedEnergy, dilatedEnergy, toEnergy, weightedAmp, hk]

private theorem taperedDilatedEnergy_xNorm_le {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (m : ℕ)
    {f : Amp} (hf : Amplitude f) :
    let b := s.band j
    let A := Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b)
    X m (taperedDilatedEnergy S L f) ∧
      xNorm m (taperedDilatedEnergy S L f) ≤ (Real.sqrt L * (max 1 L⁻¹) ^ m * A) * normAmp f := by
  let W (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  let B := Real.sqrt (1 + (s.band j)^2) ^ m * Real.sqrt (units.hbar * s.band j)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTaper : Continuous S.taper := by
    have h : Continuous (fun t => 1 - (1 - S.taper t)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hW : Measurable W := by unfold W bracket; fun_prop
  have hBound (k : Space3) : |W k| ≤ B * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases h : s.band j ≤ ‖k‖
    · have he : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ h]
      simp only [W, he, mul_zero, abs_zero]
      exact hB
    · have hh := le_of_not_ge h
      have ht := taper_interval S ‖k‖
      have hb : bracket k ≤ Real.sqrt (1 + (s.band j)^2) :=
        Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hh 2) _)
      have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh units.quantum.le)
      have hRootTaper := (mul_le_of_le_one_right (Real.sqrt_nonneg (units.hbar * ‖k‖)) ht.2).trans hRoot
      have hW₀ : 0 ≤ W k :=
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) ht.1)
      rw [abs_of_nonneg hW₀]
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb m) hRootTaper
        (mul_nonneg (Real.sqrt_nonneg _) ht.1) (by positivity)
  have h0 : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hF : X 0 f := by
    unfold X
    rw [h0]
    exact hf
  let y := toEnergy units (weightedAmp f fun k => S.taper ‖k‖)
  have he : xWeight m y = weightedAmp f W := by
    funext k
    simp only [y, xWeight, toEnergy, weightedAmp, W, smul_smul]
  have hAmp := weighted_amplitude_of_X hF hW hBound
  have hy : X m y := by
    unfold X
    rw [he]
    exact hAmp.1
  have hb : xNorm m y ≤ B * normAmp f := by
    rw [xNorm, he]
    simpa only [xNorm, h0] using hAmp.2
  obtain ⟨hD, hd⟩ := dilatedEnergy_X_of_pos hL hy
  exact ⟨hD, hd.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
    dsimp [B]
    ring))⟩

private theorem taperedDilatedEnergy_bound {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      X m (taperedDilatedEnergy S L f) ∧
        ‖coordinates m (taperedDilatedEnergy S L f)‖ ≤ C * normAmp f := by
  refine ⟨Real.sqrt L * (max 1 L⁻¹) ^ m *
    (Real.sqrt (1 + (s.band j) ^ 2) ^ m * Real.sqrt (units.hbar * s.band j)),
    by positivity, fun hf => ?_⟩
  obtain ⟨hX, hNorm⟩ := taperedDilatedEnergy_xNorm_le S hL m hf
  exact ⟨hX, (coordinates_norm_le_xNorm hX).trans hNorm⟩

private theorem compactScale_pos {H L : ℝ} (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) :
    0 < L :=
  (inv_pos.mpr (zero_lt_one.trans_le hH)).trans_le hL.1

private theorem compactScale_inv {H L : ℝ} (hH : 1 ≤ H) (hL : L ∈ Icc H⁻¹ H) :
    L⁻¹ ∈ Icc H⁻¹ H := by
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  exact ⟨inv_anti₀ (compactScale_pos hH hL) hL.2,
    by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hH₀) hL.1⟩

private theorem compactScale_fourier_loss {H L : ℝ} (hH : 1 ≤ H)
    (hL : L ∈ Icc H⁻¹ H) (m : ℕ) :
    Real.sqrt L * (max 1 L⁻¹) ^ m ≤ Real.sqrt H * H ^ m :=
  mul_le_mul (Real.sqrt_le_sqrt hL.2)
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le hH (compactScale_inv hH hL).2) m)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (Real.sqrt_nonneg _)

private theorem compactScale_sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private def regularEnergyTaperedConfiguration {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (m : ℕ) : ↥realFrameSpace →L[ℝ] Phase := by
  let T : ↥realFrameSpace →ₗ[ℝ] Phase :=
    { toFun := fun u => coordinates m (taperedDilatedEnergy S L (configuration u))
      map_add' := fun u v => by
        obtain ⟨_, _, H⟩ := taperedDilatedEnergy_bound S hL m
        rw [tangent_coordinates_congr m (taperedDilatedEnergy_congr S hL (config_add u v)),
          map_add, coordinates_add (H (config_valid u)).1 (H (config_valid v)).1]
      map_smul' := fun t u => by
        obtain ⟨_, _, H⟩ := taperedDilatedEnergy_bound S hL m
        have he : (t : ℂ) • configuration u = t • configuration u := by
          funext k i
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [tangent_coordinates_congr m (taperedDilatedEnergy_congr S hL
          ((config_smul t u).trans (.of_eq he))), map_smul, coordinates_smul t (H (config_valid u)).1]
        rfl }
  let C := (taperedDilatedEnergy_bound S hL m).choose
  exact T.mkContinuous C fun u => by
    have he : normAmp (configuration u) = ‖u‖ := by
      rw [normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    exact ((taperedDilatedEnergy_bound S hL m).choose_spec.2 (config_valid u)).2.trans_eq
      (congrArg (C * ·) he)

private theorem regularEnergyShift_sum {ι : Type*} (s : Finset ι) {f : ι → Amp}
    (hf : ∀ i, Amplitude (f i)) : shift (∑ i ∈ s, f i) = ∑ i ∈ s, shift (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs := amplitudeSum s (fun j _ => hf j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, shift_add (hf i) hs, ih]

private theorem regularEnergyMode_smul_split (t : ℂ) (f : Amp) :
    t • f = t.re • f + t.im • (Complex.I • f) := by
  funext k i
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  calc
    _ = ((t.re : ℂ) + (t.im : ℂ) * Complex.I) * f k i :=
      congrArg (· * f k i) (Complex.re_add_im t).symm
    _ = _ := by ring

private theorem regularEnergyMode_real_smul_valid (t : ℝ) {v : Amp} (hv : Amplitude v) :
    Amplitude (t • v) := by
  simpa only [Complex.coe_smul] using amplitude_smul (t : ℂ) hv

private theorem regularEnergyShift_smul_real (t : ℝ) {v : Amp} (hv : Amplitude v) :
    shift (t • v) = t • shift v := by
  simpa only [Complex.coe_smul] using shift_smul t hv

private theorem regularEnergyModes_shift_contDiff (P : DS.Modes) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin P.d) => shift (P.vector z)) := by
  have he (z : EuclideanSpace ℂ (Fin P.d)) : shift (P.vector z) =
      ∑ i, ((z i).re • shift (P.b i) + (z i).im • shift (Complex.I • P.b i)) := by
    rw [DS.Modes.vector, regularEnergyShift_sum _ (fun i => amplitude_smul _ (P.valid i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [regularEnergyMode_smul_split, shift_add (regularEnergyMode_real_smul_valid _ (P.valid i))
      (regularEnergyMode_real_smul_valid _ (amplitude_smul _ (P.valid i))),
      regularEnergyShift_smul_real _ (P.valid i),
      regularEnergyShift_smul_real _ (amplitude_smul _ (P.valid i))]
  simp_rw [he]
  exact ContDiff.sum fun i _ => by
    let π := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin P.d => ℂ) i).restrictScalars ℝ
    exact ((Complex.reCLM.comp π).contDiff.smul contDiff_const).add
      ((Complex.imCLM.comp π).contDiff.smul contDiff_const)

private theorem regularEnergyModes_linear_contDiff {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (m : ℕ) (P : DS.Modes) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin P.d) =>
      coordinates m (taperedDilatedEnergy S L (P.vector z))) := by
  obtain ⟨_, _, H⟩ := taperedDilatedEnergy_bound S hL m
  let T := taperedDilatedEnergy S L
  have he (z : EuclideanSpace ℂ (Fin P.d)) :
      coordinates m (T (P.vector z)) =
        ∑ i, ((z i).re • coordinates m (T (P.b i)) +
          (z i).im • coordinates m (T (Complex.I • P.b i))) := by
    rw [DS.Modes.vector, map_sum, (coordinates_sum Finset.univ
      (fun i => (H (amplitude_smul (z i) (P.valid i))).1)).2.1]
    apply Finset.sum_congr rfl
    intro i _
    rw [regularEnergyMode_smul_split, map_add, map_smul, map_smul,
      coordinates_add (x_smul _ (H (P.valid i)).1)
        (x_smul _ (H (amplitude_smul Complex.I (P.valid i))).1),
      coordinates_smul _ (H (P.valid i)).1,
      coordinates_smul _ (H (amplitude_smul Complex.I (P.valid i))).1]
  change ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin P.d) => coordinates m (T (P.vector z)))
  simp_rw [he]
  exact ContDiff.sum fun i _ => by
    let π := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin P.d => ℂ) i).restrictScalars ℝ
    exact ((Complex.reCLM.comp π).contDiff.smul contDiff_const).add
      ((Complex.imCLM.comp π).contDiff.smul contDiff_const)

private theorem regularEnergyAnnularRiesz_contDiff {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : RealTrilinear E) (a : ℝ) :
    ContDiff ℝ ∞ (fun u : E => regularEnergyRepresent (a • A u u)) := by
  have hA : ContDiff ℝ ∞ (fun u : E => A u u) := A.contDiff.clm_apply contDiff_id
  have h : ContDiff ℝ ∞ (fun u : E => a • A u u) := (contDiff_const (c := a)).smul hA
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp h

/-- For the literal fixed-annulus inverse shear, taper and active dilation,
the completed energy coordinates are smooth on the entire installed mesh.
Every input belongs to the original smooth energy class. -/
theorem regularEnergyAnnularInverse_mesh_coordinates_of_pos {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : 0 < L) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
        (S.project (S.modes.vector p)))
    (∀ p, SmoothEnergy (y p)) ∧ ∀ m : ℕ, ContDiff ℝ ∞ (fun p => coordinates m (y p)) := by
  intro y
  let P := S.modes
  let M := regularEnergyMeshCoordinates P S.mesh
  have hm (p : EuclideanSpace ℂ (Fin P.d)) : S.project (P.vector p) = P.vector (M p) := by
    change meshProject P S.mesh (P.vector p) = _
    unfold meshProject
    simp_rw [modeVector_pair P]
    rfl
  refine ⟨fun p => regularEnergyAnnularInverse_smoothEnergy_of_pos S A hL
    (by rw [hm]; exact modeVector_valid P (M p)), fun m => ?_⟩
  let T := taperedDilatedEnergy S L
  let G := regularEnergyTaperedConfiguration S hL m
  obtain ⟨_, _, H⟩ := taperedDilatedEnergy_bound S hL m
  have he (p : EuclideanSpace ℂ (Fin P.d)) : coordinates m (y p) =
      coordinates m (T (P.vector (M p))) -
        G (regularEnergyAnnularRiesz A (shift (P.vector (M p))) (shift (P.vector (M p)))) := by
    have hz := modeVector_valid P (M p)
    have hs := regularEnergyAnnularShift_valid A (P.vector (M p))
    change coordinates m (T (regularEnergyAnnularInverse A (S.project (P.vector p)))) = _
    rw [hm, regularEnergyAnnularInverse, map_sub, coordinates_sub (H hz).1 (H hs).1]
    congr 1
    exact tangent_coordinates_congr m
      (taperedDilatedEnergy_congr S hL (regularEnergyAnnularShift_rep A (P.vector (M p))))
  simp_rw [he]
  let N := M.restrictScalars ℝ
  have hS := (regularEnergyModes_shift_contDiff P).comp N.contDiff
  have hR : ContDiff ℝ ∞ (fun p : EuclideanSpace ℂ (Fin P.d) =>
      regularEnergyAnnularRiesz A (shift (P.vector (M p))) (shift (P.vector (M p)))) := by
    exact (regularEnergyAnnularRiesz_contDiff (E := ↥realFrameSpace) A.form
      (3 / units.hbar)).comp hS
  exact ((regularEnergyModes_linear_contDiff S hL m P).comp N.contDiff).sub
    (G.contDiff.comp hR)

theorem regularEnergyAnnularInverse_mesh_coordinates {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
        (S.project (S.modes.vector p)))
    (∀ p, SmoothEnergy (y p)) ∧ ∀ m : ℕ, ContDiff ℝ ∞ (fun p => coordinates m (y p)) :=
  regularEnergyAnnularInverse_mesh_coordinates_of_pos S A ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1)

end QG.Scalar.Fields
