import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsStageMargin
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeRotationCover

/-! Pass the strict free margin to the closure of the native coherent labels. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  QG.Scalar.Geometry.DifferenceProof
open ScalarModel.BH (Schedule active r units)

open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private native_fractionGerm_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialMeshScalarCalibration
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

theorem regularEnergyPrepared_coordinates_translate_continuous {m : ℕ} {w : Amp}
    (hw : X m w) : Continuous (fun a : Space3 => coordinates m (DS.translate a w)) := by
  apply continuous_pi fun i => ?_
  let P : EuclideanSpace ℂ Component →L[ℂ] ℂ :=
    PiLp.proj (𝕜 := ℂ) 2 (fun _ : Component => ℂ) i
  have h (a : Space3) : P.compLpL (μ := (volume : Measure Space3)) (p := 2)
        (ampLp (DS.translate a (xWeight m w))) = coordinates m (DS.translate a w) i := by
    apply Lp.ext
    have hX := X_translate hw a
    rw [coordinates, dite_eq_left (hX.1 i)]
    filter_upwards [P.coeFn_compLpL (ampLp (DS.translate a (xWeight m w))),
      frameRep_ampLp (amplitude_translated hw a), (hX.1 i).coeFn_toLp] with k hP hFrame hCoord
    rw [hP, hCoord]
    have hv := congrFun hFrame i
    change (ampLp (DS.translate a (xWeight m w)) k) i = _ at hv
    change (ampLp (DS.translate a (xWeight m w)) k) i = _
    rw [hv]
    simp only [DS.translate, xWeight, weightedAmp, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  simp_rw [← h]
  exact (P.compLpL (μ := (volume : Measure Space3)) (p := 2)).continuous.comp
    (ampLp_translate_continuous hw)

/-- Closing the original coherent labels preserves an order-six margin
with a strict reserve, as long as the available entrances range over a
compact family of physical Fourier coordinates. -/
theorem regularEnergyPrepared_closure_margin {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    (centre : ι → Amp) (hcentre : ∀ i, X 6 (centre i))
    (hc : Continuous (fun i => coordinates 6 (centre i)))
    {K₀ : Set (EuclideanSpace ℂ (Fin S.modes.d))} {e₀ e : ℝ} (he : e₀ < e) :
    let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
      (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
        (S.project (S.modes.vector p)))
    (∀ p ∈ K₀, ∃ i, xNorm 6 (y p - centre i) ≤ e₀) →
    ∀ p ∈ closure K₀, ∃ i, xNorm 6 (y p - centre i) < e := by
  intro y hMargin
  obtain ⟨hy, hcoord⟩ := regularEnergyAnnularInverse_mesh_coordinates S D hL
  let B := {q : EuclideanSpace ℂ (Fin S.modes.d) × ι |
    phaseXTwo (coordinates 6 (y q.1) - coordinates 6 (centre q.2)) ≤ e₀}
  have hB : IsClosed B := isClosed_le (phaseXTwo_continuous.comp
    (((hcoord 6).continuous.comp continuous_fst).sub (hc.comp continuous_snd))) continuous_const
  have heq (p : EuclideanSpace ℂ (Fin S.modes.d)) (i : ι) :
      phaseXTwo (coordinates 6 (y p) - coordinates 6 (centre i)) = xNorm 6 (y p - centre i) := by
    rw [← coordinates_sub (hy p 6) (hcentre i), phaseXTwo, ← xNorm_sq (x_sub (hy p 6) (hcentre i)),
      Real.sqrt_sq (xNorm_nonneg _ _)]
  have hSub : K₀ ⊆ Prod.fst '' B := by
    intro p hp
    obtain ⟨i, hi⟩ := hMargin p hp
    refine ⟨(p,i), ?_, rfl⟩
    change phaseXTwo (coordinates 6 (y p) - coordinates 6 (centre i)) ≤ e₀
    rwa [heq]
  intro p hp
  obtain ⟨⟨_,i⟩, hi, rfl⟩ := closure_minimal hSub (isClosedMap_fst_of_compactSpace B hB) hp
  change phaseXTwo (coordinates 6 (y _) - coordinates 6 (centre i)) ≤ e₀ at hi
  rw [heq] at hi
  exact ⟨i, hi.trans_lt he⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Every fixed finite annular chart admits a positive closed parameter
ball inside a prescribed full Lebesgue Fourier width at the active stage. -/
theorem regularEnergyPrepared_native_parameter_ball (A : Continuation g J) (t : ℝ)
    {R : ℝ} {j : ℕ} (hR : active R j) {m : ℕ} (v : Fin m → Amp)
    (hv : ∀ i, Annular (v i)) {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), η ≤ η₀ ∧ ∀ p ∈ closedBall (0 : Fin m → ℝ) η,
      let z := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
      Amplitude z ∧ normAmp (z - native R j (A.y t)) ≤ ε := by
  let z (p : Fin m → ℝ) := native R j (A.y t + ∑ i, p i • toEnergy units (v i))
  let w (i : Fin m) := native R j (toEnergy units (v i))
  have hz (p : Fin m → ℝ) : Amplitude (z p) :=
    native_fractionGerm_amplitude hR (A.lift t).2.2.1 hv p
  have h0 : z 0 = native R j (A.y t) := by simp [z]
  have hw (i : Fin m) : Amplitude (w i) := by
    have hzero : Amplitude (toAmp units (0 : Amp)) := by
      have heq : toAmp units (0 : Amp) = 0 := by
        funext k a
        simp [toAmp, weightedAmp]
      rw [heq]
      exact zero_amplitude
    simpa only [w, Fin.sum_univ_one, one_smul, zero_add] using
      native_fractionGerm_amplitude hR hzero (v := fun _ : Fin 1 => v i) (fun _ => hv i) (fun _ => 1)
  have he (p : Fin m → ℝ) : ampLp (z p) = ampLp (z 0) + ∑ i, (p i : ℂ) • ampLp (w i) := by
    have ha : z p = z 0 + ∑ i, p i • w i := by
      rw [h0]
      exact regularEnergyNative_affine _ _ _ _ _
    have hi (i : Fin m) : Amplitude (p i • w i) := amplitudeReal _ (hw i)
    rw [ha, ampLp_add (hz 0) (amplitudeSum _ fun i _ => hi i), ampLp_sum _ _ hi]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ampLp_smul (p i) (hw i)
  have hc : Continuous (fun p => ampLp (z p)) := by
    rw [funext he]
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const)
  have hNear := ((ampLp_tendsto hz (hz 0)).mp hc.continuousAt).eventually (Iio_mem_nhds hε)
  obtain ⟨ρ, hρ, hρNear⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let η := min η₀ (ρ/2)
  have hη : 0 < η := lt_min hη₀ (half_pos hρ)
  refine ⟨η, hη, min_le_left _ _, fun p hp => ⟨hz p, ?_⟩⟩
  have hpρ := (closedBall_subset_ball (half_lt_self hρ))
    (closedBall_subset_closedBall (min_le_right η₀ (ρ/2)) hp)
  rw [← h0]
  exact (hρNear p hpρ).le

/-- The closure of any collection of the stated native coherent labels
has a finite translated order-six cover with nested radii. The coordinate
closure, mesh and free preparation are kept throughout. -/
theorem regularEnergyPrepared_native_closure_finite_apertures (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hNative : ∀ j z, (S j).project z = nativeRadialPhysicalProject s j z)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hhi : lo ≤ hi)
    {T e : ℝ} (he : 0 < e) :
    ∀ᶠ j : ℕ in atTop, ∀ R, active R j →
      let L := R / r j
      let y := fun p : EuclideanSpace ℂ (Fin (S j).modes.d) => dilatedEnergy L⁻¹
        (regularEnergyInverseShearPrepare (S j) (regularEnergyAnnularInverse D)
          ((S j).project ((S j).modes.vector p)))
      let centre := fun a : closedBall (0 : Space3) T => DS.translate (L⁻¹ • a.val) (A.y t)
      ∀ K₀ : Set (EuclideanSpace ℂ (Fin (S j).modes.d)), IsCompact (closure K₀) →
        (∀ p ∈ K₀, ∃ a : closedBall (0 : Space3) T, ∃ z : Amp,
          Amplitude z ∧ normAmp (z - native R j (A.y t)) ≤ 1 / s.band j ^ (9 : ℕ) ∧
          p = WithLp.toLp 2 (fun i => pairAmp ((S j).modes.b i) (DS.translate a.val z))) →
        ∃ F : Finset (closedBall (0 : Space3) T),
          closure K₀ ⊆ ⋃ a ∈ F, {p | xNorm 6 (y p - centre a) < e / 2} ∧
          ∀ a : closedBall (0 : Space3) T,
            IsOpen {p | xNorm 6 (y p - centre a) < e} ∧
            closure {p | xNorm 6 (y p - centre a) < e / 2} ⊆
              {p | xNorm 6 (y p - centre a) < e} := by
  filter_upwards [regularEnergyPrepared_native_full_eventual_margin A t S hNative D hlo hhi T
    (show 0 < e / 4 by positivity)] with j hMargin R hR
  intro L y centre K₀ hK₀ hLabels
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 1/4).trans_le (active_ratio R j hR).1
  have hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    obtain ⟨hl, hu⟩ := active_ratio R j hR
    constructor
    · rw [← one_div, le_div_iff₀ hLpos]
      linarith only [hu]
    · rw [← one_div, div_le_iff₀ hLpos]
      linarith only [hl]
  have hcentre (a : closedBall (0 : Space3) T) : X 6 (centre a) :=
    X_translate ((A.lift t).2.1 6) _
  have hc : Continuous (fun a => coordinates 6 (centre a)) :=
    (regularEnergyPrepared_coordinates_translate_continuous ((A.lift t).2.1 6)).comp
      (continuous_const (y := L⁻¹) |>.smul continuous_subtype_val)
  have hOpen (radius : ℝ) (a : closedBall (0 : Space3) T) :
      IsOpen {p | xNorm 6 (y p - centre a) < radius} :=
    isOpen_lt (regularEnergyPrepared_xNorm_continuous (S j) D hL 6 (hcentre a)) continuous_const
  let _ : CompactSpace (closedBall (0 : Space3) T) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCover := regularEnergyPrepared_closure_margin (S j) D hL centre hcentre hc
    (K₀ := K₀) (show e / 4 < e / 2 by linarith) (by
      intro p hp
      obtain ⟨a, z, hz, hnear, rfl⟩ := hLabels p hp
      have ha : ‖a.val‖ ≤ T := by simpa only [mem_closedBall, dist_zero_right] using a.property
      exact ⟨a, (hMargin R hR a.val ha z hz hnear).le⟩)
  let U (a : closedBall (0 : Space3) T) := {p | xNorm 6 (y p - centre a) < e / 2}
  obtain ⟨F, hF⟩ := hK₀.elim_finite_subcover U (hOpen _) (fun p hp => mem_iUnion.mpr (hCover p hp))
  refine ⟨F, hF, fun a => ⟨hOpen _ _, ?_⟩⟩
  have hClosed : IsClosed {p | xNorm 6 (y p - centre a) ≤ e / 2} :=
    isClosed_le (regularEnergyPrepared_xNorm_continuous (S j) D hL 6 (hcentre a)) continuous_const
  intro p hp
  have h := closure_minimal (show U a ⊆ {p | xNorm 6 (y p - centre a) ≤ e / 2} from
    fun p h => show xNorm 6 (y p - centre a) ≤ e / 2 from le_of_lt h) hClosed hp
  exact (show xNorm 6 (y p - centre a) ≤ e / 2 from h).trans_lt (half_lt_self he)

end QG.Scalar.Fields
