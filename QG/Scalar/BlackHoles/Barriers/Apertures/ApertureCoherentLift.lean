import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftGram
import QG.Boson.LabelDensity

/-! The closed one-particle domain of the actual tested aperture modes. -/

noncomputable section

open Filter MeasureTheory Set Finsupp
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers

namespace ApertureCoherentLift

section ClosedSpan

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The closure of finite complex linear combinations of the prescribed columns. -/
def closedSpan (v : ι → X) : Submodule ℂ X :=
  (Submodule.span ℂ (range v)).topologicalClosure

instance [CompleteSpace X] (v : ι → X) : CompleteSpace (closedSpan v) :=
  (Submodule.span ℂ (range v)).isClosed_topologicalClosure.completeSpace_coe

def column (v : ι → X) (i : ι) : closedSpan v :=
  ⟨v i, (Submodule.span ℂ (range v)).le_topologicalClosure (Submodule.subset_span (mem_range_self i))⟩

private def closedCombination (v : ι → X) : (ι →₀ ℂ) →ₗ[ℂ] closedSpan v :=
  (linearCombination ℂ v).codRestrict (closedSpan v) fun a => by
    apply Submodule.le_topologicalClosure
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ a

private theorem closedCombination_dense (v : ι → X) : DenseRange (closedCombination v) := by
  apply Subtype.dense_iff.mpr
  rw [← Set.range_comp]
  change (closedSpan v : Set X) ⊆ closure (range (linearCombination ℂ v))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination, closedSpan, Submodule.topologicalClosure_coe]

private theorem closedCombination_single (v : ι → X) (i : ι) :
    closedCombination v (single i 1) = column v i := by
  apply Subtype.ext
  exact (linearCombination_single _ _ _).trans (one_smul _ _)

theorem column_total (v : ι → X) : QG.Recognition.Total (column v) := by
  have h : linearCombination ℂ (column v) = closedCombination v := by
    apply Finsupp.lhom_ext
    intro i z
    rw [← smul_single_one i z, map_smul, map_smul, closedCombination_single,
      linearCombination_single, one_smul]
  change DenseRange (linearCombination ℂ (column v))
  rw [h]
  exact closedCombination_dense v

/-- Equal complex Gram kernels extend even when the prescribed columns have nontrivial linear relations. -/
def closedSpanIsometry {v : ι → X} {w : ι → Y} (h : Matrix.gram ℂ v = Matrix.gram ℂ w) :
    closedSpan v →ₗᵢ[ℂ] Y :=
  (linearCombination ℂ w).extendOfIsometry (closedCombination_dense v)
    fun a => show ‖linearCombination ℂ w a‖ = ‖closedCombination v a‖ from
      (QG.Registration.combination_norm h a).symm

private theorem closedSpanIsometry_combination {v : ι → X} {w : ι → Y}
    (h : Matrix.gram ℂ v = Matrix.gram ℂ w) (a : ι →₀ ℂ) :
    closedSpanIsometry h (closedCombination v a) = linearCombination ℂ w a :=
  LinearMap.extendOfIsometry_eq (e := closedCombination v) _ _ _ a

theorem closedSpanIsometry_column {v : ι → X} {w : ι → Y}
    (h : Matrix.gram ℂ v = Matrix.gram ℂ w) (i : ι) :
    closedSpanIsometry h (column v i) = w i := by
  rw [← closedCombination_single, closedSpanIsometry_combination,
    linearCombination_single, one_smul]

theorem closedSpanIsometry_inner_zero [CompleteSpace X] {v : ι → X} {w : ι → Y}
    (h : Matrix.gram ℂ v = Matrix.gram ℂ w) {y : Y} (hy : ∀ i, ⟪w i, y⟫_ℂ = 0)
    (x : closedSpan v) : ⟪closedSpanIsometry h x, y⟫_ℂ = 0 := by
  let U := (closedSpanIsometry h).toContinuousLinearMap
  have hz : U.adjoint y = 0 := by
    apply QG.Recognition.eqByTotal (column_total v)
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪closedSpanIsometry h (column v i), y⟫_ℂ = 0
    rw [closedSpanIsometry_column, hy]
  change ⟪U x, y⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_right]

end ClosedSpan

open private screenSpace_closed from QG.Boson.LabelDensity

/-- The complex one-particle space consists of screened componentwise (L^2) amplitudes. -/
def OneParticle : Submodule ℂ RealFrameAmbient where
  carrier := {v | ∀ᵐ k ∂volume, Screen k (frameRep v k)}
  zero_mem' := by
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  add_mem' := by
    intro v w hv hw
    filter_upwards [hv, hw, frameRep_add v w] with k hv' hw' hk
    rw [hk]
    exact screen_add hv' hw'
  smul_mem' := by
    intro z v hv
    filter_upwards [hv, frameRep_smul z v] with k hv' hk
    rw [hk]
    exact screen_smul z hv'

instance : CompleteSpace OneParticle :=
  screenSpace_closed.completeSpace_coe

def point {f : Amp} (hf : Amplitude f) : OneParticle :=
  ⟨ampLp f, by
    filter_upwards [hf.2, frameRep_ampLp hf] with k hs hk
    exact hk ▸ hs⟩

theorem point_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪point hf, point hg⟫_ℂ = pairAmp f g :=
  ampLp_inner hf hg

theorem rep_valid (v : OneParticle) : Amplitude (frameRep v) :=
  ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp
    (v : RealFrameAmbient), v.property⟩

theorem rep_pair (v w : OneParticle) : pairAmp (frameRep v) (frameRep w) = ⟪v, w⟫_ℂ := by
  have hv : ampLp (frameRep v) = (v : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (rep_valid v))
  have hw : ampLp (frameRep w) = (w : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (rep_valid w))
  rw [← ampLp_inner (rep_valid v) (rep_valid w), hv, hw]
  rfl

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}

abbrev Packet (E : QG.Canonical.Aperture.Family F) (l : Tag) (D : Set ℝ) :=
  incidentPackets l E D

private theorem packet_memLp {D : Set ℝ} (p : Packet E l D) : MemLp p.val.2 2 volume :=
  (p.property.2.1.1 0).continuous.memLp_of_hasCompactSupport p.property.2.1.2.1

private theorem packet_zero_off_positive {D : Set ℝ} (p : Packet E l D) :
    ∀ k, k ∉ Ioi (0 : ℝ) → p.val.2 k = 0 :=
  fun _ hk => image_eq_zero_of_notMem_tsupport (fun hs => hk (p.property.2.1.2.2 hs))

def incidentPoint (H : Harmonics) {D : Set ℝ} (p : Packet E l D) : OneParticle :=
  point (aperture_mode_valid H p.val.1 (packet_memLp p))

abbrev FiveArms := PiLp 2 (fun _ : Fin 5 => OneParticle)

def outputPoint {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u) (p : Packet E l D) :
    FiveArms :=
  WithLp.toLp 2 fun a =>
    point (aperture_flight_armMode_valid (c := c) H p.val.1 L y hM hD hT hy hu (packet_memLp p) a)

theorem packet_gram {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u) :
    Matrix.gram ℂ (incidentPoint H : Packet E l D → OneParticle) =
      Matrix.gram ℂ (outputPoint (c := c) H L y hM hD hT hy hu) := by
  ext p q
  simp only [Matrix.gram_apply, incidentPoint, outputPoint, PiLp.inner_apply, point_inner]
  exact (aperture_flight_armMode_pair (c := c) H p.val.1 q.val.1 L y hM hD hT hpos hy hu
    (packet_memLp p) (packet_memLp q) (packet_zero_off_positive q)).symm

abbrev Tested (H : Harmonics) (l : Tag) (E : QG.Canonical.Aperture.Family F) (D : Set ℝ) :=
  closedSpan (incidentPoint H : Packet E l D → OneParticle)

/-- The unique continuous linear isometry on the tested one-particle closure. -/
def flight {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u) :
    Tested H l E D →ₗᵢ[ℂ] FiveArms :=
  closedSpanIsometry (packet_gram (c := c) H L y hM hD hT hpos hy hu)

theorem flight_column {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u) (p : Packet E l D) :
    flight (c := c) H L y hM hD hT hpos hy hu (column (incidentPoint H) p) =
      outputPoint (c := c) H L y hM hD hT hy hu p :=
  closedSpanIsometry_column (packet_gram (c := c) H L y hM hD hT hpos hy hu) p

/-- Orthogonality to the actual incident-image packets characterizes the entire empty output complement. -/
theorem orthogonal_flight_range {c : Constants} (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
    {D T : Set ℝ} (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ} (hu : workingAge l u)
    {v : FiveArms} (hv : ∀ p, ⟪outputPoint (c := c) H L y hM hD hT hy hu p, v⟫_ℂ = 0)
    (f : Tested H l E D) : ⟪flight (c := c) H L y hM hD hT hpos hy hu f, v⟫_ℂ = 0 :=
  closedSpanIsometry_inner_zero (packet_gram (c := c) H L y hM hD hT hpos hy hu) hv f

end ApertureCoherentLift
end QG.Scalar.Barriers
