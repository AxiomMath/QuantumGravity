import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshSpecies

/-! The complete Cartesian compression is contractive in Fourier Lebesgue L², including its
TT part. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Boson.TensorTests QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

/-- The matrix action is independent of the choice of orthonormal
coordinates representing the retained columns, on Fourier amplitudes. -/
theorem radialMeshCoordinate_project_eq_rankOne {ι : Type} [Fintype ι] {v : ι → Amp}
    (C : RadialMeshCoordinates v) {z : Amp} (hz : Amplitude z) :
    meshProject C.modes (radialMeshGram C.coordinate) z = ∑ q, pairAmp (v q) z • v q := by
  let E := C.modes
  let c := C.coordinate
  have hPair (q : ι) : pairAmp (v q) z = ∑ i, conj (c q i) * pairAmp (E.b i) z := by
    have ha (i : Fin E.d) := amplitude_smul (c q i) (E.valid i)
    rw [C.exactMode q, ← ampLp_inner (amplitude_sum _ Finset.univ (fun i _ => ha i)) hz,
      ampLp_sum _ _ ha, sum_inner]
    simp only [ampLp_smul _ (E.valid _), inner_smul_left, ampLp_inner (E.valid _) hz]
    rfl
  have hCoeff (i : Fin E.d) :
      ((radialMeshGram c).mulVec (fun l => pairAmp (E.b l) z)) i =
        ∑ q, c q i * pairAmp (v q) z := by
    simp only [Matrix.mulVec, dotProduct, radialMeshGram, hPair, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  funext k a
  change (∑ i, (((radialMeshGram c).mulVec (fun l => pairAmp (E.b l) z)) i) • E.b i) k a = _
  simp only [hCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ q, pairAmp (v q) z * v q k a) =
      ∑ q, ∑ i, pairAmp (v q) z * (c q i * E.b i k a) by
    refine Finset.sum_congr rfl fun q _ => ?_
    have he : v q k a = ∑ i, c q i * E.b i k a := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (congrFun (C.exactMode q) k) a
    rw [he, Finset.mul_sum]]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring

private theorem mode_scalar_component {s : Schedule} {j : ℕ}
    (W : RadialMeshWindows s j) (q : Fin W.count × W.Cutoff) (k : Space3) (a : Component) :
    W.mode q k a = W.mode q k sc * screenCoordinate sc k a := by
  rcases a with ⟨a, a'⟩ | a
  · simp [RadialMeshWindows.mode, radialMeshWindowMode, sc, screenCoordinate]
  · cases a
    simp [sc, screenCoordinate]

private theorem cutoff_sum {s : Schedule} {j : ℕ}
    (W : RadialMeshWindows s j) (f : RadialMeshIndex → ℂ) :
    (∑ q : W.Cutoff, f q.val) = ∑ q ∈ radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊, f q :=
  Finset.sum_attach _ f

private theorem pair_fullColumns {s : Schedule} {j : ℕ}
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff)
    (a : Component) {z : Amp} (hz : Amplitude z) :
    let W := nativeRadialMeshWindows s j
    let : Fact (0 < W.period) := ⟨W.period_pos⟩
    pairAmp (fun k b => W.mode q k sc * screenCoordinate a k b) z =
      radialMeshCoefficient W.period (W.left q.1) (fun k => W.window q.1 k • z k a) q.2.val := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  apply integral_congr_ae
  filter_upwards [hz.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hs hk
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, screenCoordinate_pair hk hs]
  change conj (if sc = sc then W.window q.1 k • radialMeshLocalMode W.period (W.left q.1) q.2.val k
    else 0) * z k a = _
  simp only [ite_true, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem species_sum {s : Schedule} {j : ℕ} (z : Amp) :
    let W := nativeRadialMeshWindows s j
    let F (q : Fin W.count × W.Cutoff) (a : Component) : Amp :=
      fun k b => W.mode q k sc * screenCoordinate a k b
    (∑ q : (Fin W.count × W.Cutoff) ⊕ NativeRadialMeshTTIndex s j,
      pairAmp (Sum.elim W.mode nativeRadialMeshTTMode q) z •
        Sum.elim W.mode nativeRadialMeshTTMode q) =
      ∑ q : Fin W.count × W.Cutoff, ∑ a : Component, pairAmp (F q a) z • F q a := by
  let W := nativeRadialMeshWindows s j
  let F (q : Fin W.count × W.Cutoff) (a : Component) : Amp :=
    fun k b => W.mode q k sc * screenCoordinate a k b
  have hS (q) : F q sc = W.mode q := funext fun k => funext fun a => (mode_scalar_component W q k a).symm
  have hT (q : NativeRadialMeshTTIndex s j) : F q.1 (.inl q.2) = nativeRadialMeshTTMode q :=
    funext fun k => funext fun a => (nativeRadialMeshTTMode_screenCoordinate q k a).symm
  change (∑ q, pairAmp (Sum.elim W.mode nativeRadialMeshTTMode q) z •
    Sum.elim W.mode nativeRadialMeshTTMode q) = ∑ q, ∑ a, pairAmp (F q a) z • F q a
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (f := fun q : NativeRadialMeshTTIndex s j =>
    pairAmp (Sum.elim W.mode nativeRadialMeshTTMode (Sum.inr q)) z •
      Sum.elim W.mode nativeRadialMeshTTMode (Sum.inr q))]
  simp_rw [Fintype.sum_sum_type (f := fun a : Component => pairAmp (F _ a) z • F _ a),
    Fintype.sum_unique, Finset.sum_add_distrib]
  rw [add_comm]
  have hS' (q) : F q (.inr ()) = W.mode q := hS q
  simp only [Sum.elim_inr, Sum.elim_inl, ← hT, hS']
  rfl

/-- The full matrix is scalar-window compression on each Cartesian coordinate followed by
the pointwise orthogonal screen projector. -/
theorem nativeRadialMeshCoordinate_project_eq_screen {s : Schedule} {j : ℕ}
    (C : RadialMeshCoordinates (Sum.elim (nativeRadialMeshWindows s j).mode (nativeRadialMeshTTMode (s := s) (j := j))))
    {z : Amp} (hz : Amplitude z) (k : Space3) :
    meshProject C.modes (radialMeshGram C.coordinate) z k =
      radialMeshFibreProjection k (fun a =>
        radialMeshScalarOperator (nativeRadialMeshWindows s j) (fun p => z p a) k) := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  rw [radialMeshCoordinate_project_eq_rankOne C hz, species_sum]
  funext a
  simp only [radialMeshFibreProjection, radialMeshScalarOperator, radialMeshLocalReconstruction,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pair_fullColumns (a := b) (hz := hz), ← cutoff_sum W, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  change _ * ((if sc = sc then _ else 0) * _) = _
  simp only [ite_true, Complex.real_smul]
  ring

private theorem normAmp_componentwise {z : Amp} (hz : ∀ a, MemLp (fun k => z k a) 2 volume) :
    normAmp z ^ 2 = ∑ a, lpNorm (fun k => z k a) 2 volume ^ 2 := by
  have hA (a : Component) : Integrable (fun k => ‖z k a‖ ^ 2) volume :=
    (hz a).integrable_norm_pow (by decide)
  have hP : pairAmp z z = ((∫ k, ∑ a, ‖z k a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_complex_ofReal
  rw [normAmp, hP, Complex.ofReal_re, Real.sq_sqrt (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), integral_finsetSum _ (fun a _ => hA a)]
  exact Finset.sum_congr rfl fun a _ => (lpNorm_two_sq_complex (hz a).aestronglyMeasurable).symm

/-- The physical Stage norm field for the exact matrix, over the whole scalar and TT
amplitude space. -/
theorem nativeRadialMeshCoordinate_normControl {s : Schedule} {j : ℕ}
    (C : RadialMeshCoordinates (Sum.elim (nativeRadialMeshWindows s j).mode (nativeRadialMeshTTMode (s := s) (j := j))))
    {z : Amp} (hz : Amplitude z) :
    normAmp (meshProject C.modes (radialMeshGram C.coordinate) z) ≤ normAmp z := by
  let P := meshProject C.modes (radialMeshGram C.coordinate) z
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let y (k : Space3) (a : Component) := radialMeshScalarOperator W (fun p => z p a) k
  have hY (a : Component) : MemLp (fun k => y k a) 2 volume := by
    apply memLp_finsetSum Finset.univ
    intro i _
    let g := fun p => W.window i p • z p a
    let u := radialMeshLocalReconstruction W.period (W.left i)
      (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) g
    have hu : MemLp u 2 volume := radialMeshLocalReconstruction_memLp _ _
    change MemLp (fun k => W.window i k • u k) 2 volume
    refine hu.of_le_mul (c := 1) ((W.measurable i).aestronglyMeasurable.smul
      hu.aestronglyMeasurable) (.of_forall fun k => ?_)
    change ‖W.window i k • u k‖ ≤ 1 * ‖u k‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (W.window_abs_le_one i k) (norm_nonneg _)
  have hP : Amplitude P :=
    amplitude_sum _ _ (fun i _ => amplitude_smul _ (C.modes.valid i))
  have hSq : normAmp P ^ 2 ≤ normAmp z ^ 2 := by
    rw [normAmp_componentwise hP.1, normAmp_componentwise hz.1]
    calc
      _ ≤ ∑ a, lpNorm (fun k => y k a) 2 volume ^ 2 := by
        have hP2 (a : Component) := lpNorm_two_sq_complex (hP.1 a).aestronglyMeasurable
        have hY2 (a : Component) := lpNorm_two_sq_complex (hY a).aestronglyMeasurable
        simp only [hP2, hY2]
        rw [← integral_finsetSum _ (fun a _ => (hP.1 a).integrable_norm_pow (by decide)),
          ← integral_finsetSum _ (fun a _ => (hY a).integrable_norm_pow (by decide))]
        refine integral_mono (integrable_finsetSum _ (fun a _ => (hP.1 a).integrable_norm_pow (by decide)))
          (integrable_finsetSum _ (fun a _ => (hY a).integrable_norm_pow (by decide))) ?_
        intro k
        change (∑ a, ‖P k a‖ ^ 2) ≤ ∑ a, ‖y k a‖ ^ 2
        have he : P k = radialMeshFibreProjection k (y k) :=
          nativeRadialMeshCoordinate_project_eq_screen C hz k
        rw [he]
        exact radialMeshFibreProjection_sum_norm_sq_le k (y k)
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ lpNorm_nonneg (radialMeshScalarOperator_norm_le W (hz.1 a)) 2
  change normAmp P ≤ normAmp z
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hSq

end QG.Scalar.Geometry
