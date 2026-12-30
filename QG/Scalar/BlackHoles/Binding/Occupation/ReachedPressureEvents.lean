import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
import QG.Spectral.Calculus
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The reached label resolution on the ambient positive late inverse.
The only labels on its two failure coordinates are the prescribed rejection label. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn

namespace QG.Scalar.Binding.ReachedPressureEvents

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} (a : QG.Canonical.BH.Inputs B) (R t : ℝ)

private abbrev Positive := Lp x.H.E 2 (sectionMeasure a R)

private abbrev Carrier := ReachedPositiveAnalysis.Carrier a R
open private Band Stores from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
private abbrev Failures := WithLp 2 (Stores a R × x.H.E)

/-- An s-finite installed label measure gives a separable ambient carrier. -/
theorem carrierSeparable [SFinite (a.released.placement R).labelMeasure] :
    TopologicalSpace.SeparableSpace (Carrier a R) := by
  let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated Front.Fine :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated ReleaseIndex :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : TopologicalSpace.SeparableSpace (Positive a R) := inferInstance
  let _ : TopologicalSpace.SeparableSpace (Stores a R) :=
    (lpPiLpₗᵢ (fun j : Band (B := B) R => _) ℂ).isometry.isEmbedding.separableSpace
  infer_instance

/-- The two failure coordinates are assigned a label with an empty
complement. The choice of the other fields does not change rejection. -/
def rejectedLabel : Tag := (0, 0, 0, 0, 0, false, false)

private def vacuumFibre : Op x.H :=
  a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)

private theorem vacuumFibre_adj : (vacuumFibre a).adjoint = vacuumFibre a := by
  unfold vacuumFibre
  rw [← QG.Witness.pullAdjoint]
  rw [QG.ScalarModel.outer, InnerProductSpace.adjoint_rankOne]

private theorem vacuumFibre_sq : vacuumFibre a * vacuumFibre a = vacuumFibre a := by
  apply onTotal (QG.Witness.pairTotal a.released.spatial.split)
  rintro ⟨v, z⟩
  simp only [vacuumFibre, mul_apply_eq_comp, Split.second]
  congr 1
  have hn : ‖x.o‖ = 1 := QG.Cutoffs.vacuumNorm x.C.D
  simp [QG.ScalarModel.outer, inner_self_eq_norm_sq_to_K, hn]

private theorem class_sum (b : Bool) :
    classified a b true + classified a b false = 1 := by
  cases b <;> simp [classified]

private theorem class_adj (b d : Bool) :
    (classified a b d).adjoint = classified a b d := by
  have hV : a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) = vacuumFibre a := rfl
  cases b <;> cases d <;> simp [classified, hV, vacuumFibre_adj a, ContinuousLinearMap.adjoint_one]

private theorem class_mul (b d e : Bool) :
    classified a b d * classified a b e = if d = e then classified a b d else 0 := by
  have hV : a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o) = vacuumFibre a := rfl
  cases b <;> cases d <;> cases e <;>
    simp [classified, hV, mul_sub, sub_mul, vacuumFibre_sq a]

private theorem class_apply_sum (b : Bool) (v : x.H.E) :
    classified a b true v + classified a b false v = v :=
  DFunLike.congr_fun (class_sum a b) v

private theorem class_apply_mul (b d e : Bool) (v : x.H.E) :
    classified a b d (classified a b e v) = if d = e then classified a b d v else 0 := by
  have h := DFunLike.congr_fun (class_mul a b d e) v
  by_cases he : d = e <;> simpa [he, mul_apply_eq_comp] using h

private theorem class_inner (b d : Bool) (v : x.H.E) :
    ⟪v, classified a b d v⟫_ℂ = (‖classified a b d v‖ ^ 2 : ℝ) := by
  have h := (classified a b d).adjoint_inner_right v (classified a b d v)
  rw [class_adj a, class_apply_mul a, ite_eq_left rfl] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h

private theorem class_bound (b d : Bool) (v : x.H.E) :
    ‖classified a b d v‖ ≤ ‖v‖ := by
  apply innerProjection (H := x.H)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, class_inner a, Complex.ofReal_pow]

private def liveAt (p : ReleaseIndex) : Bool := p.1.1.2.2.2.2.2.1

private theorem liveAt_measurable : Measurable liveAt := by
  unfold liveAt
  fun_prop

private def branchLabel (b : Bool) (p : ReleaseIndex) : Tag := flagged (labelAt t p) b

private theorem branchLabel_measurable (b : Bool) : Measurable (branchLabel t b) := by
  unfold branchLabel flagged labelAt atAge BH.total shift centre
  fun_prop

private theorem labelAt_live (p : ReleaseIndex) :
    (labelAt t p).2.2.2.2.2.1 = liveAt p := rfl

private def fibreValue (g : Tag → ℂ) (p : ReleaseIndex) (v : x.H.E) : x.H.E :=
  g (branchLabel t true p) • classified a (liveAt p) true v +
    g (branchLabel t false p) • classified a (liveAt p) false v

private theorem fibreValue_lin (g : Tag → ℂ) (p : ReleaseIndex) :
    ∃ L : Op x.H, ∀ v, L v = fibreValue a t g p v := by
  exact ⟨g (branchLabel t true p) • classified a (liveAt p) true +
    g (branchLabel t false p) • classified a (liveAt p) false, fun _ => rfl⟩

private theorem fibreValue_one (p : ReleaseIndex) (v : x.H.E) :
    fibreValue a t 1 p v = v := by
  simp only [fibreValue, Pi.one_apply, one_smul, class_apply_sum]

private theorem fibreValue_mul (g h : Tag → ℂ) (p : ReleaseIndex) (v : x.H.E) :
    fibreValue a t (g * h) p v = fibreValue a t g p (fibreValue a t h p v) := by
  simp [fibreValue, map_add, map_smul, class_apply_mul, ← smul_smul]

private theorem fibreValue_adj (g : Tag → ℂ) (p : ReleaseIndex) (v z : x.H.E) :
    ⟪v, fibreValue a t (star g) p z⟫_ℂ = ⟪fibreValue a t g p v, z⟫_ℂ := by
  simp only [fibreValue, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Pi.star_apply, RCLike.star_def]
  congr 1
  · rw [← (classified a (liveAt p) true).adjoint_inner_left, class_adj a]
  · rw [← (classified a (liveAt p) false).adjoint_inner_left, class_adj a]

private theorem class_asm (b : Bool) (v : Positive a R) :
    AEStronglyMeasurable (fun p => classified a (liveAt p) b (v p)) (sectionMeasure a R) := by
  have hm : MeasurableSet {p : ReleaseIndex | liveAt p = true} :=
    liveAt_measurable (measurableSet_singleton true)
  have h (d : Bool) := (classified a d b).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have he : (fun p => classified a (liveAt p) b (v p)) =
      {p : ReleaseIndex | liveAt p = true}.piecewise
        (fun p => classified a true b (v p)) (fun p => classified a false b (v p)) := by
    funext p
    cases hp : liveAt p <;> simp [hp]
  rw [he]
  exact (h true).restrict.piecewise hm.nullMeasurableSet (h false).restrict

private theorem fibre_mem (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Positive a R) :
    MemLp (fun p => fibreValue a t g p (v p)) 2 (sectionMeasure a R) := by
  obtain ⟨K, _, hK⟩ := bbBound hg
  have hmeas (b : Bool) := ((hg.1.comp (branchLabel_measurable t b)).aestronglyMeasurable
    (μ := sectionMeasure a R)).smul (class_asm a R b v)
  refine ((Lp.memLp v).norm.const_smul (K + K)).mono' ((hmeas true).add (hmeas false)) ?_
  exact ae_of_all _ fun p => by
    change ‖fibreValue a t g p (v p)‖ ≤ (K + K) * ‖v p‖
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    all_goals
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (class_bound a _ _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))

private def fibreImage (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Positive a R) : Positive a R :=
  (fibre_mem a R t g hg v).toLp _

private theorem fibreImage_ae (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Positive a R) :
    fibreImage a R t g hg v =ᵐ[sectionMeasure a R] fun p => fibreValue a t g p (v p) :=
  MemLp.coeFn_toLp _

private def fibreMap (g : Tag → ℂ) (hg : IsBoundedBorel g) : Positive a R →ₗ[ℂ] Positive a R where
  toFun := fibreImage a R t g hg
  map_add' u v := by
    apply Lp.ext
    filter_upwards [fibreImage_ae a R t g hg (u + v), fibreImage_ae a R t g hg u,
      fibreImage_ae a R t g hg v, Lp.coeFn_add u v,
      Lp.coeFn_add (fibreImage a R t g hg u) (fibreImage a R t g hg v)] with p hp hu hv huv hsum
    obtain ⟨L, hL⟩ := fibreValue_lin a t g p
    rw [hp, hsum, Pi.add_apply, hu, hv, huv, Pi.add_apply, ← hL, ← hL, ← hL, map_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [fibreImage_ae a R t g hg (z • v), fibreImage_ae a R t g hg v, Lp.coeFn_smul z v,
      Lp.coeFn_smul z (fibreImage a R t g hg v)] with p hp hv hz hprod
    obtain ⟨L, hL⟩ := fibreValue_lin a t g p
    simp only [RingHom.id_apply]
    rw [hp, hprod, Pi.smul_apply, hv, hz, Pi.smul_apply, ← hL, ← hL, map_smul]

private theorem fibreMap_bound (g : Tag → ℂ) (hg : IsBoundedBorel g) {K : ℝ}
    (hK : ∀ p, ‖g p‖ ≤ K) (v : Positive a R) :
    ‖fibreMap a R t g hg v‖ ≤ (K + K) * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fibreImage_ae a R t g hg v] with p hp
  change ‖fibreImage a R t g hg v p‖ ≤ _
  rw [hp, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (class_bound a _ _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))

private def bop (g : Tag → ℂ) (hg : IsBoundedBorel g) : Carrier a R →L[ℂ] Carrier a R := by
  let K := (bbBound hg).choose
  have hK := (bbBound hg).choose_spec
  let U : Carrier a R ≃ₗ[ℂ] Positive a R × Failures a R := WithLp.linearEquiv 2 ℂ _
  let M : Positive a R × Failures a R →ₗ[ℂ] Positive a R × Failures a R :=
    (fibreMap a R t g hg).prodMap (g rejectedLabel • LinearMap.id)
  refine (U.symm.toLinearMap.comp (M.comp U.toLinearMap)).mkContinuous (K + K) fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hK.1 hK.1) (norm_nonneg _))).mp
  have hl : ‖(U.symm (M (U v))).fst‖ ≤ (K + K) * ‖v.fst‖ :=
    fibreMap_bound a R t g hg hK.2 v.fst
  have hr : ‖(U.symm (M (U v))).snd‖ ≤ (K + K) * ‖v.snd‖ := by
    change ‖g rejectedLabel • v.snd‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hK.2 _).trans (le_add_of_nonneg_right hK.1)) (norm_nonneg _)
  change ‖U.symm (M (U v))‖ ^ 2 ≤ ((K + K) * ‖v‖) ^ 2
  calc
    _ = ‖(U.symm (M (U v))).fst‖ ^ 2 + ‖(U.symm (M (U v))).snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    _ ≤ ((K + K) * ‖v.fst‖) ^ 2 + ((K + K) * ‖v.snd‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hl _) (pow_le_pow_left₀ (norm_nonneg _) hr _)
    _ = ((K + K) * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2 v, mul_add]

private theorem bop_fst (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Carrier a R) :
    (bop a R t g hg v).fst =ᵐ[sectionMeasure a R] fun p => fibreValue a t g p (v.fst p) :=
  fibreImage_ae a R t g hg v.fst

private theorem bop_snd (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Carrier a R) :
    (bop a R t g hg v).snd = g rejectedLabel • v.snd := rfl

private theorem carrier_ext {u v : Carrier a R} (hfst : u.fst = v.fst) (hsnd : u.snd = v.snd) :
    u = v :=
  (WithLp.linearEquiv 2 ℂ _).injective (Prod.ext hfst hsnd)

private theorem bop_one : bop a R t 1 bbOne = 1 := by
  ext v
  apply carrier_ext a R
  · apply Lp.ext
    filter_upwards [bop_fst a R t 1 bbOne v] with p hp
    exact hp.trans (fibreValue_one a t p (v.fst p))
  · rw [bop_snd, Pi.one_apply, one_smul, one_apply_eq_self]

private theorem bop_mul (g h : Tag → ℂ) (hg : IsBoundedBorel g) (hh : IsBoundedBorel h) :
    bop a R t (g * h) (bbMul hg hh) = bop a R t g hg * bop a R t h hh := by
  ext v
  rw [mul_apply_eq_comp]
  apply carrier_ext a R
  · apply Lp.ext
    filter_upwards [bop_fst a R t (g * h) (bbMul hg hh) v, bop_fst a R t h hh v,
      bop_fst a R t g hg (bop a R t h hh v)] with p hp hh' hg'
    rw [hp, hg', hh', fibreValue_mul]
  · rw [bop_snd, bop_snd, bop_snd, Pi.mul_apply, mul_smul]

private theorem bop_adj (g : Tag → ℂ) (hg : IsBoundedBorel g) :
    bop a R t (star g) (bbStar hg) = (bop a R t g hg).adjoint := by
  ext v
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  congr 1
  · rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [bop_fst a R t (star g) (bbStar hg) v, bop_fst a R t g hg z] with p hv hz
    change ⟪z.fst p, (bop a R t (star g) (bbStar hg) v).fst p⟫_ℂ =
      ⟪(bop a R t g hg z).fst p, v.fst p⟫_ℂ
    rw [hv, hz, fibreValue_adj]
  · change ⟪z.snd, (bop a R t (star g) (bbStar hg) v).snd⟫_ℂ =
      ⟪(bop a R t g hg z).snd, v.snd⟫_ℂ
    rw [bop_snd, bop_snd, inner_smul_left, inner_smul_right, Pi.star_apply, RCLike.star_def]

private abbrev BorelTest := {g : Tag → ℂ // IsBoundedBorel g}

private def borelTests : TestsL2 Tag BorelTest where
  val := Subtype.val
  bb := Subtype.property
  total μ _ := by
    rw [totalSpan]
    apply ((totalSpan _).mp (indTotal μ)).mono
    apply Submodule.span_mono
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨ind s.val, indBB s.property⟩, rfl⟩
  unit := ⟨1, bbOne⟩
  one := rfl
  prod g h := ⟨g.val * h.val, bbMul g.property h.property⟩
  mul _ _ := rfl
  adj g := ⟨star g.val, bbStar g.property⟩
  star_eq _ := rfl

private theorem class_mem (b : Bool) (v : Positive a R) :
    MemLp (fun p => classified a (liveAt p) b (v p)) 2 (sectionMeasure a R) :=
  (Lp.memLp v).norm.mono' (class_asm a R b v) (ae_of_all _ fun p => class_bound a _ _ (v p))

private def branchWeight (b : Bool) (v : Positive a R) : Measure ReleaseIndex :=
  (sectionMeasure a R).withDensity (fun p => ‖classified a (liveAt p) b (v p)‖ₑ ^ (2 : ℝ))

private theorem branchWeight_finite (b : Bool) (v : Positive a R) :
    IsFiniteMeasure (branchWeight a R b v) := by
  apply isFiniteMeasure_withDensity
  have hm := class_mem a R b v
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hm.aestronglyMeasurable
  simp only [NNReal.coe_ofNat] at he
  change eLpNorm (fun p => classified a (liveAt p) b (v p)) 2 _ ^ (2 : ℝ) = _ at he
  rw [← he]
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hm.ne

private def branchLaw (b : Bool) (v : Positive a R) : Measure Tag :=
  (branchWeight a R b v).map (branchLabel t b)

private def failedLaw (v : Carrier a R) : Measure Tag :=
  ENNReal.ofReal (‖v.snd‖ ^ 2) • Measure.dirac rejectedLabel

/-- The two classified fibre weights pushed to the frozen labels, together
with the mass of the unused stores and outside field at `rejectedLabel`. -/
def labelLaw (v : Carrier a R) : Measure Tag :=
  branchLaw a R t true v.fst + branchLaw a R t false v.fst + failedLaw a R v

private theorem branchLaw_finite (b : Bool) (v : Positive a R) :
    IsFiniteMeasure (branchLaw a R t b v) := by
  let _ := branchWeight_finite a R b v
  exact (branchWeight a R b v).isFiniteMeasure_map (branchLabel t b)

private theorem failedLaw_finite (v : Carrier a R) : IsFiniteMeasure (failedLaw a R v) := by
  refine ⟨?_⟩
  simp [failedLaw]

private theorem labelLaw_finite (v : Carrier a R) : IsFiniteMeasure (labelLaw a R t v) := by
  let _ := branchLaw_finite a R t true v.fst
  let _ := branchLaw_finite a R t false v.fst
  let _ := failedLaw_finite a R v
  unfold labelLaw
  infer_instance

private theorem branchLaw_integral (b : Bool) (v : Positive a R) (g : Tag → ℂ)
    (hg : Measurable g) :
    (∫ q, g q ∂branchLaw a R t b v) =
      ∫ p, g (branchLabel t b p) * (‖classified a (liveAt p) b (v p)‖ ^ 2 : ℝ)
        ∂sectionMeasure a R := by
  rw [branchLaw, integral_map (branchLabel_measurable t b).aemeasurable hg.aestronglyMeasurable,
    branchWeight, integral_withDensity_eq_integral_toReal_smul₀
      ((class_asm a R b v).enorm.pow_const _)
      (ae_of_all _ fun p => ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    simp [Complex.real_smul, mul_comm]

private theorem branch_integrable (b : Bool) (v : Positive a R) (g : Tag → ℂ)
    (hg : IsBoundedBorel g) :
    Integrable (fun p => g (branchLabel t b p) * (‖classified a (liveAt p) b (v p)‖ ^ 2 : ℝ))
      (sectionMeasure a R) := by
  have h := (class_mem a R b v).integrable_norm_pow (p := 2) (by norm_num)
  obtain ⟨K, _, hK⟩ := bbBound hg
  exact h.ofReal.bdd_mul ((hg.1.comp (branchLabel_measurable t b)).aestronglyMeasurable)
    (ae_of_all _ fun p => hK (branchLabel t b p))

private theorem bounded_integrable (g : Tag → ℂ) (hg : IsBoundedBorel g)
    (ν : Measure Tag) [IsFiniteMeasure ν] : Integrable g ν := by
  obtain ⟨K, _, hK⟩ := bbBound hg
  exact Integrable.of_bound hg.1.aestronglyMeasurable K (ae_of_all _ hK)

private theorem bop_diag (g : Tag → ℂ) (hg : IsBoundedBorel g) (v : Carrier a R) :
    ⟪v, bop a R t g hg v⟫_ℂ = ∫ q, g q ∂labelLaw a R t v := by
  let _ := branchLaw_finite a R t true v.fst
  let _ := branchLaw_finite a R t false v.fst
  let _ := failedLaw_finite a R v
  rw [WithLp.prod_inner_apply, L2.inner_def]
  change (∫ p, ⟪v.fst p, (bop a R t g hg v).fst p⟫_ℂ ∂sectionMeasure a R) +
    ⟪v.snd, (bop a R t g hg v).snd⟫_ℂ = _
  rw [bop_snd, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  unfold labelLaw
  rw [integral_add_measure (bounded_integrable g hg _) (bounded_integrable g hg _),
    integral_add_measure (bounded_integrable g hg _) (bounded_integrable g hg _),
    branchLaw_integral a R t true v.fst g hg.1, branchLaw_integral a R t false v.fst g hg.1]
  congr 1
  · rw [← integral_add (branch_integrable a R t true v.fst g hg)
      (branch_integrable a R t false v.fst g hg)]
    apply integral_congr_ae
    filter_upwards [bop_fst a R t g hg v] with p hp
    rw [hp]
    simp only [fibreValue, inner_add_right, inner_smul_right, class_inner]
  · rw [failedLaw, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
      Complex.real_smul, Complex.ofReal_pow, mul_comm]

/-- The ambient reached carrier as a Hilbert space. -/
abbrev hilbert [TopologicalSpace.SeparableSpace (Carrier a R)] : Hilbert :=
  .mk (Carrier a R)

section Spectral

variable [TopologicalSpace.SeparableSpace (Carrier a R)]

private def labelAction : Action borelTests (hilbert a R) where
  U g := bop a R t g.val g.property
  unit := bop_one a R t
  mul g h := bop_mul a R t g.val h.val g.property h.property
  adj g := bop_adj a R t g.val g.property

private theorem labelResolution_exists :
    ∃ G : Spectral (hilbert a R) Tag,
      (∀ v, G.law v = labelLaw a R t v) ∧
      ∀ g : BorelTest, G.bounded g.val = bop a R t g.val g.property := by
  have ht : Total (id : Carrier a R → Carrier a R) := by
    apply (totalSpan _).mpr
    rw [Set.range_id, Submodule.span_univ]
    exact dense_univ
  exact spectralOfLaws (F := borelTests) (R := labelAction a R t) ht
    (fun v => ⟨labelLaw_finite a R t v, fun g => bop_diag a R t g.val g.property v⟩)

/-- The full canonical spectral resolution for the fixed reached labels. -/
def labelResolution : Spectral (hilbert a R) Tag := (labelResolution_exists a R t).choose

theorem labelResolution_bounded (g : Tag → ℂ) (hg : IsBoundedBorel g) :
    (labelResolution a R t).bounded g = bop a R t g hg :=
  (labelResolution_exists a R t).choose_spec.2 ⟨g,hg⟩

theorem labelResolution_law (v : Carrier a R) :
    (labelResolution a R t).law v = labelLaw a R t v :=
  (labelResolution_exists a R t).choose_spec.1 v

end Spectral

/-- The physical label event on the positive L² read, with both failure
coordinates held at the fixed rejection label. -/
def eventOp (D : Set Tag) (hD : MeasurableSet D) : Carrier a R →L[ℂ] Carrier a R :=
  bop a R t (ind D) (indBB hD)

private theorem fibreValue_ind (D : Set Tag) (p : ReleaseIndex) (v : x.H.E) :
    fibreValue a t (ind D) p v = fibreTest a (labelAt t p) D v := by
  have h := labelAt_live t p
  by_cases h₁ : flagged (labelAt t p) true ∈ D <;> by_cases h₀ : flagged (labelAt t p) false ∈ D <;>
    simp [fibreValue, ind, branchLabel, fibreTest, h, h₁, h₀]

/-- This is the fibre coefficient identity required by `Applied.labels`. -/
theorem eventOp_labels (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R) :
    ReachedPositiveAnalysis.read a R (eventOp a R t D hD v) =ᵐ[sectionMeasure a R] fun p =>
      fibreTest a (labelAt t p) D (ReachedPositiveAnalysis.read a R v p) := by
  filter_upwards [bop_fst a R t (ind D) (indBB hD) v] with p hp
  exact hp.trans (fibreValue_ind a t D p (v.fst p))

theorem eventOp_fallback (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R) :
    ∀ᵐ p ∂sectionMeasure a R, (labelAt t p).2.2.2.2.2.1 = false →
      ReachedPositiveAnalysis.read a R (eventOp a R t D hD v) p =
        if flagged (labelAt t p) false ∈ D then ReachedPositiveAnalysis.read a R v p else 0 := by
  filter_upwards [eventOp_labels a R t D hD v] with p hp hlive
  rw [hp]
  by_cases h : flagged (labelAt t p) false ∈ D <;> simp [fibreTest, classified, hlive, h]

private theorem eventOp_failed (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R)
    (h : rejectedLabel ∉ D) : (eventOp a R t D hD v).snd = 0 := by
  change (bop a R t (ind D) (indBB hD) v).snd = 0
  rw [bop_snd]
  simp [ind, h]

/-- Both failure coordinates vanish when the event excludes the rejection
label, giving the required `Applied.rejected` identity. -/
theorem eventOp_rejected (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R)
    (h : rejectedLabel ∉ D) :
    (∀ j (hj : B.clock.s.floor ≤ j),
      ReachedPositiveAnalysis.unused a R j hj (eventOp a R t D hD v) = 0) ∧
    ReachedPositiveAnalysis.outside a R (eventOp a R t D hD v) = 0 := by
  have hs := eventOp_failed a R t D hD v h
  refine ⟨?_, ?_⟩
  · intro j hj
    unfold ReachedPositiveAnalysis.unused
    split
    · simp only [ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, hs]
      exact map_zero _
    · exact rfl
  · change (eventOp a R t D hD v).snd.snd = 0
    rw [hs]
    rfl

/-- The original successful event, including the joint tolerance and the
frozen centre, mass and origin of the selected launch. -/
def successfulEvent (i : Bool) (ε : ℝ) : Set Tag :=
  {u | selected u ∧ active R u.1 ∧
    |shift u - QG.Canonical.BH.origin B.Y i R| + |BH.total u - B.Y.center i R| + ‖centre u‖ +
      R * |prompt u - QG.Canonical.BH.Zstar B.Y i R| +
      |M u - QG.Canonical.BH.Mstar B.Y i R| ≤ R ^ ε}

private theorem selected_measurable : MeasurableSet {u : Tag | selected u} := by
  change MeasurableSet ((fun u : Tag => u.2.2.2.2.2) ⁻¹' {(true,true)})
  exact (by fun_prop : Measurable (fun u : Tag => u.2.2.2.2.2)) (measurableSet_singleton _)

theorem successfulEvent_measurable (i : Bool) (ε : ℝ) :
    MeasurableSet (successfulEvent (B := B) R i ε) := by
  unfold successfulEvent
  apply selected_measurable.inter
  refine (measurable_fst ((Set.to_countable {j : ℕ | active R j}).measurableSet)).inter ?_
  have hm : Measurable (fun u : Tag =>
      |shift u - QG.Canonical.BH.origin B.Y i R| + |BH.total u - B.Y.center i R| + ‖centre u‖ +
        R * |prompt u - QG.Canonical.BH.Zstar B.Y i R| +
        |M u - QG.Canonical.BH.Mstar B.Y i R|) := by
    simp only [M, shift, BH.total, centre, prompt]
    fun_prop
  exact measurableSet_le hm (measurable_const (a := R ^ ε))

/-- The fixed rejection label is outside the successful event for all
radii, tolerances, launches and marks. -/
theorem rejectedLabel_notMem_successfulEvent (i : Bool) (ε : ℝ) :
    rejectedLabel ∉ successfulEvent (B := B) R i ε := by
  rintro ⟨h, _, _⟩
  simp [BH.selected, rejectedLabel] at h

theorem successfulEvent_eq {i l : Bool} {ε : ℝ}
    (I : QG.Canonical.BH.IdleLaw.Inverse B a i l R ε) :
    I.event = successfulEvent (B := B) R i ε :=
  Set.ext I.successful.2

/-- The bounded vacancy test determined by the same label calculus.
Its identification with the required ambient tensor pullback is a
separate constraint on the installed annulus split. -/
def vacancy : Carrier a R →L[ℂ] Carrier a R :=
  eventOp a R t {u : Tag | selected u} selected_measurable

theorem vacancy_read (v : Carrier a R) :
    ReachedPositiveAnalysis.read a R (vacancy a R t v) =ᵐ[sectionMeasure a R] fun p =>
      if (labelAt t p).2.2.2.2.2.1 then
        classified a true true (ReachedPositiveAnalysis.read a R v p)
      else 0 := by
  filter_upwards [eventOp_labels a R t _ selected_measurable v] with p hp
  rw [vacancy, hp]
  cases h : (labelAt t p).2.2.2.2.2.1 <;> simp [fibreTest, flagged, BH.selected, h]

theorem vacancy_commutes (D : Set Tag) (hD : MeasurableSet D) :
    Commute (vacancy a R t) (eventOp a R t D hD) := by
  show vacancy a R t * eventOp a R t D hD = eventOp a R t D hD * vacancy a R t
  unfold vacancy eventOp
  rw [← bop_mul, ← bop_mul]
  congr 1
  exact mul_comm _ _

section SpectralCuts
variable [TopologicalSpace.SeparableSpace (Carrier a R)]

theorem labelResolution_event (D : Set Tag) (hD : MeasurableSet D) :
    (labelResolution a R t).P D = eventOp a R t D hD := by
  rw [← boundedInd _ hD, labelResolution_bounded _ _ _ _ (indBB hD)]
  rfl

theorem labelResolution_labels (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R) :
    ReachedPositiveAnalysis.read a R ((labelResolution a R t).P D v) =ᵐ[sectionMeasure a R]
      fun p => fibreTest a (labelAt t p) D (ReachedPositiveAnalysis.read a R v p) := by
  rw [labelResolution_event a R t D hD]
  exact eventOp_labels a R t D hD v

theorem labelResolution_rejected (D : Set Tag) (hD : MeasurableSet D) (v : Carrier a R)
    (h : rejectedLabel ∉ D) :
    (∀ j (hj : B.clock.s.floor ≤ j),
      ReachedPositiveAnalysis.unused a R j hj ((labelResolution a R t).P D v) = 0) ∧
    ReachedPositiveAnalysis.outside a R ((labelResolution a R t).P D v) = 0 := by
  rw [labelResolution_event a R t D hD]
  exact eventOp_rejected a R t D hD v h

theorem labelResolution_successful_rejected (i : Bool) (ε : ℝ) (v : Carrier a R) :
    (∀ j (hj : B.clock.s.floor ≤ j), ReachedPositiveAnalysis.unused a R j hj
      ((labelResolution a R t).P (successfulEvent (B := B) R i ε) v) = 0) ∧
    ReachedPositiveAnalysis.outside a R ((labelResolution a R t).P (successfulEvent (B := B) R i ε) v)
      = 0 :=
  labelResolution_rejected a R t _ (successfulEvent_measurable (B := B) R i ε) v
    (rejectedLabel_notMem_successfulEvent (B := B) R i ε)

theorem labelResolution_successful_norm (i : Bool) (ε : ℝ) (v : Carrier a R) :
    let y := (labelResolution a R t).P (successfulEvent (B := B) R i ε) v
    ‖y‖ ^ 2 = ‖ReachedPositiveAnalysis.read a R y‖ ^ 2 := by
  dsimp only
  have h := labelResolution_successful_rejected a R t i ε v
  rw [ReachedPositiveAnalysis.normSplit]
  simp [h.1, h.2]

end SpectralCuts

end QG.Scalar.Binding.ReachedPressureEvents
