import QG.Scalar.Geometry.Spacetime.CausalNeighborhood
import QG.Scalar.Geometry.Spacetime.NormalGeodesic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Transport of causal paths contained in an open comparison. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Fields QG.Canonical.CommonDevelopment Gauge

/-- A smooth causal curve remains causal after affine rescaling to a
forward subinterval of its parameter range. -/
theorem causalPiece_subinterval {g : Metric4} {I : Set ℝ} {f : ℝ → Four}
    (hf : ContDiff ℝ 1 f)
    (hcone : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ I ∧ 0 ≤ (deriv f t).1 ∧
      metricPair (g (f t)) (deriv f t) (deriv f t) ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    causalPiece g I (f a) (f b) := by
  let u : ℝ → ℝ := fun t => a + (b-a) * t
  have hu : ContDiff ℝ 1 u := contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨f ∘ u, by simp [u], by simp [u], hf.comp hu, fun t ht => ?_⟩
  have ht' : u t ∈ Icc (0 : ℝ) 1 := by
    have hl := mul_nonneg (sub_nonneg.mpr hab) ht.1
    have hr := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
    constructor <;> dsimp [u] at * <;> linarith
  have hdU : HasDerivAt u (b-a) t := by
    simpa [u] using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul (b-a))
  have hd := ((hf.differentiable one_ne_zero (u t)).hasDerivAt.scomp t hdU).deriv
  obtain ⟨hdate,htime,hmetric⟩ := hcone (u t) ht'
  change (f (u t)).1 ∈ I ∧ _
  rw [hd]
  refine ⟨hdate, mul_nonneg (sub_nonneg.mpr hab) htime, ?_⟩
  have he : metricPair (g (f (u t))) ((b-a) • deriv f (u t)) ((b-a) • deriv f (u t)) =
      (b-a)^2 * metricPair (g (f (u t))) (deriv f (u t)) (deriv f (u t)) := by
    simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  exact he ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hmetric

/-- Extend a curve smoothly off a neighborhood of its closed parameter interval. -/
theorem smooth_extension_interval {F : ℝ → Four} {U : Set ℝ}
    (hU : IsOpen U) (hI : Icc (0 : ℝ) 1 ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    ∃ G : ℝ → Four, ContDiff ℝ 1 G ∧ ∀ t ∈ Icc (0 : ℝ) 1, G =ᶠ[𝓝 t] F := by
  let I := Icc (0 : ℝ) 1
  obtain ⟨ε,hε,hsub⟩ := (isCompact_Icc : IsCompact I).exists_cthickening_subset_open hU hI
  have hsmall : cthickening (ε/4) I ⊆ thickening (ε/2) I :=
    cthickening_subset_thickening' (by positivity) (by linarith) I
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_thickening isClosed_cthickening hsmall
  have hT : tsupport χ ⊆ U := by
    rw [tsupport, hSupp]
    exact (closure_thickening_subset_cthickening (ε/2) I).trans
      ((cthickening_mono (by linarith) I).trans hsub)
  refine ⟨fun t => χ t • F t, contDiff_iff_contDiffAt.mpr fun t => ?_, ?_⟩
  · by_cases ht : t ∈ U
    · exact hχ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds ht))
    · have hzero : {z | z ∉ tsupport χ} ∈ 𝓝 t :=
        isClosed_closure.isOpen_compl.mem_nhds fun hz => ht (hT hz)
      refine (contDiffAt_const (c := (0 : Four))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with s hs
      rw [show χ s = 0 from Function.notMem_support.mp (fun he => hs (subset_closure he)), zero_smul]
  · intro t ht
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (show 0 < ε/4 by positivity) I ht)] with z hz
    rw [(hOne z).mp (thickening_subset_cthickening (ε/4) I hz), one_smul]

/-- A comparison carrying the closed future cone transports each causal
piece contained in its source. Only the curve on the parameter interval
is relevant, so the pulled curve is smoothly extended off that interval. -/
theorem OpenComparison.maps_causalPiece {A B : Wait} (P : OpenComparison A B)
    (hTimes : ∀ p ∈ P.target, p.1 ∈ B.times)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ P.toFun p v).1)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f)
    (hCone : ∀ t ∈ Icc (0 : ℝ) 1, (f t).1 ∈ A.times ∧ 0 ≤ (deriv f t).1 ∧
      metricPair (A.metric (f t)) (deriv f t) (deriv f t) ≤ 0)
    (hInside : MapsTo f (Icc (0 : ℝ) 1) P.source) :
    causalPiece B.metric B.times (P.toFun (f 0)) (P.toFun (f 1)) := by
  let U := f ⁻¹' P.source
  have hU : IsOpen U := P.source_open.preimage hf.continuous
  obtain ⟨G,hG,hGf⟩ := smooth_extension_interval hU hInside ((P.smooth 1).1.comp hf.contDiffOn fun _ h => h)
  refine ⟨G,(hGf 0 (left_mem_Icc.mpr zero_le_one)).eq_of_nhds,
    (hGf 1 (right_mem_Icc.mpr zero_le_one)).eq_of_nhds, hG, fun t ht => ?_⟩
  have hp := hInside ht
  have hder := (((P.smooth 1).1.contDiffAt (P.source_open.mem_nhds hp)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hf.differentiable one_ne_zero t).hasDerivAt
  have hc := hCone t ht
  rw [(hGf t ht).eq_of_nhds, (hGf t ht).deriv_eq, hder.deriv]
  exact ⟨hTimes _ (P.maps hp), hFuture _ hp _ hc.2.1 hc.2.2, (P.isometry _ hp _ _) ▸ hc.2.2⟩

/-- An in-patch reachability relation transports when all points on its
causal route are in the comparison source. -/
theorem OpenComparison.maps_reaches {A B : Wait} (P : OpenComparison A B)
    (hTimes : ∀ p ∈ P.target, p.1 ∈ B.times)
    (hFuture : ∀ p ∈ P.source, ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → 0 ≤ (fderiv ℝ P.toFun p v).1)
    {p q : Four} (hpq : Reaches A.metric A.times p q)
    (hInside : ∀ z : Four, Reaches A.metric A.times p z →
      Reaches A.metric A.times z q → z ∈ P.source) :
    Reaches B.metric B.times (P.toFun p) (P.toFun q) := by
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hy hz ih =>
    refine (ih fun w h₁ h₂ => hInside w h₁ (h₂.tail hz)).tail ?_
    obtain ⟨f,h0,h1,hf,hCone⟩ := hz
    rw [← h0, ← h1]
    refine P.maps_causalPiece hTimes hFuture hf hCone ?_
    intro t ht
    have hLeft := Relation.ReflTransGen.single (causalPiece_subinterval hf hCone le_rfl ht.2 ht.1)
    have hRight := Relation.ReflTransGen.single (causalPiece_subinterval hf hCone ht.1 le_rfl ht.2)
    rw [h0] at hLeft
    rw [h1] at hRight
    exact hInside (f t) (hy.trans hLeft) hRight

end QG.Scalar.Geometry
