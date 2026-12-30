import QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Fixed smooth localization of a family of active slices above a
positive invariant mass. The cutoff precedes active symmetrization. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped ContDiff
namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private symmetrize_pointwise_perm from QG.Scalar.Scattering.Radial.OccupationRadialValid

variable {c : Constants} {r : ℕ} {P : Set (Shell r)} {F : Set (Sector r)}

private theorem late_mask (hP : IsCompact P) {μ : ℝ} (hμ : 0 < μ) :
    ∃ f : Shell r → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ p, f p ∈ Icc 0 1) ∧ (∀ p, f p ≠ 0 → μ/2 ≤ invariantMass (total p)) ∧
      ∀ p ∈ P, μ ≤ invariantMass (total p) → f p = 1 := by
  obtain ⟨R,hR⟩ := hP.isBounded.subset_ball (0 : Shell r)
  let M (p : Shell r) := invariantMass (total p)
  have hm : Continuous M := by unfold M invariantMass minkowski total nullVec; fun_prop
  let U := ball (0 : Shell r) R ∩ {p | μ/2 < M p}
  let V := P ∩ {p | μ ≤ M p}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const hm)
  have hc : IsClosed V := hP.isClosed.inter (isClosed_le continuous_const hm)
  have hVU : V ⊆ U := fun p hp => ⟨hR hp.1, (half_lt_self hμ).trans_le hp.2⟩
  obtain ⟨f,hf,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hc hVU
  refine ⟨f,hf,?_,fun p => hb (mem_range_self p),fun p hp => ?_,
    fun p hp hm => (he p).mp ⟨hp,hm⟩⟩
  · exact (isCompact_closedBall (0 : Shell r) R).of_isClosed_subset isClosed_closure
      (closure_minimal ((hs.le.trans inter_subset_left).trans ball_subset_closedBall)
        isClosed_closedBall)
  · exact (show p ∈ U from hs.le hp).2.le

private theorem late_mask_smooth (hP : IsCompact P) (hp : ∀ p ∈ P, ∀ i, p i ≠ 0)
    (hF : SmoothPackets c F P) {μ : ℝ} {f : Shell r → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hb : ∀ p, f p ∈ Icc 0 1)
    (hs : ∀ p, f p ≠ 0 → μ/2 ≤ invariantMass (total p)) :
    SmoothPackets c ((fun (u : Sector r) p i => f p • u p i) '' F)
      (P ∩ {p | μ/2 ≤ invariantMass (total p)}) := by
  let M (p : Shell r) := invariantMass (total p)
  have hm : Continuous M := by unfold M invariantMass minkowski total nullVec; fun_prop
  have hQ := hP.inter_right (isClosed_le (continuous_const (y := μ/2)) hm)
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨⟨hO,hU⟩,_,hD⟩ := hF.1 u hu
    have h : supported (P ∩ {p | μ/2 ≤ invariantMass (total p)})
        (fun p i => f p • u p i) := by
      refine ⟨⟨fun i => ?_,?_⟩,?_⟩
      · refine (hO.1 i).norm.mono'
          (hf.continuous.aestronglyMeasurable.smul (hO.1 i).aestronglyMeasurable) ?_
        refine Eventually.of_forall fun p => ?_
        rw [norm_smul,Real.norm_of_nonneg (hb p).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb p).2
      · filter_upwards [hO.2] with p hscreen i l
        simp only [Complex.real_smul]
        exact Boson.screen_smul (f p : ℂ) (hscreen i l)
      · filter_upwards [hU] with p hzero hz
        funext i
        by_cases hp' : p ∈ P
        · have hf' : f p = 0 := by
            by_contra hne
            exact hz ⟨hp',hs p hne⟩
          simp [hf']
        · simp [hzero hp']
    exact ⟨h,ordered_cartesian_supported c hQ (fun p h => hp p h.1) h,
      fun i m => (hf.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).smul (hD i m)⟩
  · intro m
    obtain ⟨C,hC,hb'⟩ := hc.exists_bound_iteratedFDeriv hf m
    choose D hD using hF.2
    refine ⟨∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * C * D (m-i),?_⟩
    rintro _ ⟨u,hu,rfl⟩ j p
    have hg : ContDiff ℝ ∞ (fun p => u p j) := contDiff_infty.mpr ((hF.1 u hu).2.2 j)
    refine (norm_iteratedFDeriv_smul_le hf hg p (n := m) (by simp)).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb' i (by simpa using hi) p) (by positivity))
      (hD (m-i) u hu j p) (norm_nonneg _) (by positivity)

/-- Trim a smooth active family without changing any symmetric label
at mass at least μ, or adding any points to its support. -/
theorem late_mass_trim (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ p ∈ P, ∀ i, δ ≤ ‖p i‖) (hF : SmoothPackets c F P) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (Q : Set (Shell r)) (G : Set (Sector r)), IsCompact Q ∧
      (∀ k ∈ Q, (∀ i, min δ (μ/2) ≤ ‖k i‖) ∧ min δ (μ/2) ≤ invariantMass (total k)) ∧
      SmoothPackets c G Q ∧ ∀ u ∈ F, symmetrize u = u → ∃ v ∈ G,
        ∀ q, (u q = 0 → symmetrize v q = 0) ∧
          (μ ≤ invariantMass (total q) → symmetrize v q = u q) := by
  obtain ⟨f,hf,hc,hb,hs,he⟩ := late_mask hP hμ
  have h := late_mask_smooth hP (fun p hk i => norm_pos_iff.mp (hδ.trans_le (hp p hk i)))
    hF hf hc hb hs
  have hm : Continuous (fun p : Shell r => invariantMass (total p)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  refine ⟨_,_,hP.inter_right (isClosed_le (continuous_const (y := μ/2)) hm),fun p h =>
    ⟨fun i => (min_le_left _ _).trans (hp p h.1 i),(min_le_right _ _).trans h.2⟩,h,?_⟩
  intro u hu hu'
  refine ⟨_,mem_image_of_mem _ hu,fun q => ?_⟩
  have hperm (σ : Equiv.Perm (Fin r)) (i : Spins r) : u (q ∘ σ) (i ∘ σ) = u q i := by
    simpa only [hu'] using symmetrize_pointwise_perm u σ q i
  constructor
  · intro hz
    funext i
    simp only [symmetrize,hperm,hz,Pi.zero_apply,smul_zero,Finset.sum_const_zero,zero_div]
  · intro hmass
    funext i
    refine Eq.trans ?_ (congrFun (congrFun hu' q) i)
    unfold symmetrize
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hn : u (q ∘ σ) (i ∘ σ) = 0
    · simp only [hn,smul_zero]
    · dsimp only
      rw [he _ (fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu hn)
        (by rw [total_perm]; exact hmass),one_smul]

end QG.Scalar.Scattering
