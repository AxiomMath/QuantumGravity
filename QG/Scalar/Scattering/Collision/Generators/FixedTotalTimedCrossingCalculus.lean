import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel
import QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Differentiation of a jointly smooth integrand on the original time triangle. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open private iteratedDeriv_eq_prescribed from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds

theorem isCompact_mixedDuhamelTimes : IsCompact mixedDuhamelTimes := by
  have hc : IsClosed mixedDuhamelTimes :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)))
    |>.of_isClosed_subset hc (fun _ hs =>
      ⟨⟨hs.1,hs.2.1.trans hs.2.2⟩,⟨hs.1.trans hs.2.1,hs.2.2⟩⟩)

theorem mixedDuhamelTimes_abs (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
    |s.2 - s.1| ≤ 1 ∧ |s.2 - 1| ≤ 1 ∧ |s.1| ≤ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₃), abs_of_nonneg h₁]
  exact ⟨by linarith,by linarith,by linarith⟩

private def timeTriangleLogJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × (ℝ × ℝ) → E) : ℕ → ℝ × (ℝ × ℝ) → E
  | 0 => F
  | n+1 => fun p => fderiv ℝ (timeTriangleLogJet F n) p (1,0)

private theorem contDiffOn_timeTriangleLogJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) (F : ℝ × (ℝ × ℝ) → E)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n F (Prod.fst ⁻¹' S)) :
    ∀ k n : ℕ, ContDiffOn ℝ n (timeTriangleLogJet F k) (Prod.fst ⁻¹' S) := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih =>
    intro n
    exact ((ih (n+1)).fderiv_of_isOpen (hS.preimage continuous_fst) (by simp)).clm_apply contDiffOn_const

private theorem hasDerivAt_timeTriangleLogJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hS : IsOpen S) (F : ℝ × (ℝ × ℝ) → E)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n F (Prod.fst ⁻¹' S))
    (k : ℕ) (s : ℝ × ℝ) (x : ℝ) (hx : x ∈ S) :
    HasDerivAt (fun y => timeTriangleLogJet F k (y,s)) (timeTriangleLogJet F (k+1) (x,s)) x := by
  have hV : IsOpen (Prod.fst ⁻¹' S : Set (ℝ × (ℝ × ℝ))) := hS.preimage continuous_fst
  have hVx : (x,s) ∈ (Prod.fst ⁻¹' S : Set (ℝ × (ℝ × ℝ))) := hx
  have hD := ((contDiffOn_timeTriangleLogJet hS F hF k 1 (x,s) hVx).contDiffAt
    (hV.mem_nhds hVx)).differentiableAt (by simp)
  exact hD.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))

/-- For each finite order joint smoothness on the parameter chart permits
differentiation on the full restricted Lebesgue time triangle. -/
theorem timeTriangle_integral_logJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set ℝ} (hS : IsOpen S) (F : ℝ × (ℝ × ℝ) → E)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n F (Prod.fst ⁻¹' S)) :
    let G (x : ℝ) := ∫ s, F (x,s) ∂mixedDuhamelMeasure
    (∀ n : ℕ, ContDiffOn ℝ n G S) ∧
    ∀ k : ℕ, ∀ x ∈ S,
      iteratedDeriv k G x =
        ∫ s, iteratedDeriv k (fun y => F (y,s)) x ∂mixedDuhamelMeasure := by
  intro G
  let J (k : ℕ) (x : ℝ) := ∫ s, timeTriangleLogJet F k (x,s) ∂mixedDuhamelMeasure
  have hV : IsOpen (Prod.fst ⁻¹' S : Set (ℝ × (ℝ × ℝ))) := hS.preimage continuous_fst
  have hCont (k : ℕ) (x : ℝ) (hx : x ∈ S) :
      Continuous (fun s => timeTriangleLogJet F k (x,s)) :=
    (contDiffOn_timeTriangleLogJet hS F hF k 0).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => hx)
  have hJoint (k : ℕ) (x : ℝ) (hx : x ∈ S) (s : ℝ × ℝ) :
      ContinuousAt (timeTriangleLogJet F k) (x,s) :=
    (((contDiffOn_timeTriangleLogJet hS F hF k 0) (x,s)
      (show (x,s) ∈ (Prod.fst ⁻¹' S : Set (ℝ × (ℝ × ℝ))) from hx)).contDiffAt
        (hV.mem_nhds hx)).continuousAt
  have hDeriv (k : ℕ) (x : ℝ) (hx : x ∈ S) : HasDerivAt (J k) (J (k+1) x) x := by
    obtain ⟨B,hB⟩ := (isCompact_mixedDuhamelTimes.image (hCont (k+1) x hx).norm).bddAbove
    let C := max 0 B + 1
    have hN : ∀ᶠ y in 𝓝 x, ∀ s ∈ mixedDuhamelTimes, ‖timeTriangleLogJet F (k+1) (y,s)‖ ≤ C := by
      apply isCompact_mixedDuhamelTimes.eventually_forall_of_forall_eventually
      intro s hs
      have hle : ‖timeTriangleLogJet F (k+1) (x,s)‖ ≤ B := hB ⟨s,hs,rfl⟩
      have hlt : ‖timeTriangleLogJet F (k+1) (x,s)‖ < C :=
        hle.trans_lt ((le_max_right 0 B).trans_lt (lt_add_one _))
      exact ((hJoint (k+1) x hx s).norm.eventually (Iio_mem_nhds hlt)).mono fun _ hy => hy.le
    let W := {y | ∀ s ∈ mixedDuhamelTimes, ‖timeTriangleLogJet F (k+1) (y,s)‖ ≤ C} ∩ S
    have hW : W ∈ 𝓝 x := inter_mem hN (hS.mem_nhds hx)
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := W)
      (bound := fun _ => C) hW ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
    · exact (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hx).mono
        (fun y hy => (hCont k y hy).aestronglyMeasurable)
    · exact (hCont k x hx).continuousOn.integrableOn_compact isCompact_mixedDuhamelTimes
    · exact (hCont (k+1) x hx).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_mixedDuhamelTimes] with s hs y hy
      exact hy.1 s hs
    · exact ae_of_all _ fun s y hy => hasDerivAt_timeTriangleLogJet hS F hF k s y hy.2
  refine ⟨fun n => contDiffOn_of_prescribed_logJets hS J n
    (fun k _ x hx => (hDeriv k x hx).continuousAt.continuousWithinAt) (fun k _ => hDeriv k),?_⟩
  intro k x hx
  rw [show G = J 0 from rfl,iteratedDeriv_eq_prescribed hS J k (fun j _ => hDeriv j) k le_rfl x hx]
  apply integral_congr_ae
  exact ae_of_all _ fun s =>
    (iteratedDeriv_eq_prescribed hS (fun j y => timeTriangleLogJet F j (y,s)) k
      (fun j _ y hy => hasDerivAt_timeTriangleLogJet hS F hF j s y hy) k le_rfl x hx).symm

end QG.Scalar.Scattering
