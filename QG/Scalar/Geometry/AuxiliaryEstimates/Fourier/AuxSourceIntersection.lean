import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Sources with two simultaneous integrability bounds on the same density. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1200000

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The closed diagonal of weighted harmonic L¹ and Lᵖ densities. -/
def SourceIntersection (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ (HarmonicLp 1 × HarmonicLp p) where
  carrier := {u | ∀ l, (u.1 l : Space3 → ℂ) =ᵐ[volume] (u.2 l : Space3 → ℂ)}
  zero_mem' := by
    intro l
    exact (Lp.coeFn_zero ℂ 1 volume).trans (Lp.coeFn_zero ℂ p volume).symm
  add_mem' := by
    intro u v hu hv l
    filter_upwards [hu l, hv l, Lp.coeFn_add (u.1 l) (v.1 l), Lp.coeFn_add (u.2 l) (v.2 l)] with k h₁ h₂ h₃ h₄
    change (u.1 l + v.1 l) k = (u.2 l + v.2 l) k
    rw [h₃, h₄, Pi.add_apply, Pi.add_apply, h₁, h₂]
  smul_mem' := by
    intro a u hu l
    filter_upwards [hu l, Lp.coeFn_smul a (u.1 l), Lp.coeFn_smul a (u.2 l)] with k h₁ h₂ h₃
    change (a • u.1 l) k = (a • u.2 l) k
    rw [h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₁]

private theorem isClosed_lpDiagonal :
    IsClosed {u : Lp ℂ 1 (volume : Measure Space3) × Lp ℂ p (volume : Measure Space3) |
      (u.1 : Space3 → ℂ) =ᵐ[volume] (u.2 : Space3 → ℂ)} := by
  apply IsSeqClosed.isClosed
  intro u v hm ht
  have h₁ := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto v).comp ht)
  have h₂ := tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto v).comp ht)
  exact tendstoInMeasure_ae_unique h₁ (TendstoInMeasure.congr (fun n => (show (u n).1 =ᵐ[volume] (u n).2 from hm n).symm) EventuallyEq.rfl h₂)

private theorem isClosed_sourceIntersection (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (SourceIntersection p : Set (HarmonicLp 1 × HarmonicLp p)) := by
  change IsClosed {u : HarmonicLp 1 × HarmonicLp p | ∀ l, (u.1 l : Space3 → ℂ) =ᵐ[volume] (u.2 l : Space3 → ℂ)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro l
  let A := lp.evalCLM ℂ (fun _ : ℤ => Lp ℂ 1 (volume : Measure Space3)) 1 l
  let B := lp.evalCLM ℂ (fun _ : ℤ => Lp ℂ p (volume : Measure Space3)) 1 l
  exact (isClosed_lpDiagonal (p := p)).preimage ((A.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd))

instance sourceIntersection_complete (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (SourceIntersection p) :=
  (isClosed_sourceIntersection p).completeSpace_coe

/-- The chosen density represents both memberships of an intersection source. -/
def intersectionDensity (s : ℕ) (f : SourceIntersection p) : ModeDensity := sourceDensity s f.val.1

theorem intersectionDensity_eq_second (s : ℕ) (f : SourceIntersection p) (l : ℤ) :
    intersectionDensity s f l =ᵐ[volume] sourceDensity s f.val.2 l := by
  filter_upwards [f.property l] with k hk
  simp only [intersectionDensity, sourceDensity, hk]

theorem intersectionDensity_measurable (s : ℕ) (f : SourceIntersection p) (l : ℤ) :
    Measurable (intersectionDensity s f l) := sourceDensity_measurable s f.val.1 l

theorem modeSourceNorm_intersectionDensity_le_one (s : ℕ) (f : SourceIntersection p) :
    modeSourceNorm s 1 (intersectionDensity s f) ≤ ‖f‖ₑ := by
  rw [intersectionDensity, modeSourceNorm_sourceDensity]
  exact enorm_le_iff_norm_le.mpr (norm_fst_le f.val)

theorem modeSourceNorm_intersectionDensity_le_second (s : ℕ) (f : SourceIntersection p) :
    modeSourceNorm s p (intersectionDensity s f) ≤ ‖f‖ₑ := by
  rw [modeSourceNorm_congr_ae (intersectionDensity_eq_second s f), modeSourceNorm_sourceDensity]
  exact enorm_le_iff_norm_le.mpr (norm_snd_le f.val)

/-- Bundle one density with finite weighted L¹ and Lᵖ prices. -/
def sourceIntersectionOfMode {s : ℕ} {f : ModeDensity} (h₁ : modeSourceNorm s 1 f < ∞)
    (hp : modeSourceNorm s p f < ∞) : SourceIntersection p := by
  refine ⟨(sourceOfMode h₁, sourceOfMode hp), fun l => ?_⟩
  filter_upwards [sourceDensity_sourceOfMode h₁ l, sourceDensity_sourceOfMode hp l] with k hL hR
  exact (congrFun (weightedMode_sourceDensity s (sourceOfMode h₁) l) k).symm.trans
    ((congrArg (fun z => (auxModeWeight s l k : ℂ) * z) (hL.trans hR.symm)).trans
      (congrFun (weightedMode_sourceDensity s (sourceOfMode hp) l) k))

theorem intersectionDensity_sourceIntersectionOfMode {s : ℕ} {f : ModeDensity} (h₁ : modeSourceNorm s 1 f < ∞)
    (hp : modeSourceNorm s p f < ∞) (l : ℤ) :
    intersectionDensity s (sourceIntersectionOfMode h₁ hp) l =ᵐ[volume] f l := sourceDensity_sourceOfMode h₁ l

theorem enorm_sourceIntersectionOfMode {s : ℕ} {f : ModeDensity} (h₁ : modeSourceNorm s 1 f < ∞)
    (hp : modeSourceNorm s p f < ∞) :
    ‖sourceIntersectionOfMode h₁ hp‖ₑ = max (modeSourceNorm s 1 f) (modeSourceNorm s p f) := by
  change ‖(sourceOfMode h₁, sourceOfMode hp)‖ₑ = _
  simp only [← enorm_sourceOfMode h₁, ← enorm_sourceOfMode hp, ← ofReal_norm, Prod.norm_def,
    ENNReal.ofReal_max]

theorem sourceIntersection_eq_of_first {f g : SourceIntersection p} (h : f.val.1 = g.val.1) : f = g := by
  apply Subtype.ext
  refine Prod.ext h ?_
  apply Subtype.ext
  funext l
  apply Lp.ext
  exact (f.property l).symm.trans ((congrArg (fun z : HarmonicLp 1 => (z l : Space3 → ℂ)) h).eventuallyEq.trans (g.property l))

end QG.Scalar.Geometry.AuxiliaryPrice
