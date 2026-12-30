import QG.Scalar.Scattering.LateTime.Waves.LateKernelGram
import QG.Scalar.Scattering.LateTime.Waves.LateSectorTest

/-! From a bounded two-body representative to product configuration
tests with the original normalization and signed date. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private fieldKernel fieldKernelOverlap fieldKernel_measurable fieldKernel_norm
  fieldKernelOverlap_sq_tendsto fieldKernel_test_sq_le from QG.Scalar.Scattering.LateTime.Waves.FieldKernelDecay

local notation "volPair" => (Measure.prod (volume : Measure Space3) (volume : Measure Space3))

/-- The fourth root in the Gram bound accounts for the powers in the
time and translation scales. -/
theorem late_kernel_test : ∃ C ≥ (0 : ℝ), ∀ {t ε D : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
    1 ≤ |t| * ε^24 → 0 ≤ D → ∀ {F : Space3 × Space3 → ℂ}, MemLp F 2 volPair →
    (∃ G, F =ᵐ[volPair] G ∧ LateKernelWindow G (ε^4) (1/(|t| * ε^8)) D) →
    ∀ u v : Space3 → ℂ, MemLp u 2 volume → MemLp v 2 volume →
      (∫ x, ‖u x‖^2) ≤ 1 → (∫ y, ‖v y‖^2) ≤ 1 →
      ‖∫ p, cis (-(t * ‖p.1 + p.2‖)) * F p * (u p.1 * v p.2) ∂volPair‖ ≤
        C*D*ε := by
  obtain ⟨C,hC,hGram⟩ := late_kernel_gram
  let B := Real.sqrt (Real.sqrt C)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨B,hB,?_⟩
  intro t ε D hε ht hD F hF hWindow u v hu hv hu₁ hv₁
  obtain ⟨G,hEq,hG⟩ := hWindow
  have hG₂ := (memLp_congr_ae hEq).mp hF
  have hm := fieldKernel_measurable hG.measurable t
  have hK₂ : MemLp (fieldKernel G t) 2 volPair :=
    hG₂.congr_norm hm.aestronglyMeasurable
      (.of_forall fun p => (fieldKernel_norm G t p).symm)
  have hO₂ := (fieldKernelOverlap_sq_tendsto hG.measurable hG₂).1 t
  have hε₀ := hε.1
  have hη : ε^4 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ hε₀.le hε.2⟩
  have he := hGram (t := t) hη (by rwa [← pow_mul]) hD
    (F := G) (by rwa [← pow_mul])
  let u' := hu.aestronglyMeasurable.mk u
  have hU : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hU₂ := (memLp_congr_ae hU).mp hu
  have hU₁ : (∫ x, ‖u' x‖^2) ≤ 1 :=
    (integral_congr_ae (hU.mono fun x hx => by rw [hx])).symm.le.trans hu₁
  have hTest := fieldKernel_test_sq_le hm hK₂ hO₂
    hu.aestronglyMeasurable.measurable_mk hU₂ hv hU₁ hv₁
  have heq : (∫ p, cis (-(t * ‖p.1+p.2‖)) * F p * (u p.1 * v p.2) ∂volPair) =
      ∫ p, fieldKernel G t p * (u' p.1 * v p.2) ∂volPair := by
    apply integral_congr_ae
    filter_upwards [hEq, Measure.quasiMeasurePreserving_fst.ae hU] with p hp hpu
    change u p.1 = u' p.1 at hpu
    rw [hp,hpu,fieldKernel]
  rw [heq]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ B*D*ε)).mp
  refine hTest.trans ((Real.sqrt_le_iff.mpr ⟨sq_nonneg _,he.trans_eq ?_⟩))
  have hB' : (B^2)^2 = C := by
    unfold B
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hC]
  rw [← hB']
  ring

/-- The same polynomial late threshold controls all axes, for an a.e.
representative supplied separately on each of the finitely many spins. -/
theorem late_configuration_test : ∃ C ≥ (0 : ℝ), ∀ (c : Constants) {t ε D : ℝ},
    ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * ε^24 → 0 ≤ D →
    ∀ {f : Sector 2}, (∀ i, MemLp (fun k => f k i) 2 volume) →
    (∀ i, ∃ G, (fun p : Space3 × Space3 => f ![p.1,p.2] i) =ᵐ[volPair] G ∧
      LateKernelWindow G (ε^4) (1/(|t| * ε^8)) D) →
    ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
        (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • f k)‖ ≤ C*D*ε := by
  obtain ⟨C,hC,hK⟩ := late_kernel_test
  let N : ℝ := Fintype.card (Spins 2)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N*C,by positivity,?_⟩
  intro c t ε D hε ht hD f hf h
  let e : Shell 2 ≃ᵐ Space3 × Space3 := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e.symm volPair volume := (volume_preserving_finTwoArrow Space3).symm e
  rw [mul_assoc N C D,mul_assoc N]
  exact late_sector_test c t hf fun i => hK hε ht hD ((hf i).comp_measurePreserving he) (h i)

end QG.Scalar.Scattering
