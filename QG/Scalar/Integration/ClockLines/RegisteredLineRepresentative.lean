import QG.Canonical.BlackHoles.ReleasedColumn
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of the iterated release Fourier integral on the original
label and frequency coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn
  (JointIndex ReleaseIndex releaseFourier momentumFourier shiftedWindow doubleFourier)

set_option autoImplicit false

private theorem lineRepresentative_strong (H : Hilbert) (g : 𝓢(ℝ, ℝ)) (b : ℝ)
    (f : ReleaseIndex → H.E) (hf : StronglyMeasurable f) :
    StronglyMeasurable (releaseFourier (H := H) g b f) := by
  let A := JointIndex × Space3
  let window (q : Front.Fine) (s : ℝ) := (Real.sqrt (K q.1))⁻¹ * g (s / K q.1)
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hK : Measurable (fun q : Front.Fine => K q.1) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ => Real.sqrt (r n))).comp
      measurable_fst.fst
  have hWindow : Measurable (fun a : Front.Fine × ℝ => window a.1 a.2) := by
    have hScale : Measurable (fun a : Front.Fine × ℝ => K a.1.1) :=
      hK.comp measurable_fst
    exact (Real.continuous_sqrt.measurable.comp hScale).inv.mul
      (g.continuous.measurable.comp (measurable_snd.div hScale))
  have hHard : StronglyMeasurable (fun a : A × ℝ =>
      hardTransform (H := H) (window a.1.1.1) (fun u => f (a.1.1.1, u, a.1.2))
        a.2 a.1.1.2.1) := by
    have hDiff : Measurable (fun z : (A × ℝ) × ℝ => z.2 - z.1.2) := by fun_prop
    have hWeight : Measurable (fun z : (A × ℝ) × ℝ =>
        (window z.1.1.1.1 (z.2 - z.1.2) : ℂ) *
          cis (-z.1.1.1.2.1 * (z.2 - z.1.2))) :=
      (Complex.continuous_ofReal.measurable.comp
        (hWindow.comp (measurable_fst.fst.fst.fst.prodMk hDiff))).mul
        (hcis.measurable.comp (measurable_fst.fst.fst.snd.fst.neg.mul hDiff))
    have hInput : Measurable (fun z : (A × ℝ) × ℝ => (z.1.1.1.1, z.2, z.1.1.2)) :=
      measurable_fst.fst.fst.fst.prodMk (measurable_snd.prodMk measurable_fst.fst.snd)
    exact (hWeight.stronglyMeasurable.smul (hf.comp_measurable hInput)).integral_prod_right'
      |>.const_smul ((Real.sqrt (2 * Real.pi))⁻¹)
  have hDouble : StronglyMeasurable (fun a : A =>
      doubleFourier (H := H) (window a.1.1) (fun u => f (a.1.1, u, a.2)) a.1.2.1 a.1.2.2.1) := by
    have hPhase : Measurable (fun z : A × ℝ => cis (-z.1.1.2.2.1 * z.2)) :=
      hcis.measurable.comp (measurable_fst.fst.snd.snd.fst.neg.mul measurable_snd)
    exact (hPhase.stronglyMeasurable.smul hHard).integral_prod_right'
      |>.const_smul ((Real.sqrt (2 * Real.pi))⁻¹)
  have hShear : Measurable (fun a : A => cis (b * a.1.2.1 ^ 2 / 2)) :=
    hcis.measurable.comp ((measurable_const.mul (measurable_fst.snd.fst.pow_const 2)).div_const 2)
  have hMomentum : Measurable (fun a : A => cis (-⟪a.2,a.1.2.2.2⟫_ℝ)) :=
    hcis.measurable.comp (measurable_snd.inner measurable_fst.snd.snd.snd).neg
  exact (hMomentum.stronglyMeasurable.smul (hShear.stronglyMeasurable.smul hDouble))
    |>.integral_prod_right' |>.const_smul ((2 * Real.pi) ^ (-3 / 2 : ℝ))

/-- The canonical release Fourier integral is jointly almost everywhere strongly
measurable for square-integrable input on the original label and recoil product. -/
theorem lineRepresentative (H : Hilbert) (μ : Measure Front.Fine) [IsFiniteMeasure μ]
    (g : 𝓢(ℝ, ℝ)) (b : ℝ) (f : ReleaseIndex → H.E) (hf : MemLp f 2 (μ.prod volume)) :
    AEStronglyMeasurable (releaseFourier (H := H) g b f)
      (μ.prod (volume : Measure (ℝ × ℝ × Space3))) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have he : f₀ =ᵐ[μ.prod (volume : Measure Four)] f :=
    hf.aestronglyMeasurable.ae_eq_mk.symm
  have hLabel : ∀ᵐ q ∂μ, ∀ p : ℝ × ℝ × Space3,
      releaseFourier (H := H) g b f₀ (q, p) = releaseFourier (H := H) g b f (q, p) := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with q hq p
    have hSwap : ∀ᵐ a ∂(volume : Measure Space3).prod (volume : Measure ℝ),
        f₀ (q, a.2, a.1) = f (q, a.2, a.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq
    let w (s : ℝ) := (Real.sqrt (K q.1))⁻¹ * g (s / K q.1)
    change momentumFourier (H := H)
      (fun X => shiftedWindow (H := H) w (fun u => f₀ (q, u, X)) b p.1 p.2.1) p.2.2 =
        momentumFourier (H := H)
          (fun X => shiftedWindow (H := H) w (fun u => f (q, u, X)) b p.1 p.2.1) p.2.2
    unfold momentumFourier
    congr 1
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with X hX
    have hHard : (fun v => hardTransform (H := H) w (fun u => f₀ (q, u, X)) v p.1) =
        fun v => hardTransform (H := H) w (fun u => f (q, u, X)) v p.1 := by
      funext v
      unfold hardTransform
      congr 1
      exact integral_congr_ae (hX.mono fun _ hu => by
        dsimp only
        rw [hu])
    simp only [shiftedWindow, doubleFourier, hHard]
  have hm := lineRepresentative_strong H g b f₀ hf.aestronglyMeasurable.stronglyMeasurable_mk
  refine hm.aestronglyMeasurable.congr ?_
  exact (Measure.quasiMeasurePreserving_fst.ae hLabel).mono fun a ha => ha a.2

end QG.Scalar.Integration.RegisteredClockBlocks
