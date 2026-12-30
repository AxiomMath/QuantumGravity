import QG.Witness.Condition
import QG.ScalarModel.AdaptiveRead

/-! Pass between the integrated record semantics and the instrument
law. Keep the whole joint record in a second reading. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]

theorem Ensemble.eventNormal (V : Ensemble K Y) {D : Set Y} (hd : MeasurableSet D) :
    ∃ v : ℕ → K.E, Summable (fun i => ‖v i‖ ^ 2) ∧ (∑' i, ‖v i‖ ^ 2) ≤ 1 ∧
      ∀ B, V.read D B = ∑' i, ⟪v i,B (v i)⟫_ℂ := by
  rcases (measureReal_nonneg (μ := V.law) (s := D)).eq_or_lt with hz | hp
  · have he : V.law D = 0 := (measureReal_eq_zero_iff).mp hz.symm
    exact ⟨fun _ => 0,by simp,by simp,by simp [read,setIntegral_measure_zero _ he]⟩
  let σ := (V.condition D hp).average
  let a := Real.sqrt (V.law.real D)
  have ha : a ^ 2 = V.law.real D := Real.sq_sqrt hp.le
  refine ⟨fun n => (a : ℂ) • σ.vec n,?_,?_,fun B => ?_⟩
  · simpa only [normScaled] using σ.trace_one.summable.mul_left (a ^ 2)
  · simp only [normScaled,tsum_mul_left,σ.trace_one.tsum_eq,mul_one,ha]
    exact measureReal_le_one
  rw [V.conditionalAverage hp hd,← ha]
  change a ^ 2 • σ.read B = _
  simp only [Complex.real_smul,Complex.ofReal_mul,Density.read,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,tsum_mul_left,_root_.sq,mul_assoc]

variable [StandardBorelSpace S] [StandardBorelSpace Y] (I : Instrument H K S Y)
    (s : S) (ρ : State H)

def outcome : Ensemble K Y :=
  let V := advance (initial () ρ) (controlled I (fun _ => s) measurable_const)
  { law := V.law.map Prod.snd
    normalized := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr V.normalized
    state y := V.state ((),y)
    readings B := (V.readings B).comp measurable_prodMk_left }

theorem outcomeRead {D : Set Y} (hd : MeasurableSet D) (B : Op K) :
    (outcome I s ρ).read D B = ρ.read ((I.event s D).pull B) := by
  let J := controlled I (fun _ : Unit => s) measurable_const
  let V := advance (initial () ρ) J
  change (∫ y in D, (V.state ((),y)).read B ∂V.law.map Prod.snd) = _
  rw [setIntegral_map (f := fun y => (V.state ((),y)).read B)
    hd ((V.readings B).comp measurable_prodMk_left).aestronglyMeasurable
    measurable_snd.aemeasurable]
  change V.read (Prod.snd ⁻¹' D) B = _
  rw [advanceRead (initial () ρ) J (measurable_snd hd)]
  simp only [initial,integral_dirac]
  rfl

theorem disintegration :
    Transport.disintegrates I s ρ (outcome I s ρ).law (outcome I s ρ).state := by
  let V := outcome I s ρ
  refine ⟨⟨V.normalized,fun D hd => ?_⟩,fun B =>
    ⟨V.readings B,V.integrable B,fun _ hd => outcomeRead I s ρ hd B⟩⟩
  rw [Operation.probability,← outcomeRead I s ρ hd,Ensemble.readUnit,Complex.ofReal_re]

end QG.Witness
