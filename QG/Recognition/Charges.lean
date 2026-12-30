import QG.Recognition.Fourier
import QG.Recognition.ExtendedColumns

/-! The joint resolution, its exact time marginal, and necessity of the cone test. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {hbar : ℝ} {k : Gram Label} {l : Extension}

def marginal (S : Spectral H X) {q : X → Y} (hq : Measurable q) : PVM H Y where
  P s := S.P (q ⁻¹' s)
  unit := S.unit
  symm _ hs := S.symm _ (hq hs)
  inter _ _ hs ht := S.inter _ _ (hq hs) (hq ht)
  add D hm hd v := by
    rw [Set.preimage_iUnion]
    exact S.add _ (fun n => hq (hm n)) (fun _ _ h => (hd h).preimage q) v
  law v := (S.law v).map q
  finite v := by let := S.finite v; infer_instance
  mass v s hs := by
    rw [measureReal_def, Measure.map_apply hq hs]
    exact S.mass v _ (hq hs)

theorem marginalBounded (S : Spectral H X) {q : X → Y} (hq : Measurable q)
    {f : Y → ℂ} (hf : IsBoundedBorel f) :
    (marginal S hq).spectral.bounded f = S.bounded (f ∘ q) := by
  have hb : IsBoundedBorel (f ∘ q) := by
    obtain ⟨C, h⟩ := hf.2
    exact ⟨hf.1.comp hq, C, fun x => h (q x)⟩
  apply operatorDiag
  intro v
  rw [boundedDiag _ hf, boundedDiag _ hb]
  exact integral_map hq.aemeasurable hf.1.aestronglyMeasurable

theorem measurableCone : MeasurableSet cone :=
  measurableSet_le measurable_snd.norm measurable_fst

theorem necessaryCone (C : Continuum hbar) : ConeTest hbar C.extended := by
  intro w
  let v := C.column (old w)
  refine ⟨C.charge.law v, C.charge.finite v, (lawZero _ measurableCone.compl v).mpr ?_, ?_⟩
  · rw [C.future, zero_apply]
  intro a
  change ⟪v, C.V a v⟫_ℂ = _
  rw [C.translates, boundedDiag _ (charBB hbar a)]

theorem necessaryK4 (C : Continuum hbar) : K4 hbar C.kernel C.extended :=
  necessaryExtension C (necessaryCone C)

theorem zeroBySupport {ι : Type} {x : ι → H.E} (hx : Total x) (B : Spectral H X)
    {s : Set X} (hs : MeasurableSet s) (h : ∀ i, B.law (x i) s = 0) :
    B.P s = 0 :=
  onTotal hx fun i => (lawZero B hs _).mp (h i)

variable {S : System Label H.E hbar}

theorem jointResolution (hs : Total S.column) (E : EndAction S l) (hc : ConeTest hbar l) :
    ∃ B : Spectral H Four, B.P coneᶜ = 0 ∧
      ∀ a v, E.V a v = B.bounded (character hbar a) v := by
  choose μ hf hm hh using hc
  have ht (w : Words) (a : Four) :
      ⟪S.column w, E.V a (S.column w)⟫_ℂ = ∫ p, character hbar a p ∂μ w := by
    rw [← E.old_eq, E.shift, E.gram, hh]
  obtain ⟨B, hb, hv⟩ := spectralOfCharacters (character hbar) (charBB _) (charZero _)
    (charAdd _) (charNeg _) (charDetermines S.hbar_pos) E.V E.law hs hf ht
  refine ⟨B, zeroBySupport hs B measurableCone.compl ?_, hv⟩
  intro w
  rw [hb, hm]

theorem positiveMarginal (B : Spectral H Four) (hb : B.P coneᶜ = 0) :
    Spectrum.nonnegative (marginal B measurable_fst).spectral := by
  let s : Set Four := Prod.fst ⁻¹' Set.Iio 0
  have hs : s ⊆ coneᶜ := fun p hp h =>
    not_le.mpr (show p.1 < 0 from hp) ((norm_nonneg p.2).trans h)
  change B.P s = 0
  have he := B.inter s _ (measurable_fst measurableSet_Iio) measurableCone.compl
  rw [Set.inter_eq_left.mpr hs, hb, mul_zero] at he
  exact he

theorem marginalWait (E : EndAction S l) (B : Spectral H Four)
    (hb : ∀ a v, E.V a v = B.bounded (character hbar a) v) (t : ℝ) (v : H.E) :
    S.act (.wait t) v = (marginal B measurable_fst).spectral.bounded (forward hbar t) v := by
  have he : character hbar (-t, 0) = forward hbar t ∘ Prod.fst := by
    ext p
    simp [character, forward, neg_div]
  rw [← E.time, hb, he, marginalBounded _ _ (forwardBB _ _)]

theorem stationaryLaw (S : System Label H.E hbar) (B : Spectrum H)
    (hb : ∀ t v, S.act (.wait t) v = B.bounded (forward hbar t) v) :
    B.law S.vacuum = Measure.dirac 0 := by
  let := B.finite S.vacuum
  apply forwardDetermines S.hbar_pos
  intro t
  rw [← boundedDiag B (forwardBB _ _), ← hb, S.stationary, S.normalized, integral_dirac]
  simp [forward]

theorem stationaryZero (S : System Label H.E hbar) (B : Spectrum H)
    (hb : ∀ t v, S.act (.wait t) v = B.bounded (forward hbar t) v) :
    Graph B.operator S.vacuum 0 := by
  let f := fun e : ℝ => (e : ℂ)
  have hm : Measurable f := Complex.measurable_ofReal
  have hv : S.vacuum ∈ (B.mult f).domain := by
    rw [B.domain _ hm, stationaryLaw S B hb]
    exact integrable_dirac (by finiteness)
  refine ⟨hv, ?_⟩
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have he := graphNorm B hm (v := S.vacuum) (w := B.mult f ⟨_, hv⟩) ⟨hv, rfl⟩
  rw [stationaryLaw S B hb, integral_dirac] at he
  simpa [f, Spectrum.operator] using he

end QG.Recognition
