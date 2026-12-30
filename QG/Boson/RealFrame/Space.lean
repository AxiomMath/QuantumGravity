import QG.ScalarModel.WickField
import QG.Boson.Products
import QG.Boson.LegActions
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Boson
open ScalarModel

private theorem frame_reflection : Measure.QuasiMeasurePreserving
    (fun k : Space3 => -k) volume volume :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving

theorem realMate_congr {f g : Amp} (h : f =ᵐ[volume] g) :
    realMate f =ᵐ[volume] realMate g := by
  filter_upwards [frame_reflection.ae h] with k hk
  funext a
  rw [realMate, realMate, hk]

theorem realFrame_pair_congr {f f' g g' : Amp}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : pairAmp f g = pairAmp f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with k hk hk'
  rw [hk, hk']

theorem realSection_pair_real {f g : Amp} (hf : RealSection f) (hg : RealSection g) :
    ((pairAmp f g).re : ℂ) = pairAmp f g := by
  have h := (mate_pair f g).symm.trans (realFrame_pair_congr hf.2 hg.2)
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im h
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

theorem mate_add_apply (f g : Amp) : realMate (f + g) = realMate f + realMate g := by
  funext k a
  simp [realMate]

theorem mate_smul_apply (c : ℂ) (f : Amp) :
    realMate (c • f) = conj c • realMate f := by
  funext k a
  simp [realMate, smul_eq_mul]

theorem real_frame_complex_total {e : ℕ → Amp} (he : RealFrame e) {f : Amp}
    (hf : Amplitude f) (h : ∀ j, pairAmp (e j) f = 0) : f =ᵐ[volume] 0 := by
  let m := realMate f
  let u := f + m
  let v := Complex.I • (f + (-1 : ℂ) • m)
  have hm : Amplitude m := mate_valid hf
  have hmate : realMate m = f := mate_involutive f
  have hreal : RealSection u := by
    refine ⟨amplitude_add hf hm, Filter.Eventually.of_forall ?_⟩
    simp only [u, mate_add_apply, hmate]
    intro k
    exact add_comm _ _
  have himag : RealSection v := by
    refine ⟨amplitude_smul _ (amplitude_add hf (amplitude_smul _ hm)),
      Filter.Eventually.of_forall ?_⟩
    intro k
    simp only [v, mate_smul_apply, mate_add_apply, hmate, map_neg, map_one, Complex.conj_I]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horthMate j : pairAmp (e j) m = 0 := by
    calc
      _ = pairAmp (realMate (e j)) (realMate f) :=
          (realFrame_pair_congr (he.1 j).2 Filter.EventuallyEq.rfl).symm
      _ = 0 := by rw [mate_pair, h, map_zero]
  have horthReal j : pairAmp (e j) u = 0 := by
    dsimp only [u]
    rw [pair_add_right hf hm (he.1 j).1, h, horthMate, zero_add]
  have horthImag j : pairAmp (e j) v = 0 := by
    dsimp only [v]
    rw [pair_smul_right, pair_add_right hf (amplitude_smul _ hm) (he.1 j).1,
      pair_smul_right, h, horthMate, mul_zero, add_zero, mul_zero]
  filter_upwards [he.2.2 u hreal horthReal, he.2.2 v himag horthImag] with k huk hvk
  funext i
  have h₁ := congrFun huk i
  have h₂ := congrFun hvk i
  change f k i + m k i = 0 at h₁
  change Complex.I * (f k i + (-1 : ℂ) * m k i) = 0 at h₂
  have h₃ := (mul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero
  change f k i = 0
  linear_combination (h₁ + h₃) / 2

abbrev RealFrameFibre := EuclideanSpace ℂ Component

abbrev RealFrameAmbient := Lp RealFrameFibre 2 (volume : Measure Space3)

def frameRep (v : RealFrameAmbient) : Amp := fun k i => v k i

def FrameConstraints (f : Amp) : Prop :=
  (∀ᵐ k ∂volume, Screen k (f k)) ∧ realMate f =ᵐ[volume] f

private theorem frame_constraints_congr {f g : Amp} (h : f =ᵐ[volume] g)
    (hf : FrameConstraints f) : FrameConstraints g := by
  refine ⟨?_, (realMate_congr h).symm.trans (hf.2.trans h)⟩
  filter_upwards [hf.1, h] with k hk hfg using hfg ▸ hk

private theorem frame_constraints_zero : FrameConstraints (0 : Amp) :=
  ⟨Filter.Eventually.of_forall screen_zero,
    Filter.Eventually.of_forall fun k => funext fun a => by simp [realMate]⟩

private theorem frame_constraints_add {f g : Amp}
    (hf : FrameConstraints f) (hg : FrameConstraints g) : FrameConstraints (f + g) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1, hg.1] with k hkf hkg using screen_add hkf hkg
  · rw [mate_add_apply]
    exact hf.2.add hg.2

private theorem frame_constraints_smul {f : Amp} (c : ℝ) (hf : FrameConstraints f) :
    FrameConstraints ((c : ℂ) • f) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1] with k hk using screen_smul (c : ℂ) hk
  · rw [mate_smul_apply, Complex.conj_ofReal]
    exact hf.2.const_smul _

local instance : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

def realFrameSpace : Submodule ℝ RealFrameAmbient where
  carrier := {v | FrameConstraints (frameRep v)}
  zero_mem' := by
    apply frame_constraints_congr (f := (0 : Amp)) _ frame_constraints_zero
    filter_upwards [Lp.coeFn_zero RealFrameFibre 2 (volume : Measure Space3)] with k hk
    exact congrArg WithLp.ofLp hk.symm
  add_mem' := by
    intro v w hv hw
    apply frame_constraints_congr (f := frameRep v + frameRep w) _ (frame_constraints_add hv hw)
    filter_upwards [Lp.coeFn_add v w] with k hk
    exact congrArg WithLp.ofLp hk.symm
  smul_mem' := by
    intro c v hv
    apply frame_constraints_congr (f := (c : ℂ) • frameRep v) _ (frame_constraints_smul c hv)
    filter_upwards [Lp.coeFn_smul (c : ℂ) v] with k hk
    exact congrArg WithLp.ofLp hk.symm

instance : InnerProductSpace ℝ realFrameSpace := Submodule.innerProductSpace realFrameSpace

theorem frame_screen_closed (k : Space3) : IsClosed {v : Fibre | Screen k v} := by
  simp only [Screen, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_apply (tt i j)) (continuous_apply (tt j i))).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (tt i i)) continuous_const
  · exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply (tt i j))) continuous_const

private theorem realFrameSpace_closed : IsClosed (realFrameSpace : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  change FrameConstraints (frameRep w)
  have hvalid (m : ℕ) : FrameConstraints (frameRep (v (u m))) := hv (u m)
  have hs : ∀ᵐ k ∂volume, ∀ m, Screen k (frameRep (v (u m)) k) :=
    ae_all_iff.mpr fun m => (hvalid m).1
  have hm : ∀ᵐ k ∂volume, ∀ m, realMate (frameRep (v (u m))) k = frameRep (v (u m)) k :=
    ae_all_iff.mpr fun m => (hvalid m).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hs] with k hk hsk
    change frameRep w k ∈ {v : Fibre | Screen k v}
    refine (frame_screen_closed k).mem_of_tendsto
      (b := atTop) (f := fun m => frameRep (v (u m)) k) ?_ (Eventually.of_forall hsk)
    exact tendsto_pi_nhds.mpr fun a =>
      (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk
  · filter_upwards [hu, frame_reflection.ae hu, hm] with k hk hk' hmk
    funext a
    have hleft : Tendsto (fun m => realMate (frameRep (v (u m))) k a) atTop
        (𝓝 (realMate (frameRep w) k a)) :=
      Complex.continuous_conj.continuousAt.tendsto.comp
        ((PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk')
    have hright := (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk
    rw [show (fun m => realMate (frameRep (v (u m))) k a) =
      (fun m => frameRep (v (u m)) k a) from funext (fun m => congrFun (hmk m) a)] at hleft
    exact tendsto_nhds_unique hleft hright

instance : CompleteSpace realFrameSpace := realFrameSpace_closed.completeSpace_coe

instance : SeparableSpace realFrameSpace := by
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.separableSpace

theorem frameRep_real (v : realFrameSpace) : RealSection (frameRep v) :=
  ⟨⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp
    (v : RealFrameAmbient), v.2.1⟩, v.2.2⟩

def packFrame (f : Amp) : Space3 → RealFrameFibre :=
  fun k => WithLp.toLp 2 (f k)

theorem packFrame_memLp (f : Amp) (hf : Amplitude f) :
    MemLp (packFrame f) 2 volume :=
  (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval hf.1)

theorem packFrame_rep (f : Amp) (hf : Amplitude f) :
    frameRep ((packFrame_memLp f hf).toLp (packFrame f)) =ᵐ[volume] f := by
  filter_upwards [(packFrame_memLp f hf).coeFn_toLp] with k hk
  exact congrArg WithLp.ofLp hk

def realFrameOfAmp (f : Amp) (hf : RealSection f) : realFrameSpace :=
  ⟨(packFrame_memLp f hf.1).toLp (packFrame f),
    frame_constraints_congr (packFrame_rep f hf.1).symm ⟨hf.1.2, hf.2⟩⟩

theorem realFrameOfAmp_rep (f : Amp) (hf : RealSection f) :
    frameRep (realFrameOfAmp f hf) =ᵐ[volume] f :=
  packFrame_rep f hf.1

theorem realFrame_rep_zero : frameRep (0 : RealFrameAmbient) =ᵐ[volume] 0 := by
  filter_upwards [Lp.coeFn_zero RealFrameFibre 2 (volume : Measure Space3)] with k hk
  exact congrArg WithLp.ofLp hk

theorem realFrame_inner_rep (v w : realFrameSpace) :
    ⟪v, w⟫_ℝ = (pairAmp (frameRep v) (frameRep w)).re := by
  change (⟪(v : RealFrameAmbient), (w : RealFrameAmbient)⟫_ℂ).re = _
  simp only [pairAmp, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply', frameRep]

theorem realFrame_pair_rep (v w : realFrameSpace) :
    pairAmp (frameRep v) (frameRep w) = (⟪v, w⟫_ℝ : ℂ) := by
  rw [realFrame_inner_rep, realSection_pair_real (frameRep_real v) (frameRep_real w)]

end QG.Boson
