import QG.Scalar.Fields.Operators.Continuity
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The real dual of the physical one-particle norm on Schwartz labels.
The representative is a transverse amplitude, with the Peierls convention. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson

local instance dualRealInner : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

/-- Complex screen amplitudes, considered over the real numbers. -/
def screenSpace : Submodule ℝ RealFrameAmbient where
  carrier := {v | ∀ᵐ k ∂volume, Screen k (frameRep v k)}
  zero_mem' := by
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu, hv, frameRep_add u v] with k hku hkv he
    rw [he]
    exact screen_add hku hkv
  smul_mem' := by
    intro a v hv
    filter_upwards [hv, frameRep_smul (a : ℂ) v] with k hkv he
    change Screen k (frameRep ((a : ℂ) • v) k)
    rw [he]
    exact screen_smul _ hkv

theorem screen_closed : IsClosed (screenSpace : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hs : ∀ᵐ k ∂volume, ∀ m, Screen k (frameRep (v (u m)) k) :=
    ae_all_iff.mpr fun m => hv (u m)
  change ∀ᵐ k ∂volume, Screen k (frameRep w k)
  filter_upwards [hu, hs] with k hk hsk
  change frameRep w k ∈ {v : Fibre | Screen k v}
  refine (frame_screen_closed k).mem_of_tendsto
    (b := atTop) (f := fun m => frameRep (v (u m)) k) ?_ (Eventually.of_forall hsk)
  exact tendsto_pi_nhds.mpr fun a =>
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk

instance screenInner : InnerProductSpace ℝ screenSpace := Submodule.innerProductSpace screenSpace

instance screenComplete : CompleteSpace screenSpace := screen_closed.completeSpace_coe

theorem screen_valid (v : screenSpace) : Amplitude (frameRep v) :=
  ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp
    (v : RealFrameAmbient), v.2⟩

theorem screen_rep (v : screenSpace) : ampLp (frameRep v) = v :=
  frameRep_ext (frameRep_ampLp (screen_valid v))

def labelVector (c : Constants) : Label →ₗ[ℝ] screenSpace where
  toFun z := ⟨ampLp (amplitude c.hbar z), by
    have h := amplitude_valid c.quantum z
    change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp (amplitude c.hbar z)) k)
    filter_upwards [frameRep_ampLp h, h.2] with k he hk
    rwa [he]⟩
  map_add' v w := Subtype.ext (by
    change ampLp (amplitude _ _) = ampLp _ + ampLp _
    rw [amplitude_add_label, ampLp_add (amplitude_valid c.quantum _) (amplitude_valid c.quantum _)])
  map_smul' a v := Subtype.ext (by
    change ampLp (amplitude c.hbar (a • v)) = a • ampLp (amplitude c.hbar v)
    rw [amplitude_smul_label]
    exact ampLp_smul (a : ℂ) (amplitude_valid c.quantum v))

variable (c : Constants)

theorem labelVector_norm (z : Label) :
    ‖labelVector c z‖ = normAmp (amplitude c.hbar z) :=
  ampLp_norm (amplitude_valid c.quantum _)

private theorem extend_form {E V : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : V →ₗ[ℝ] E)
    (F : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖F z‖ ≤ C * ‖T z‖) :
    ∃ G : E →L[ℝ] ℝ, ‖G‖ ≤ C ∧ ∀ z, G (T z) = F z := by
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have Rspec (y : T.range) : T (R y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hR y)
  let f := F.comp R
  have hf (y : T.range) : ‖f y‖ ≤ C * ‖y‖ := by
    rw [show ‖y‖ = ‖T (R y)‖ by rw [Rspec]; rfl]
    exact h _
  obtain ⟨G, he, hn⟩ := exists_extension_norm_eq T.range (f.mkContinuous C hf)
  refine ⟨G, hn.trans_le (ContinuousLinearMap.opNorm_le_bound _ hC hf), fun z => ?_⟩
  refine (he (T.rangeRestrict z)).trans ?_
  change F (R (T.rangeRestrict z)) = F z
  have hz := h (R (T.rangeRestrict z) - z)
  rw [map_sub, map_sub, Rspec, show (T.rangeRestrict z).val = T z from rfl, sub_self, norm_zero, mul_zero] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

private theorem dual_vector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : E →L[ℝ] ℝ) :
    ∃ v : E, ‖v‖ = ‖G‖ ∧ ∀ y, ⟪v,y⟫_ℝ = G y :=
  ⟨(InnerProductSpace.toDual ℝ E).symm G, (InnerProductSpace.toDual ℝ E).symm.norm_map _,
    fun _ => InnerProductSpace.toDual_symm_apply⟩

theorem label_dual (F : Label →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, |F z| ≤ C * normAmp (amplitude c.hbar z)) :
    ∃ f, Amplitude f ∧ 2 * c.hbar * normAmp f ≤ C ∧
      ∀ z, 2 * c.hbar * (pairAmp (amplitude c.hbar z) f).im = F z := by
  obtain ⟨G, hG, hF⟩ := extend_form (labelVector c) F hC (fun z => by
    rw [labelVector_norm, Real.norm_eq_abs]; exact h z)
  obtain ⟨v, hvn, hvi⟩ := dual_vector (E := ↥screenSpace) G
  let a : ℂ := Complex.I / ((2 * c.hbar : ℝ) : ℂ)
  have hv := screen_valid v
  refine ⟨a • frameRep v, amplitude_smul a hv, ?_, ?_⟩
  · have hp := c.quantum
    rw [← ampLp_norm (amplitude_smul a hv), ampLp_smul a hv, screen_rep, norm_smul,
      show ‖(v : RealFrameAmbient)‖ = ‖G‖ from hvn]
    unfold a
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
    exact hG
  intro z
  have hrep : (pairAmp (amplitude c.hbar z) (frameRep v)).re = F z := by
    rw [← ampLp_inner (amplitude_valid c.quantum z) hv, screen_rep]
    have he : ⟪v, labelVector c z⟫_ℝ = G (labelVector c z) := hvi _
    rw [real_inner_comm, hF z] at he
    have hi (x y : screenSpace) :
        ⟪x,y⟫_ℝ = (⟪(x : RealFrameAmbient),(y : RealFrameAmbient)⟫_ℂ).re := by rfl
    rw [hi] at he
    exact he
  rw [pair_smul_right, show a = ((2 * c.hbar : ℝ)⁻¹ : ℂ) * Complex.I by
    simp [a, div_eq_mul_inv, mul_comm], mul_assoc _ Complex.I, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, add_zero, Complex.I_mul_im, hrep]
  have hp := c.quantum
  field_simp

theorem label_separates {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ z, (pairAmp (amplitude c.hbar z) f).im = (pairAmp (amplitude c.hbar z) g).im) :
    f =ᵐ[volume] g := by
  have he (u : Amp) (hu : Amplitude u) : (pairAmp u f).im = (pairAmp u g).im := by
    obtain ⟨z,hz⟩ := label_approx c.quantum hu
    have ht (a : Amp) (ha : Amplitude a) :
        Tendsto (fun i => (pairAmp (amplitude c.hbar (z i)) a).im) atTop (𝓝 (pairAmp u a).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp
        (pair_tendsto (fun i => amplitude_valid c.quantum (z i)) (fun _ => ha)
          hu ha hz tendsto_const_nhds)
    exact tendsto_nhds_unique ((ht f hf).congr (fun n => h _)) (ht g hg)
  have hd := amplitude_sub hf hg
  have ha := amplitude_smul Complex.I hd
  have hh : (pairAmp (Complex.I • (f - g)) (f - g)).im = 0 := by
    rw [← ampLp_inner ha hd, ampLp_sub hf hg, inner_sub_right, Complex.sub_im,
      ampLp_inner ha hf, ampLp_inner ha hg, he _ ha, sub_self]
  rw [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
    pair_norm_sq hd, ← Complex.ofReal_pow, Complex.ofReal_re] at hh
  have hz : ampLp f = ampLp g := by
    rw [← sub_eq_zero, ← ampLp_sub hf hg, ← norm_eq_zero, ampLp_norm hd]
    nlinarith
  exact (frameRep_ampLp hf).symm.trans (hz.symm ▸ frameRep_ampLp hg)

end QG.Scalar.Fields
