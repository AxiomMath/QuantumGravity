import QG.Boson.AmpSpace
import QG.Boson.AnnularTests
import QG.Boson.LabelDensity.Bumps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Topology
namespace QG.Boson
open ScalarModel TensorTests

namespace LabelDensity

local instance : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

private def screenSpace : Submodule ℝ RealFrameAmbient where
  carrier := {v | ∀ᵐ k ∂volume, Screen k (frameRep v k)}
  zero_mem' := by
    filter_upwards [realFrame_rep_zero] with k hk
    rw [hk]
    exact screen_zero k
  add_mem' := by
    intro v w hv hw
    filter_upwards [hv, hw, frameRep_add v w] with k hvk hwk hk
    rw [hk]
    exact screen_add hvk hwk
  smul_mem' := by
    intro c v hv
    change ∀ᵐ k ∂volume, Screen k (frameRep ((c : ℂ) • v) k)
    filter_upwards [hv, frameRep_smul (c : ℂ) v] with k hvk hk
    rw [hk]
    exact screen_smul (c : ℂ) hvk

private instance : InnerProductSpace ℝ screenSpace := Submodule.innerProductSpace screenSpace

private theorem screenSpace_closed : IsClosed (screenSpace : Set RealFrameAmbient) := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨u, _, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hvalid (m : ℕ) : ∀ᵐ k ∂volume, Screen k (frameRep (v (u m)) k) := hv (u m)
  change ∀ᵐ k ∂volume, Screen k (frameRep w k)
  filter_upwards [hu, ae_all_iff.2 hvalid] with k hk hsk
  change frameRep w k ∈ {v : Fibre | Screen k v}
  refine (frame_screen_closed k).mem_of_tendsto
    (b := atTop) (f := fun m => frameRep (v (u m)) k) ?_ (Eventually.of_forall hsk)
  exact tendsto_pi_nhds.mpr fun a =>
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk

private instance : CompleteSpace screenSpace := screenSpace_closed.completeSpace_coe

private def ampPoint {f : Amp} (hf : Amplitude f) : screenSpace :=
  ⟨ampLp f, by
    filter_upwards [hf.2, frameRep_ampLp hf] with k hsk hk
    exact hk ▸ hsk⟩

private theorem point_valid (v : screenSpace) : Amplitude (frameRep (v : RealFrameAmbient)) :=
  ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp
    (v : RealFrameAmbient), v.2⟩

private theorem point_inner {f : Amp} (hf : Amplitude f) (v : screenSpace) :
    ⟪ampPoint hf, v⟫_ℝ = (pairAmp f (frameRep (v : RealFrameAmbient))).re := by
  have he : ampLp (frameRep (v : RealFrameAmbient)) = v :=
    frameRep_ext (frameRep_ampLp (point_valid v))
  change (⟪ampLp f, (v : RealFrameAmbient)⟫_ℂ).re = _
  calc
    _ = (⟪ampLp f, ampLp (frameRep (v : RealFrameAmbient))⟫_ℂ).re :=
      congrArg (fun u : RealFrameAmbient => (⟪ampLp f, u⟫_ℂ).re) he.symm
    _ = _ := congrArg Complex.re (ampLp_inner hf (point_valid v))

private def labelMap {h : ℝ} (hh : 0 < h) : Label →ₗ[ℝ] screenSpace where
  toFun z := ampPoint (amplitude_valid hh z)
  map_add' z w := by
    apply Subtype.ext
    change ampLp (amplitude h (z + w)) = ampLp (amplitude h z) + ampLp (amplitude h w)
    rw [amplitude_add_label, ampLp_add (amplitude_valid hh z) (amplitude_valid hh w)]
  map_smul' c z := by
    apply Subtype.ext
    change ampLp (amplitude h (c • z)) = (c : ℂ) • ampLp (amplitude h z)
    rw [amplitude_smul_label]
    have he : c • amplitude h z = (c : ℂ) • amplitude h z := by
      funext k a
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he, ampLp_smul _ (amplitude_valid hh z)]

private theorem one_leg_smooth_tests {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (h : ∀ b : Space3 → ℂ, HasCompactSupport b → ContDiff ℝ ∞ b →
      (∫ k, conj (b k) * g k) = 0) :
    g =ᵐ[volume] 0 := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := volume_preserving_funUnique (Fin 1) Space3
  have heval (k : Shell 1) : e k = k 0 := rfl
  have hcomp (b : Fin 1 → Space3 → ℂ) :
      (∫ k : Shell 1, (∏ j, conj (b j (k j))) * g (e k)) =
        ∫ k, conj (b 0 k) * g k := by
    simp only [Fin.prod_univ_one, ← heval]
    exact he.integral_comp' (fun k : Space3 => conj (b 0 k) * g k)
  have htest := scalar_tests_extend (hg.comp_measurePreserving he)
    (fun b hb hs => (hcomp b).trans (h (b 0) (hb 0) (hs 0))) (b := fun _ => g) (fun _ => hg)
  have hself := (hcomp fun _ => g).symm.trans htest
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at hself
  have hs : (∫ k, ‖g k‖ ^ 2) = 0 := Complex.ofReal_injective (hself.trans Complex.ofReal_zero.symm)
  have ha := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg ‖g k‖)
    (hg.integrable_norm_pow (by decide))).mp hs
  filter_upwards [ha] with k hk
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

private theorem projected_pair {f : Amp} (hf : Amplitude f) (a : Component) (b : Space3 → ℂ) :
    pairAmp (fun k => b k • screenCoordinate a k) f =
      ∫ k, conj (b k) * f k a := by
  apply integral_congr_ae
  filter_upwards [hf.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hsk hk
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
  rw [screenCoordinate_pair hk hsk]

private theorem amplitude_zero_of_projected_tests {f : Amp} (hf : Amplitude f)
    (htest : ∀ (a : Component) (b : Space3 → ℂ), ContDiff ℝ ∞ b →
      HasCompactSupport b → 0 ∉ tsupport b → (∫ k, conj (b k) * f k a) = 0) :
    f =ᵐ[volume] 0 := by
  let openAnnulus (m : ℕ) : Set Space3 := {k | ((m : ℝ) + 1)⁻¹ < ‖k‖}
  have hex (m : ℕ) := (isOpen_lt continuous_const continuous_norm :
      IsOpen (openAnnulus m)).exists_contDiff_support_eq (n := ⊤)
  choose χ hsupport hsmooth hrange using hex
  have hnonzero (m : ℕ) : 0 ∉ tsupport (χ m) := by
    have hsub : tsupport (χ m) ⊆ {k | ((m : ℝ) + 1)⁻¹ ≤ ‖k‖} := by
      change closure (χ m).support ⊆ _
      rw [hsupport]
      refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
      intro k hk
      change ((m : ℝ) + 1)⁻¹ < ‖k‖ at hk
      exact hk.le
    intro hk
    have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ‖(0 : Space3)‖ := hsub hk
    exact (not_le_of_gt hpos) (by simpa only [norm_zero] using hle)
  let χc (m : ℕ) (k : Space3) : ℂ := χ m k
  have hχc (m : ℕ) : ContDiff ℝ ∞ (χc m) := Complex.ofRealCLM.contDiff.comp (hsmooth m)
  have hts (m : ℕ) : tsupport (χc m) = tsupport (χ m) := by
    unfold tsupport
    congr 1
    ext k
    simp [χc]
  have hall (a : Component) (m : ℕ) :
      ∀ᵐ k ∂volume, χc m k * f k a = 0 := by
    let g (k : Space3) := χc m k * f k a
    have hg : MemLp g 2 volume := by
      refine (hf.1 a).mono ((hχc m).continuous.aestronglyMeasurable.mul
        (hf.1 a).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
      obtain ⟨hlo, hhi⟩ := hrange m ⟨k, rfl⟩
      change ‖χc m k * f k a‖ ≤ ‖f k a‖
      rw [norm_mul, show ‖χc m k‖ = χ m k by
        simp only [χc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo]]
      exact mul_le_of_le_one_left (norm_nonneg _) hhi
    apply one_leg_smooth_tests hg
    intro b hb hbs
    have hbsupp : 0 ∉ tsupport (χc m * b) := fun hk =>
      hnonzero m ((hts m).le (tsupport_mul_subset_left hk))
    have he := htest a (χc m * b) ((hχc m).mul hbs) hb.mul_left hbsupp
    rw [← he]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp only [g, Pi.mul_apply, map_mul, χc, Complex.conj_ofReal, mul_assoc, mul_left_comm]
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (hall a),
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk0
  funext a
  obtain ⟨m, hm⟩ := exists_nat_ge ‖k‖⁻¹
  have hpos := norm_pos_iff.mpr hk0
  have hlt : ‖k‖⁻¹ < (m : ℝ) + 1 := hm.trans_lt (lt_add_one _)
  have hχ : k ∈ (χ m).support := by
    rw [hsupport]
    change ((m : ℝ) + 1)⁻¹ < ‖k‖
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hpos) hlt
  exact (mul_eq_zero.mp (hk a m)).resolve_left (Complex.ofReal_ne_zero.mpr hχ)

private theorem labelMap_dense {h : ℝ} (hh : 0 < h) :
    Dense ((labelMap hh).range : Set screenSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply (Submodule.topologicalClosure_eq_top_iff (K := (labelMap hh).range)).2
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := point_valid v
  have hpair (z : Label) : (pairAmp (amplitude h z) f).re = 0 := by
    rw [← point_inner (amplitude_valid hh z) v]
    exact (Submodule.mem_orthogonal _ _).1 hv (labelMap hh z) ⟨z, rfl⟩
  have hz : f =ᵐ[volume] 0 := by
    apply amplitude_zero_of_projected_tests hf
    intro a b hs hc h0
    let f' : Amp := fun k => b k • screenCoordinate a k
    obtain ⟨z, hz⟩ := projected_bump_label hh a b hs hc h0
    have hr : (pairAmp f' f).re = 0 := by
      rw [show f' = amplitude h z from hz.symm]
      exact hpair z
    let ib : Space3 → ℂ := fun k => Complex.I * b k
    have hi0 : 0 ∉ tsupport ib := fun hk =>
      h0 (tsupport_mul_subset_right (f := fun _ => Complex.I) (g := b) hk)
    obtain ⟨w, hw⟩ := projected_bump_label hh a ib (contDiff_const.mul hs)
      (hc.mul_left (f := fun _ => Complex.I)) hi0
    have he : amplitude h w = Complex.I • f' := by
      rw [hw]
      funext k c
      simp [ib, f', smul_eq_mul, mul_assoc]
    have hi := hpair w
    rw [he, pair_smul_left, Complex.conj_I] at hi
    have hi' : (pairAmp f' f).im = 0 := by
      simpa only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg] using hi
    rw [← projected_pair hf]
    exact Complex.ext (hr.trans Complex.zero_re.symm) (hi'.trans Complex.zero_im.symm)
  apply Subtype.ext
  exact frameRep_ext (hz.trans realFrame_rep_zero.symm)

end LabelDensity

/-- Amplitudes of real Schwartz labels are dense in the transverse amplitude norm. -/
theorem label_dense {h : ℝ} (hh : 0 < h) {f : Amp} (hf : Amplitude f)
    {ε : ℝ} (hε : 0 < ε) : ∃ z : Label, normAmp (amplitude h z - f) < ε := by
  open LabelDensity in
  obtain ⟨p, ⟨z, rfl⟩, hp⟩ := Metric.mem_closure_iff.1 (labelMap_dense hh (ampPoint hf)) ε hε
  refine ⟨z, ?_⟩
  rw [dist_comm, dist_eq_norm] at hp
  rw [← ampLp_norm (amplitude_sub (amplitude_valid hh z) hf), ampLp_sub (amplitude_valid hh z) hf]
  exact hp

end QG.Boson
