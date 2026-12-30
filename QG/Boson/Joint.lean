import QG.Boson.Basis
import QG.Boson.Gaussian.Characters

/-! The commuting displacements have independent unit normal coordinates
in the vacuum. Ordinary translates give the shifted normal laws on a
total family, so the projections are defined on the original Hilbert. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {f g : Amp}

namespace Sectors
variable (S : Sectors H)

def vac := S.expVec 0

theorem vac_unit : ⟪S.vac,S.vac⟫_ℂ = 1 := by
  rw [vac, S.coherent_pair zero_amplitude zero_amplitude]
  simp [pairAmp]

theorem vac_norm : ‖S.vac‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), S.vac_unit]
  simp

theorem translate_total : Total (fun f : ValidAmp => S.displacement f S.vac) := by
  rw [totalSpan]
  apply S.expVec_total.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  have h : S.displacement f S.vac ∈ Submodule.span ℂ
      (Set.range (fun g : ValidAmp => S.displacement g S.vac)) :=
    Submodule.subset_span (Set.mem_range_self (⟨f,hf⟩ : ValidAmp))
  rw [vac, S.displacement_vac hf] at h
  simpa only [vac, SetLike.mem_coe, inv_smul_smul₀ (Complex.exp_ne_zero _)] using
    Submodule.smul_mem _ (Complex.exp (-pairAmp f f / 2))⁻¹ h

theorem displacement_swap (hf : Amplitude f) (hg : Amplitude g) (v : H.E) :
    S.displacement f (S.displacement g v) =
      Complex.exp (-2 * Complex.I * (pairAmp f g).im) • S.displacement g (S.displacement f v) := by
  rw [S.displacement_mul hf hg, S.displacement_mul hg hf, add_comm g f, smul_smul,
    ordinaryPhase_eq, ordinaryPhase_eq, ← Complex.exp_add, ← pair_skew]
  congr 2
  ring

def M (u : realFrameSpace) : Unitary H H := S.displacement (configuration u)

theorem M_zero (v : H.E) : S.M 0 v = v := by
  rw [M, S.displacement_congr (config_valid 0) zero_amplitude config_zero, S.displacement_zero]

theorem M_add (u w : realFrameSpace) (v : H.E) : S.M u (S.M w v) = S.M (u+w) v := by
  rw [M, M, M, S.displacement_mul (config_valid u) (config_valid w),
    S.displacement_congr (config_valid (u + w)) (amplitude_add (config_valid u) (config_valid w))
      (config_add u w), ordinaryPhase, config_pair, Complex.ofReal_im, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul]

theorem M_comm (u w : realFrameSpace) (v : H.E) : S.M u (S.M w v) = S.M w (S.M u v) := by
  rw [S.M_add, S.M_add, add_comm]

theorem M_symm (u : realFrameSpace) : (S.M u).symm = S.M (-u) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [LinearIsometryEquiv.symm_apply_eq, S.M_add, add_neg_cancel, S.M_zero]

theorem M_continuous (v : H.E) : Continuous fun u => S.M u v := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact S.displacement_tendsto config_valid (config_valid u) (config_isometry.continuous.tendsto u) v

theorem M_expect (u : realFrameSpace) :
    ⟪S.vac, S.M u S.vac⟫_ℂ = Complex.exp (-((‖u‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [M, vac, S.displacement_expect (config_valid u), config_pair, real_inner_self_eq_norm_sq]

theorem M_shift (u : realFrameSpace) (hf : Amplitude f) (v : H.E) :
    S.M u (S.displacement f v) =
      Complex.exp (-Complex.I * (⟪u,shift f⟫_ℝ : ℂ)) • S.displacement f (S.M u v) := by
  rw [M, S.displacement_swap (config_valid u) hf, Boson.shift_inner u hf, Complex.ofReal_mul]
  congr 2
  push_cast
  ring

variable (b : WhiteBasis) (n : ℕ)

theorem joint_exists : ∃ J : ScalarModel.Spectral H (Fin n → ℝ),
    (∀ f : ValidAmp, J.law (S.displacement f S.vac) = gaussLaw (readout b n (shift f))) ∧
    ∀ a v, S.M (assemble b a) v = J.bounded (gaussChar a) v := by
  refine spectralOfCharacters gaussChar gaussBB gaussZero gaussAdd gaussNeg (gaussDetermines n)
    (fun a => S.M (assemble b a)) (fun a c v => by rw [S.M_add, assemble_add])
    S.translate_total (fun _ => inferInstance) ?_
  rintro ⟨f,hf⟩ a
  change ⟪S.displacement f S.vac, S.M (assemble b a) (S.displacement f S.vac)⟫_ℂ =
    ∫ x, gaussChar a x ∂gaussLaw (readout b n (shift f))
  rw [S.M_shift _ hf, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    S.M_expect, ← Complex.exp_add, ← real_inner_self_eq_norm_sq, assemble_square,
    assemble_inner, gauss_integral, neg_div, sub_eq_add_neg]

def joint : ScalarModel.Spectral H (Fin n → ℝ) := (S.joint_exists b n).choose

theorem joint_shift (hf : Amplitude f) :
    (S.joint b n).law (S.displacement f S.vac) = gaussLaw (readout b n (shift f)) :=
  (S.joint_exists b n).choose_spec.1 ⟨f,hf⟩

theorem joint_vac : (S.joint b n).law S.vac = gaussLaw 0 := by
  have h := S.joint_shift b n zero_amplitude
  rw [S.displacement_zero, shift_zero] at h
  rw [h, show readout b n 0 = 0 by funext i; simp [readout]]

theorem joint_M (a : Fin n → ℝ) (v : H.E) :
    (S.joint b n).bounded (gaussChar a) v = S.M (assemble b a) v :=
  ((S.joint_exists b n).choose_spec.2 a v).symm

theorem commuting (a : Fin n → ℝ) (v : H.E) :
    (S.joint b n).bounded (fun x => Complex.exp (-Complex.I * (∑ i, a i * x i : ℝ))) v =
      S.displacement (undoScalar (combination (frame b) a)) v := by
  rw [show (fun x => Complex.exp (-Complex.I * (∑ i, a i * x i : ℝ))) = gaussChar a from rfl,
    S.joint_M, M, S.displacement_congr (config_valid _) (undo_valid (combination_valid b a))
      (undo_congr (frameRep_assemble b a))]

end Sectors
end QG.Boson
