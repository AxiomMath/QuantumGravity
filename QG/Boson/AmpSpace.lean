import QG.Boson.RealFrame.Space

/-! A common L² representative for complex amplitudes and real white directions. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Boson
open ScalarModel

variable {f g : Amp}

def ampLp (f : Amp) : RealFrameAmbient := by
  classical
  exact if h : Amplitude f then (packFrame_memLp f h).toLp (packFrame f) else 0

theorem frameRep_ampLp (hf : Amplitude f) : frameRep (ampLp f) =ᵐ[volume] f := by
  rw [ampLp, dite_eq_left hf]
  exact packFrame_rep f hf

theorem ampLp_inner (hf : Amplitude f) (hg : Amplitude g) :
    ⟪ampLp f,ampLp g⟫_ℂ = pairAmp f g := by
  rw [← realFrame_pair_congr (frameRep_ampLp hf) (frameRep_ampLp hg)]
  simp only [frameRep, pairAmp, L2.inner_def, PiLp.inner_apply, RCLike.inner_apply']

theorem ampLp_norm (hf : Amplitude f) : ‖ampLp f‖ = normAmp f := by
  rw [normAmp, ← ampLp_inner hf hf, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

theorem pair_norm_sq (hf : Amplitude f) : pairAmp f f = (normAmp f : ℂ) ^ 2 := by
  rw [← ampLp_inner hf hf, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ampLp_norm hf]

theorem pair_bound (hf : Amplitude f) (hg : Amplitude g) :
    ‖pairAmp f g‖ ≤ normAmp f * normAmp g := by
  rw [← ampLp_inner hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_inner_le_norm _ _

theorem frameRep_ext {u v : RealFrameAmbient} (he : frameRep u =ᵐ[volume] frameRep v) : u = v := by
  apply Lp.ext
  filter_upwards [he] with k hk using PiLp.ext fun i => congrFun hk i

theorem ampLp_congr (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    ampLp f = ampLp g :=
  frameRep_ext ((frameRep_ampLp hf).trans (he.trans (frameRep_ampLp hg).symm))

theorem frameRep_add (u v : RealFrameAmbient) :
    frameRep (u + v) =ᵐ[volume] frameRep u + frameRep v := by
  filter_upwards [Lp.coeFn_add u v] with k hk using congrArg WithLp.ofLp hk

theorem frameRep_smul (c : ℂ) (v : RealFrameAmbient) :
    frameRep (c • v) =ᵐ[volume] c • frameRep v := by
  filter_upwards [Lp.coeFn_smul c v] with k hk using congrArg WithLp.ofLp hk

theorem ampLp_add (hf : Amplitude f) (hg : Amplitude g) : ampLp (f + g) = ampLp f + ampLp g :=
  frameRep_ext ((frameRep_ampLp (amplitude_add hf hg)).trans
    (((frameRep_ampLp hf).add (frameRep_ampLp hg)).symm.trans (frameRep_add _ _).symm))

theorem ampLp_smul (z : ℂ) (hf : Amplitude f) : ampLp (z • f) = z • ampLp f :=
  frameRep_ext ((frameRep_ampLp (amplitude_smul z hf)).trans
    (((frameRep_ampLp hf).const_smul z).symm.trans (frameRep_smul _ _).symm))

theorem ampLp_neg (hf : Amplitude f) : ampLp (-f) = -ampLp f := by
  simpa using ampLp_smul (-1) hf

theorem amplitude_sub (hf : Amplitude f) (hg : Amplitude g) : Amplitude (f - g) := by
  rw [sub_eq_add_neg]
  exact amplitude_add hf (amplitude_neg hg)

theorem ampLp_sub (hf : Amplitude f) (hg : Amplitude g) : ampLp (f - g) = ampLp f - ampLp g := by
  rw [sub_eq_add_neg, ampLp_add hf (amplitude_neg hg), ampLp_neg hg, sub_eq_add_neg]

@[simp] theorem ampLp_zero : ampLp 0 = 0 :=
  frameRep_ext ((frameRep_ampLp zero_amplitude).trans realFrame_rep_zero.symm)

@[simp] theorem normAmp_zero : normAmp 0 = 0 := by rw [← ampLp_norm zero_amplitude, ampLp_zero, norm_zero]

theorem ampLp_tendsto {ι : Type} {l : Filter ι} {u : ι → Amp}
    (hu : ∀ i, Amplitude (u i)) (hf : Amplitude f) :
    Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f)) ↔
      Tendsto (fun i => normAmp (u i - f)) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm, ← ampLp_sub (hu _) hf, ampLp_norm (amplitude_sub (hu _) hf)]

theorem pair_tendsto {ι : Type} {l : Filter ι} {u v : ι → Amp}
    (hu : ∀ i, Amplitude (u i)) (hv : ∀ i, Amplitude (v i)) (hf : Amplitude f) (hg : Amplitude g)
    (hu' : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f)))
    (hv' : Tendsto (fun i => ampLp (v i)) l (𝓝 (ampLp g))) :
    Tendsto (fun i => pairAmp (u i) (v i)) l (𝓝 (pairAmp f g)) := by
  simpa only [ampLp_inner hf hg, ampLp_inner (hu _) (hv _)] using hu'.inner (𝕜 := ℂ) hv'

end QG.Boson
