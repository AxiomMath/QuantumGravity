import QG.Scalar.BlackHoles.Barriers.RadialWaves.RayLabelDerivative
import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Bootstrap of the scalar ray flow in the initial label and radius. -/

noncomputable section

open Set QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- A continuous solved ray family is smooth on the interior of its
label-radius rectangle. The radius derivative obeys the original ODE,
and the label derivative is given by the positive integrating factor. -/
theorem ray_contDiffOn {f u : ℝ × ℝ → ℝ} {a b c D x₀ : ℝ}
    (h₀ : x₀ ∈ Ioo c D)
    (hu : ContinuousOn u (Icc a b ×ˢ Icc c D))
    (hinit : ∀ s ∈ Icc a b, u (s,x₀) = s)
    (hode : ∀ s ∈ Icc a b, ∀ x ∈ Ioo c D,
      HasDerivAt (fun y => u (s,y)) (f (x,u (s,x))) x)
    (hf : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x ∈ Icc c D, ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ ∞ f (x,u (r,x)+t*(u (s,x)-u (r,x)))) :
    ContDiffOn ℝ ∞ u (Ioo a b ×ˢ Ioo c D) := by
  let O := Ioo a b ×ˢ Ioo c D
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have h₁ : c < D := h₀.1.trans h₀.2
  have hsub (p : ℝ × ℝ) (hp : p ∈ O) : p ∈ Icc a b ×ˢ Icc c D :=
    ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  refine contDiffOn_infty.mpr (fun n => ?_)
  induction n with
  | zero => exact contDiffOn_zero.mpr (hu.mono hsub)
  | succ n ih =>
      have hfn (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c D) :
          ContDiffAt ℝ ∞ f (p.2,u p) := by
        simpa only [zero_mul, add_zero] using hf p.1 hp.1 p.1 hp.1 p.2 hp.2 0
          ⟨le_rfl,zero_le_one⟩
      have hvel : ContDiffOn ℝ n (fun p => f (p.2,u p)) O := by
        intro p hp
        exact ((hfn p (hsub p hp)).of_le (by simp)).comp_contDiffWithinAt p
          (contDiffOn_snd.prodMk ih p hp)
      let g (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (p.2,u (p.1.1,p.2))
      have hg : ContDiffOn ℝ n g (O ×ˢ Ioo c D) :=
        contDiffOn_snd.prodMk (ih.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd)
          (fun p hp => ⟨hp.1.1,hp.2⟩))
      have hcoef : ContDiffOn ℝ n (fun p => fderiv ℝ f (g p) (0,1)) (O ×ˢ Ioo c D) := by
        intro p hp
        have hfd : ContDiffAt ℝ n (fderiv ℝ f) (g p) :=
          (hfn (p.1.1,p.2) (hsub _ ⟨hp.1.1,hp.2⟩)).fderiv_right (by simp)
        exact (hfd.comp_contDiffWithinAt p (hg p hp)).clm_apply contDiffWithinAt_const
      have hrate : ContDiffOn ℝ n (fun p : ℝ × ℝ => rayLabelRate f u p.1 p.2 x₀) O :=
        (contDiffOn_signedParameterIntegral hO isOpen_Ioo ordConnected_Ioo hcoef
          contDiffOn_const contDiffOn_snd (fun _ _ => h₀) (fun _ hp => hp.2)).exp
      refine contDiffOn_prod_of_directions hO (n := n) (f := u) ?_
        ⟨_,hvel,fun p hp => hode p.1 (hsub p hp).1 p.2 hp.2⟩
      intro w
      refine ⟨fun p => rayLabelRate f u p.1 p.2 x₀*w, hrate.mul contDiffOn_const,
        fun p hp => ?_⟩
      have hd := ray_hasDerivAt_label h₁ ⟨h₀.1.le,h₀.2.le⟩ hu hinit hode
        (fun r hr s hs x hx t ht => (hf r hr s hs x hx t ht).of_le (by simp)) hp.1 (hsub p hp).2
      have hl : HasDerivAt (fun h : ℝ => p.1+h•w) w 0 := by
        simpa only [smul_eq_mul, one_mul] using
          ((hasDerivAt_id' 0).mul_const w).const_add p.1
      have hh := hd.scomp_of_eq 0 hl (by simp)
      change HasDerivAt (fun h : ℝ => u (p.1+h•w,p.2)) (w*rayLabelRate f u p.1 p.2 x₀) 0 at hh
      exact hh.congr_deriv (mul_comm _ _)

end QG.Scalar.Barriers
