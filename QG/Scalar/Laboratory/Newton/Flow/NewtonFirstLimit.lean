import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets

/-! Simultaneous scalar and physical first variation limits on moving strong inputs. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The first variation is tested in physical L², and is represented
by the actual derivative at every sufficiently late input. -/
structure NewtonFirstLimit (u : ℕ → E) (f : ℕ → E → ℝ) (a : ℝ) (g : E) : Prop where
  value : Tendsto (fun n => f n (u n)) atTop (𝓝 a)
  gradient : Tendsto (fun n => weakHilbert (newtonGradient (f n) (u n))) atTop (𝓝 (weakHilbert g))
  derivative : ∀ᶠ n in atTop, HasFDerivAt (f n)
    (trialWeakPhasePair (newtonGradient (f n) (u n))) (u n)

namespace NewtonFirstLimit

variable {u : ℕ → E} {f h : ℕ → E → ℝ} {a b : ℝ} {g j : E}

private theorem of_pair {G : ℕ → E}
    (hv : Tendsto (fun n => f n (u n)) atTop (𝓝 a))
    (hg : Tendsto (fun n => weakHilbert (G n)) atTop (𝓝 (weakHilbert g)))
    (hd : ∀ᶠ n in atTop, HasFDerivAt (f n) (trialWeakPhasePair (G n)) (u n)) :
    NewtonFirstLimit u f a g := by
  refine ⟨hv,hg.congr' ?_,?_⟩
  · filter_upwards [hd] with n hn
    rw [newton_gradient_eq hn]
  · filter_upwards [hd] with n hn
    rwa [newton_gradient_eq hn]

theorem add (hf : NewtonFirstLimit u f a g) (hh : NewtonFirstLimit u h b j) :
    NewtonFirstLimit u (fun n x => f n x + h n x) (a+b) (g+j) := by
  apply of_pair (G := fun n => newtonGradient (f n) (u n) + newtonGradient (h n) (u n))
    (hf.value.add hh.value)
  · simp only [map_add]
    exact hf.gradient.add hh.gradient
  filter_upwards [hf.derivative,hh.derivative] with n hn hm
  rw [map_add]
  exact hn.fun_add hm

theorem sub (hf : NewtonFirstLimit u f a g) (hh : NewtonFirstLimit u h b j) :
    NewtonFirstLimit u (fun n x => f n x - h n x) (a-b) (g-j) := by
  apply of_pair (G := fun n => newtonGradient (f n) (u n) - newtonGradient (h n) (u n))
    (hf.value.sub hh.value)
  · simp only [map_sub]
    exact hf.gradient.sub hh.gradient
  filter_upwards [hf.derivative,hh.derivative] with n hn hm
  rw [map_sub]
  exact hn.fun_sub hm

theorem const_mul (hf : NewtonFirstLimit u f a g) (c : ℝ) :
    NewtonFirstLimit u (fun n x => c * f n x) (c*a) (c • g) := by
  apply of_pair (G := fun n => c • newtonGradient (f n) (u n)) (hf.value.const_mul c)
  · simp only [map_smul]
    exact tendsto_const_nhds.smul hf.gradient
  filter_upwards [hf.derivative] with n hn
  rw [map_smul]
  exact hn.const_mul c

theorem mul (hf : NewtonFirstLimit u f a g) (hh : NewtonFirstLimit u h b j) :
    NewtonFirstLimit u (fun n x => f n x * h n x) (a*b) (a • j + b • g) := by
  apply of_pair (G := fun n => f n (u n) • newtonGradient (h n) (u n) +
    h n (u n) • newtonGradient (f n) (u n)) (hf.value.mul hh.value)
  · simp only [map_add,map_smul]
    exact (hf.value.smul hh.gradient).add (hh.value.smul hf.gradient)
  filter_upwards [hf.derivative,hh.derivative] with n hn hm
  simp only [map_add,map_smul]
  exact hn.fun_mul hm

/-- The outer scalar can change with the stage. Only its value and
first derivative at the moving scalar are needed for consistency. -/
theorem comp (hf : NewtonFirstLimit u f a g) {p : ℕ → ℝ → ℝ} {d : ℝ}
    (hp : ∀ n, Differentiable ℝ (p n))
    (hv : Tendsto (fun n => p n (f n (u n))) atTop (𝓝 b))
    (hd : Tendsto (fun n => deriv (p n) (f n (u n))) atTop (𝓝 d)) :
    NewtonFirstLimit u (fun n => p n ∘ f n) b (d • g) := by
  apply of_pair (G := fun n => deriv (p n) (f n (u n)) • newtonGradient (f n) (u n)) hv
  · simp only [map_smul]
    exact hd.smul hf.gradient
  filter_upwards [hf.derivative] with n hn
  rw [map_smul]
  exact (hp n _).hasDerivAt.comp_hasFDerivAt _ hn

/-- A vanishing multiplier on the first two kernel prices pays for a
removal term even if its frequency support moves. -/
theorem zero {A B : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ C, NewtonKernelJets 0 (u n) (f n) (A n) (B n) C) :
    NewtonFirstLimit u f 0 0 := by
  refine ⟨?_,?_,?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h.mono fun _ hn => hn.choose_spec.value.value) hA
  · refine (weakHilbert.continuous.tendsto 0).comp
      (show Tendsto (fun n => newtonGradient (f n) (u n)) atTop (𝓝 0) from ?_)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (h.mono fun _ hn => hn.choose_spec.gradient.value) hB
  · exact h.mono fun _ hn => hn.choose_spec.derivative

end NewtonFirstLimit

end QG.Scalar.Laboratory
