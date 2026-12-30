import QG.Boson.Functional

/-! Exponentials of finite real coordinates. All estimates refer to the
joint spectral resolution of the commuting Fock displacements. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {m n : ℕ}

theorem wave_sub_bound (t a b : ℝ) : ‖Recognition.wave t a - Recognition.wave t b‖ ≤ |t| * |a-b| := by
  have he : Recognition.wave t a - Recognition.wave t b = (Recognition.wave t (a-b) - 1) * Recognition.wave t b := by
    rw [sub_mul, one_mul, Recognition.wave, Recognition.wave, Recognition.wave, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      ← mul_add, sub_add_cancel]
  rw [he, norm_mul, waveNorm, mul_one, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem bb_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Y → ℂ} {g : X → Y}
    (hf : IsBoundedBorel f) (hg : Measurable g) : IsBoundedBorel (f ∘ g) := by
  obtain ⟨C,hC⟩ := hf.2
  exact ⟨hf.1.comp hg,C,fun x => hC (g x)⟩

namespace Sectors
variable (S : Sectors H) (b : WhiteBasis) {p q : (Fin n → ℝ) → ℝ}

def cylinder (hp : Measurable p) (t : ℝ) : Unitary H H :=
  QG.Spectral.unitaryPhase (S.joint b n) (bb_comp (waveBB t) hp) (by
    funext x
    have he : star (Recognition.wave t) * Recognition.wave t = 1 := by
      rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero]
    exact congrFun he (p x))

theorem cylinder_apply (hp : Measurable p) (t : ℝ) (v : H.E) :
    S.cylinder b hp t v = (S.joint b n).bounded (Recognition.wave t ∘ p) v := rfl

theorem cylinder_zero (hp : Measurable p) (v : H.E) : S.cylinder b hp 0 v = v := by
  rw [S.cylinder_apply, waveZero]
  exact boundedOne _ _

theorem cylinder_group (hp : Measurable p) (t s : ℝ) (v : H.E) :
    S.cylinder b hp t (S.cylinder b hp s v) = S.cylinder b hp (t+s) v := by
  simp only [cylinder_apply, boundedMul _ (bb_comp (waveBB t) hp) (bb_comp (waveBB s) hp),
    waveAdd]
  rfl

theorem cylinder_mul (hp : Measurable p) (hq : Measurable q) (t : ℝ) (v : H.E) :
    S.cylinder b hp t (S.cylinder b hq t v) = S.cylinder b (hp.add hq) t v := by
  rw [S.cylinder_apply, S.cylinder_apply, S.cylinder_apply,
    boundedMul _ (bb_comp (waveBB t) hp) (bb_comp (waveBB t) hq)]
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, Recognition.wave, Pi.add_apply, mul_add, Complex.ofReal_add,
    Complex.exp_add]

theorem cylinder_symm (hp : Measurable p) (t : ℝ) :
    (S.cylinder b hp t).symm = S.cylinder b hp (-t) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [LinearIsometryEquiv.symm_apply_eq, S.cylinder_group, add_neg_cancel, S.cylinder_zero]

theorem cylinder_M (hp : Measurable p) (t : ℝ) (u : realFrameSpace) (v : H.E) :
    S.cylinder b hp t (S.M u v) = S.M u (S.cylinder b hp t v) :=
  (S.joint_intertwine b (unitaryOp (S.M u)) (S.M_comm u) (bb_comp (waveBB t) hp) v).symm

theorem cylinder_dist (hp : Measurable p) (hq : Measurable q)
    (hi : Integrable (fun x => (p x - q x)^2) (gaussLaw 0)) (t : ℝ) :
    dist (S.cylinder b hp t S.vac) (S.cylinder b hq t S.vac) ^ 2 ≤
      t^2 * ∫ x, (p x - q x)^2 ∂gaussLaw 0 := by
  rw [dist_eq_norm, cylinder_apply, cylinder_apply,
    bounded_sub_sq _ (bb_comp (waveBB t) hp) (bb_comp (waveBB t) hq), S.joint_vac, ← integral_const_mul]
  apply integral_mono
  · exact sqInt ((bbLp (gaussLaw 0) (bb_comp (waveBB t) hp)).sub
      (bbLp (gaussLaw 0) (bb_comp (waveBB t) hq)))
  · exact hi.const_mul _
  intro x
  have h := pow_le_pow_left₀ (norm_nonneg _) (wave_sub_bound t (p x) (q x)) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  exact h

theorem cylinder_small (hp : Measurable p) (hi : MemLp p 2 (gaussLaw 0)) (t : ℝ) :
    ‖S.cylinder b hp t S.vac - S.vac‖ ^ 2 ≤ t^2 * ∫ x, (p x)^2 ∂gaussLaw 0 := by
  have h := S.cylinder_dist b hp (measurable_const (a := (0 : ℝ))) (by
    simpa only [sub_zero] using (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi) t
  have he : S.cylinder b (n := n) (measurable_const (a := (0 : ℝ))) t S.vac = S.vac := by
    rw [cylinder_apply, show (Recognition.wave t ∘ fun _ : Fin n → ℝ => 0) = 1 by ext; simp [Recognition.wave], boundedOne]
  simpa only [dist_eq_norm, he, sub_zero] using h

theorem cylinder_initial {q : (Fin m → ℝ) → ℝ} (hq : Measurable q) (h : m ≤ n)
    (t : ℝ) (v : H.E) :
    S.cylinder b hq t v = S.cylinder b (hq.comp (initial_preserving h).measurable) t v :=
  S.joint_initial b h (bb_comp (waveBB t) hq) v

end Sectors
end QG.Boson
