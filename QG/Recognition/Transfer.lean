import QG.Recognition.Testing

/-! Transfer the multiplier between two cyclic spaces. The sum measure allows
both approximations to use the same test polynomial. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X A : Type} [MeasurableSpace X] {H : Hilbert}
    {μ ν : Measure X} {v w : H.E} {f g : X → ℂ} {F : TestsL2 X A} {R : Action F H}

theorem sqMulLimit [IsFiniteMeasure ν] (hμ : μ ≤ ν) {u : ℕ → X → ℂ}
    (hu : ∀ n, IsBoundedBorel (u n)) (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    (hl : Tendsto (fun n => sqRep ν (u n)) atTop (𝓝 (sqRep ν f))) :
    Tendsto (fun n => sqRep μ (u n * g)) atTop (𝓝 (sqRep μ (f * g))) := by
  obtain ⟨C, hc, h⟩ := bbBound hg
  refine sqTendsto hμ (fun n => bbLp _ (hu n)) (bbLp _ hf)
    (fun n => (bbLp _ (bbMul (hu n) hg)).mono_measure hμ)
    ((bbLp _ (bbMul hf hg)).mono_measure hμ) hl hc ?_
  intro n x
  rw [Pi.mul_apply, Pi.mul_apply, ← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem sqStarLimit [IsFiniteMeasure μ] {u : ℕ → X → ℂ}
    (hu : ∀ n, IsBoundedBorel (u n)) (hf : IsBoundedBorel f)
    (hl : Tendsto (fun n => sqRep μ (u n)) atTop (𝓝 (sqRep μ f))) :
    Tendsto (fun n => sqRep μ (star (u n))) atTop (𝓝 (sqRep μ (star f))) := by
  refine sqTendsto le_rfl (fun n => bbLp _ (hu n)) (bbLp _ hf)
    (fun n => bbLp _ (bbStar (hu n))) (bbLp _ (bbStar hf)) hl zero_le_one ?_
  intro n x
  rw [Pi.star_apply, Pi.star_apply, ← star_sub, norm_star, one_mul]

theorem Represents.act (h : Represents R v μ) (a : A) (hf : IsBoundedBorel f) :
    R.U a (h.vec f) = h.vec (F.val a * f) := by
  let := h.finite
  apply F.induction μ (fun g => R.U a (h.vec g) = h.vec (F.val a * g))
  · intro b
    rw [h.test, ← F.mul, h.test, R.mul]
    rfl
  · simp [vec]
  · intro g t bg bt eg et
    rw [h.add (bbLp _ bg) (bbLp _ bt), map_add, eg, et, mul_add,
      h.add (bbLp _ (bbMul (F.bb a) bg)) (bbLp _ (bbMul (F.bb a) bt))]
  · intro c g bg eg
    rw [h.smul c (bbLp _ bg), map_smul, eg, mul_smul_comm,
      h.smul c (bbLp _ (bbMul (F.bb a) bg))]
  · intro u bu eu hu
    have hl := sqMulLimit le_rfl bu hf (F.bb a) hu
    simp_rw [mul_comm _ (F.val a)] at hl
    exact tendsto_nhds_unique
      ((((R.U a).continuous.comp h.iso.continuous).tendsto _ |>.comp hu).congr
        eu) ((h.iso.continuous.tendsto _).comp hl)

theorem Represents.transfer (h : Represents R v μ) (k : Represents R w ν)
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    ⟪h.vec f, k.vec g⟫_ℂ = ⟪v, k.vec (star f * g)⟫_ℂ := by
  let := h.finite
  let := k.finite
  apply F.induction (μ + ν) (fun t => ⟪h.vec t, k.vec g⟫_ℂ = ⟪v, k.vec (star t * g)⟫_ℂ)
  · intro a
    rw [h.test, ← ContinuousLinearMap.adjoint_inner_right, ← R.adj, k.act _ hg, F.star_eq]
  · simp [vec]
  · intro a b ba bb ea eb
    rw [h.add (bbLp _ ba) (bbLp _ bb), inner_add_left, ea, eb, star_add, add_mul,
      k.add (bbLp _ (bbMul (bbStar ba) hg)) (bbLp _ (bbMul (bbStar bb) hg)), inner_add_right]
  · intro c a ba ea
    rw [h.smul c (bbLp _ ba), inner_smul_left, ea, star_smul, smul_mul_assoc,
      k.smul _ (bbLp _ (bbMul (bbStar ba) hg)), inner_smul_right]
    rfl
  · intro u bu eu hu
    have hm := sqMulLimit (Measure.le_add_right (μ := μ) le_rfl) bu hf bbOne hu
    simp only [mul_one] at hm
    have hn := sqMulLimit (Measure.le_add_left (μ := ν) le_rfl)
      (fun n => bbStar (bu n)) (bbStar hf) hg (sqStarLimit bu hf hu)
    have hx := ((h.iso.continuous.tendsto _).comp hm).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := k.vec g))
    have hy := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) ((k.iso.continuous.tendsto _).comp hn)
    exact tendsto_nhds_unique (hx.congr eu) hy

end QG.Recognition
