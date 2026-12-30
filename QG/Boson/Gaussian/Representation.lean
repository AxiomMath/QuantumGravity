import QG.Boson.Gaussian.Product

/-! Segal representation in the actual countable product. Each bounded
cylinder multiplier intertwines on every vector. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson.Sectors
open ScalarModel Recognition Gaussian

variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis)

private def test (u : Tests) := (S.joint b u.1).bounded u.2.val S.vac

private theorem test_total : Total (S.test b) := by
  rw [totalSpan]
  have ht := S.M_total_finite b
  rw [totalSpan] at ht
  apply ht.mono
  apply Submodule.span_mono
  rintro _ ⟨⟨n,a⟩,rfl⟩
  exact ⟨⟨n,gaussChar a,gaussBB a⟩,rfl⟩

private theorem test_pair (u v : Tests) :
    ⟪S.test b u, S.test b v⟫_ℂ = ⟪vector u,vector v⟫_ℂ := by
  let m := max u.1 v.1
  have hu : u.1 ≤ m := le_max_left _ _
  have hv : v.1 ≤ m := le_max_right _ _
  let f := u.2.val ∘ initial hu
  let g := v.2.val ∘ initial hv
  have hf : IsBoundedBorel f := bb_comp u.2.property (initial_preserving hu).measurable
  have hg : IsBoundedBorel g := bb_comp v.2.property (initial_preserving hv).measurable
  have hp := bbMul (bbStar hf) hg
  rw [test, test, S.joint_initial b hu u.2.property, S.joint_initial b hv v.2.property,
    boundedPair _ hf hg, boundedDiag _ hp, S.joint_vac,
    ← integral_coords (n := m) hp.1.aestronglyMeasurable, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae u,vector_ae v] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]
  rfl

private theorem gaussian_exists : ∃ V : H.E ≃ₗᵢ[ℂ] Lp ℂ 2 law, ∀ u, V (S.test b u) = vector u := by
  apply totalEquiv (S.test_total b) Gaussian.total
  ext u v
  exact S.test_pair b u v

def gaussian : H.E ≃ₗᵢ[ℂ] Lp ℂ 2 law := (S.gaussian_exists b).choose

private theorem gaussian_test (u : Tests) :
    S.gaussian b (S.test b u) = vector u := (S.gaussian_exists b).choose_spec u

theorem gaussian_vac : ⇑(S.gaussian b S.vac) =ᵐ[law] 1 := by
  have h := S.gaussian_test b ⟨0,1,bbOne⟩
  rw [test,boundedOne] at h
  rw [h]
  exact vector_ae _

variable {n : ℕ} {f : (Fin n → ℝ) → ℂ}

private theorem test_mul (hf : IsBoundedBorel f) (u : Tests) :
    ∃ w : Tests, (S.joint b n).bounded f (S.test b u) = S.test b w ∧
      ∀ᵐ x ∂law, vector w x = f (coords n x) * vector u x := by
  let k := max n u.1
  have hn : n ≤ k := le_max_left _ _
  have hu : u.1 ≤ k := le_max_right _ _
  have hp := bb_comp hf (initial_preserving hn).measurable
  have hq := bb_comp u.2.property (initial_preserving hu).measurable
  let w : Tests := ⟨k,_,bbMul hp hq⟩
  refine ⟨w,?_,?_⟩
  · rw [test,S.joint_initial b hu u.2.property,S.joint_initial b hn hf,boundedMul _ hp hq]
    rfl
  filter_upwards [vector_ae w,vector_ae u] with x hx hy
  rw [hx,hy]
  rfl

theorem gaussian_bounded (hf : IsBoundedBorel f) (v : H.E) :
    ∀ᵐ x ∂law, S.gaussian b ((S.joint b n).bounded f v) x =
      f (coords n x) * S.gaussian b v x := by
  have hm := bbTimes (bb_comp hf (preserving n).measurable) (Lp.memLp (S.gaussian b v))
  have he : S.gaussian b ((S.joint b n).bounded f v) =
      sqRep law ((f ∘ coords n) * ⇑(S.gaussian b v)) := by
    apply eqByTotal Gaussian.total
    intro u
    obtain ⟨w,hw,ha⟩ := S.test_mul b (bbStar hf) u
    rw [← S.gaussian_test b u, LinearIsometryEquiv.inner_map_map,
      ← ContinuousLinearMap.adjoint_inner_left, boundedAdj _ hf, hw,
      ← (S.gaussian b).inner_map_map (S.test b w) v, S.gaussian_test, S.gaussian_test,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha,sqCoe hm] with x hx hy
    simp only [hx,hy, RCLike.inner_apply, Pi.mul_apply, Pi.star_apply, Function.comp_apply,
      Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  rw [he]
  exact sqCoe hm

end QG.Boson.Sectors
