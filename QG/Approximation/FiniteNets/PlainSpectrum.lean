import QG.Approximation.FiniteNets.FourierGauge
import QG.Approximation.FiniteNets.SampleBounds

/-! The unweighted components have exactly the prescribed norm. They serve to measure the
active finite-dimensional projection. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

def plain : Slice →L[ℝ] FrequencyRow := ContinuousLinearMap.pi fun i =>
  (SchwartzMap.toLpCLM ℝ ℂ 2 volume).comp (spectrum i)

theorem plain_ae (x : Slice) (i : Component) : (plain x i : Space3 → ℂ) =ᵐ[volume] spectrum i x :=
  (spectrum i x).coeFn_toLp 2 volume

theorem freqPair (u v : Slice) : ⟪inL2 u,inL2 v⟫_ℝ =
    ∑ i, (⟪plain u i,plain v i⟫_ℂ).re := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inL2_apply,inL2_apply,inner_test]
  have he := transformSchwartz_parseval (component i u) (component i v)
  rw [L2.inner_def]
  have hex : (∫ k, ⟪plain u i k,plain v i k⟫_ℂ) =
      ∫ k, conj (transformSchwartz (component i u) k) * transformSchwartz (component i v) k := by
    apply integral_congr_ae
    filter_upwards [plain_ae u i,plain_ae v i] with k hu hv
    rw [hu,hv,spectrum_apply,spectrum_apply,transformSchwartz_apply,transformSchwartz_apply,
      RCLike.inner_apply']
  rw [hex,he,Complex.ofReal_re]

theorem plain_sq (u : Slice) : ‖inL2 u‖^2 = ∑ i, ‖plain u i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,freqPair]
  exact Finset.sum_congr rfl fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem plain_entry (u : Slice) (i : Component) : ‖plain u i‖ ≤ ‖inL2 u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [plain_sq]
  exact Finset.single_le_sum (f := fun j => ‖plain u j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem plain_gauge (p : ℕ) (u : Slice) (i : Component) : ‖plain u i‖ ≤ ‖row p u i‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [plain_ae u i,row_ae p u i] with k ha hb
  rw [ha,hb,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (gain_ge ..))]
  exact le_mul_of_one_le_left (norm_nonneg _) (gain_ge ..)

theorem inL2_row (p : ℕ) (u : Slice) : ‖inL2 u‖ ≤ 4 * ‖row p u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [plain_sq]
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i => ‖plain u i‖^2)
    (g := fun _ => ‖row p u‖^2)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((plain_gauge p u i).trans (norm_le_pi_norm (row p u) i)) 2)
  refine h.trans ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Component = 10 by decide,
    nsmul_eq_mul,mul_pow]
  gcongr
  norm_num

theorem labelSize_gauge (p : ℕ) (z : Label) : labelSize z ≤ 8 * ‖gauge p z‖ := by
  have h₁ : ‖row p z.1‖ ≤ ‖gauge p z‖ := le_max_left _ _
  have h₂ : ‖row p z.2‖ ≤ ‖gauge p z‖ := le_max_right _ _
  rw [labelSize]
  linarith [inL2_row p z.1,inL2_row p z.2]

end QG.Approximation
