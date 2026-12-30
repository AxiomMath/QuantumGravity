import QG.Approximation.GramKernels.MovingLabels
import QG.Approximation.GramKernels.WeakAxis

/-! Send distinct coherent labels to infinity along a scalar direction with vanishing interaction on all test slots. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {K : Set Label} {ε : ℝ}

structure Escape (K : Set Label) where
  field : ℕ → Test
  height : ∀ n, flat (scalarSlot (field n)) (scalarSlot (field n)) = (n:ℝ)^2
  small : ∀ n z, z ∈ K →
    |flat (scalarSlot (field n)) z.1| ≤ ((n:ℝ)+1)⁻¹ ∧
    |flat (scalarSlot (field n)) z.2| ≤ ((n:ℝ)+1)⁻¹

theorem escape_exists (P : WeightedAxes) (hk : L2Small K) : Nonempty (Escape K) := by
  have hs : TotallyBounded (Prod.fst '' (pairL2 '' K) ∪ Prod.snd '' (pairL2 '' K)) :=
    (TotallyBounded.image hk uniformContinuous_fst).union (TotallyBounded.image hk uniformContinuous_snd)
  choose f hf ht using fun n : ℕ => scalar_small P hs
    (by positivity : 0 < ((n:ℝ)+1)⁻¹ / ((n:ℝ)+1))
  refine ⟨⟨fun n => (n:ℝ) • f n,?_,?_⟩⟩
  · intro n
    rw [map_smul,flat_eq_inner,map_smul,real_inner_smul_left,real_inner_smul_right,
      ← flat_eq_inner,hf,mul_one,pow_two]
  intro n z hz
  have he (u : Slice)
      (hu : inL2 u ∈ Prod.fst '' (pairL2 '' K) ∪ Prod.snd '' (pairL2 '' K)) :
      |flat (scalarSlot ((n:ℝ) • f n)) u| ≤ ((n:ℝ)+1)⁻¹ := by
    rw [map_smul,flat_eq_inner,map_smul,real_inner_smul_left,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)) ?_
    exact (le_div_iff₀' (Nat.cast_add_one_pos n)).mp (ht n _ hu)
  exact ⟨he _ (Or.inl ⟨_,mem_image_of_mem _ hz,rfl⟩),
    he _ (Or.inr ⟨_,mem_image_of_mem _ hz,rfl⟩)⟩

abbrev FlagPoint := ℝ × ℝ

def flag (f : Test) (p : FlagPoint) : Label := (p.1 • scalarSlot f,p.2 • scalarSlot f)

def Escapes {α : Type} (l : Filter α) (f : α → Test) (z : α → Label) :=
  Tendsto (fun i => flat (scalarSlot (f i)) (z i).1) l (𝓝 0) ∧
    Tendsto (fun i => flat (scalarSlot (f i)) (z i).2) l (𝓝 0)

theorem Escape.quiet {α : Type} {l : Filter α} {n : α → ℕ} (e : Escape K)
    (hn : Tendsto n l atTop) {z : α → Label} (hz : ∀ᶠ i in l, z i ∈ K) :
    Escapes l (fun i => e.field (n i)) z := by
  have ht : Tendsto (fun i => ((n i:ℝ)+1)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right l 1 (tendsto_natCast_atTop_atTop.comp hn))
  constructor <;> apply tendsto_zero_iff_norm_tendsto_zero.mpr <;>
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  · exact hz.mono fun i hi => (e.small (n i) _ hi).1
  exact hz.mono fun i hi => (e.small (n i) _ hi).2

end QG.Approximation
