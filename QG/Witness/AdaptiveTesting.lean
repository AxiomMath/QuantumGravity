import QG.Witness.Advance
import QG.ScalarModel.Information

/-! Every bounded weakly measurable later test preserves measurable
dependence on initial controls and affinity in the global input. First
approximate scalar entries by simple choices, then take finite sections. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {F H K : Hilbert} {S X Y ι : Type} [MeasurableSpace S] [MeasurableSpace X]

structure AffineReading (q : S → State F → ℂ) : Prop where
  setting : ∀ ρ, Measurable fun s => q s ρ
  mix : ∀ s, ∀ {j : Type} [Fintype j] {p : j → ℝ} {ρ : j → State F} {σ : State F},
    mixture p ρ σ → q s σ = ∑ i, (p i : ℂ) * q s (ρ i)

namespace AffineReading

theorem same {q : S → State F → ℂ} (hq : AffineReading q) (s : S) {ρ σ : State F}
    (he : SameState ρ σ) : q s ρ = q s σ := by
  have hm : mixture (fun _ : Unit => 1) (fun _ => σ) ρ :=
    ⟨fun _ => zero_le_one,by simp,fun T => by simpa using he T⟩
  simpa using hq.mix s hm

theorem scale {q : S → State F → ℂ} (hq : AffineReading q) (a : ℂ) :
    AffineReading (fun s ρ => a * q s ρ) := by
  refine ⟨fun ρ => measurable_const.mul (hq.setting ρ), ?_⟩
  intro s j _ p ρ σ hm
  rw [hq.mix s hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum (t : Finset ι) {q : ι → S → State F → ℂ} (h : ∀ i ∈ t, AffineReading (q i)) :
    AffineReading (fun s ρ => ∑ i ∈ t, q i s ρ) := by
  refine ⟨fun ρ => Finset.measurable_fun_sum _ fun i hi => (h _ hi).setting ρ,?_⟩
  intro s j _ p ρ σ hm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun i hi => (h _ hi).mix s hm

theorem limit {q : ι → S → State F → ℂ} {g : S → State F → ℂ}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (h : ∀ i, AffineReading (q i))
    (hl : ∀ s ρ, Tendsto (fun i => q i s ρ) l (𝓝 (g s ρ))) : AffineReading g := by
  refine ⟨fun ρ => measurable_of_tendsto_metrizable' l (fun i => (h i).setting ρ)
    (tendsto_pi_nhds.mpr fun s => hl s ρ),?_⟩
  intro s j _ p ρ σ hm
  apply tendsto_nhds_unique (hl s σ)
  exact (tendsto_finsetSum _ fun i _ => (hl s (ρ i)).const_mul (p i : ℂ)).congr
    fun k => ((h k).mix s hm).symm

end AffineReading

def AffineLaw (W : S → State F → Ensemble H X) : Prop :=
  ∀ D, MeasurableSet D → ∀ T : Op H, AffineReading fun s ρ => (W s ρ).read D T

namespace AffineLaw

variable {W : S → State F → Ensemble H X} (h : AffineLaw W)
include h

theorem simple (a : SimpleFunc X ℂ) (T : Op H) :
    AffineReading (fun s ρ =>
      ∫ x, a x * ((W s ρ).state x).read T ∂(W s ρ).law) := by
  classical
  let D := fun c => a ⁻¹' {c}
  have hd (c) : MeasurableSet (D c) := a.measurable (measurableSet_singleton _)
  have he (V : Ensemble H X) :
      (∫ x, a x * (V.state x).read T ∂V.law) = ∑ c ∈ a.range, c * V.read (D c) T := by
    let f := fun c x => (D c).indicator (fun y => c * (V.state y).read T) x
    have he' (x) : a x * (V.state x).read T = ∑ c ∈ a.range, f c x := by
      rw [Finset.sum_eq_single_of_mem (a x) (a.mem_range_self x)]
      · simp only [f,Set.indicator_of_mem (show x ∈ D (a x) from rfl)]
      intro c _ hc
      simp only [f,Set.indicator_of_notMem (show x ∉ D c from Ne.symm hc)]
    simp_rw [he']
    rw [integral_finsetSum _ fun c _ => ((V.integrable T).const_mul c).indicator (hd c)]
    apply Finset.sum_congr rfl
    intro c _
    simp only [integral_indicator (hd _),integral_const_mul,Ensemble.read]
  simp_rw [he]
  exact AffineReading.sum _ fun c _ => (h (D c) (hd c) T).scale c

theorem weighted {a : X → ℂ} {M : ℝ} (ha : Measurable a) (hb : ∀ x, ‖a x‖ ≤ M)
    (T : Op H) : AffineReading fun s ρ =>
      ∫ x, a x * ((W s ρ).state x).read T ∂(W s ρ).law := by
  let u := SimpleFunc.approxOn a ha Set.univ 0 (Set.mem_univ _)
  apply AffineReading.limit (l := atTop) (fun n => h.simple (u n) T)
  intro s ρ
  apply boundedIntegralLimit (c := (M + M) * ‖T‖)
  · exact fun n => (u n).measurable.mul ((W s ρ).readings T)
  · intro n x
    rw [norm_mul]
    have hp := (norm_nonneg _).trans (hb x)
    exact mul_le_mul ((SimpleFunc.norm_approxOn_zero_le ha (Set.mem_univ _) x n).trans
      (add_le_add (hb x) (hb x))) (readBound _ _) (norm_nonneg _) (add_nonneg hp hp)
  intro x
  exact (SimpleFunc.tendsto_approxOn ha (Set.mem_univ _) (subset_closure (Set.mem_univ (a x)))).mul_const _

theorem varying {A : X → Op H} {M : ℝ} (hA : ∀ v w, Measurable fun x => ⟪v,A x w⟫_ℂ)
    (hb : ∀ x, ‖A x‖ ≤ M) :
    AffineReading fun s ρ => ∫ x, ((W s ρ).state x).read (A x) ∂(W s ρ).law := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H.E
  let _ := Registration.countableBasisIndex b
  let a := fun i j x => ⟪b i,A x (b j)⟫_ℂ
  have hab (i j x) : ‖a i j x‖ ≤ M := by
    apply (norm_inner_le_norm _ _).trans
    rw [b.orthonormal.1,one_mul]
    exact ((A x).le_opNorm _).trans (by rw [b.orthonormal.1,mul_one]; exact hb x)
  let q := fun (t : Finset ι) s ρ =>
    ∫ x, ((W s ρ).state x).read (compress b t (A x)) ∂(W s ρ).law
  have hq (t : Finset ι) : AffineReading (q t) := by
    have he (V : Ensemble H X) :
        (∫ x, (V.state x).read (compress b t (A x)) ∂V.law) =
        ∑ i ∈ t, ∑ j ∈ t, ∫ x, a i j x * (V.state x).read (matrixUnit b i j) ∂V.law := by
      have hi (i j) := (V.integrable (matrixUnit b i j)).bdd_mul
        (hA (b i) (b j)).aestronglyMeasurable (ae_of_all _ (hab i j))
      simp only [compressRead]
      rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun _ _ => hi i _
    simp only [q,he]
    exact AffineReading.sum _ fun i _ => AffineReading.sum _ fun j _ =>
      h.weighted (hA _ _) (hab i j) _
  apply AffineReading.limit (l := atTop) hq
  intro s ρ
  apply boundedIntegralLimit (c := M)
  · intro t
    simp only [compressRead]
    exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
      (hA _ _).mul ((W s ρ).readings _)
  · exact fun t x => (readBound _ _).trans ((compressBound _ _ _).trans (hb x))
  exact fun _ => densityLimit b _ _

theorem next [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (I : Instrument H K X Y) : AffineLaw (fun s ρ => advance (W s ρ) I) := by
  intro D hd T
  simp only [advanceRead _ _ hd]
  exact h.varying (eventOnMeas I hd T) (fun x => pullNorm (eventOn I D x) T)

end AffineLaw

end QG.Witness
