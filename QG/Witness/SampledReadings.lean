import QG.Witness.Disintegration
import QG.Witness.WeakOperators

/-! One earlier instrument and an arbitrary record-dependent
operator table. The partitions are common across matrix entries. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexOrder
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {S Y α : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]
    (I : Instrument H K S Y) (a : SimpleFunc (S × Y) α)

def sampled (T : α → Op K) (s : S) : Op H :=
  ∑ i ∈ a.range, (eventOn I (a ⁻¹' {i}) s).pull (T i)

theorem sampledSetting (T : α → Op K) (ρ : State H) :
    Measurable fun s => ρ.read (sampled I a T s) := by
  refine measurableRead (σ := fun _ => ρ) (fun _ => measurable_const) ?_
  intro u v
  simp only [sampled,sum_apply,inner_sum]
  exact Finset.measurable_fun_sum _ fun i _ => eventOnMeas I (a.measurableSet_fiber i) (T i) u v

theorem sampledRead (T : α → Op K) (s : S) (ρ : State H) :
    ρ.read (sampled I a T s) = ∫ y,
      ((outcome I s ρ).state y).read (T (a (s,y))) ∂(outcome I s ρ).law := by
  classical
  let V := outcome I s ρ
  let D (i) := (fun y => a (s,y)) ⁻¹' {i}
  have hd (i) : MeasurableSet (D i) := measurable_prodMk_left (a.measurableSet_fiber i)
  have he (y) : (V.state y).read (T (a (s,y))) =
      ∑ i ∈ a.range, (D i).indicator (fun z => (V.state z).read (T i)) y := by
    rw [Finset.sum_eq_single_of_mem (a (s,y)) (a.mem_range_self _),
      Set.indicator_of_mem (show y ∈ D (a (s,y)) from rfl)]
    intro i _ hi
    exact Set.indicator_of_notMem (show y ∉ D i from Ne.symm hi) _
  change readFunctional ρ (sampled I a T s) = ∫ y, (V.state y).read _ ∂V.law
  simp_rw [he]
  rw [sampled,map_sum,integral_finsetSum _ fun i _ => (V.integrable _).indicator (hd i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hd i)]
  exact (outcomeRead I s ρ (hd i) (T i)).symm

theorem sampledBound (T : α → Op K) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ i, ‖T i‖ ≤ c)
    (s : S) : ‖sampled I a T s‖ ≤ c := by
  rcases hc.eq_or_lt with rfl | hp
  · have he : T = 0 := funext fun i => norm_le_zero_iff.mp (hb i)
    simp [sampled,he]
  let b := a.map fun i => (c : ℂ)⁻¹ • T i
  have ht (p) : ‖b p‖ ≤ 1 := by
    change ‖(c : ℂ)⁻¹ • T (a p)‖ ≤ 1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc,inv_mul_le_iff₀ hp,mul_one]
    exact hb _
  have he : sampled I a T s = (c : ℂ) • sampled I b id s := by
    apply operatorReadExt
    intro ρ
    rw [sampledRead,readScale,sampledRead,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [b,SimpleFunc.map_apply,id,readScale,← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul]
  rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc (partitionBound I b ht s)

theorem sampledPositive {n : ℕ} (T : α → Fin n → Fin n → Op K)
    (ht : ∀ p, MatrixPositive (T p)) (s : S) :
    MatrixPositive fun i j => sampled I a (fun p => T p i j) s := by
  intro v
  simp only [sampled,sum_apply,inner_sum]
  simp_rw [Finset.sum_comm (t := a.range)]
  exact Finset.sum_nonneg fun p _ => (eventOn I (a ⁻¹' {p}) s).cp n (T p) (ht p) v

variable {a : ℕ → SimpleFunc (S × Y) (S × Y)}

theorem sampledLimit (T : S × Y → Op K) {c : ℝ} (hb : ∀ p, ‖T p‖ ≤ c)
    (ha : ∀ p, EntryLimit (fun n => T (a n p)) (T p)) (s : S) (ρ : State H) :
    Tendsto (fun n => ρ.read (sampled I (a n) T s)) atTop
      (𝓝 (∫ y, ((outcome I s ρ).state y).read (T (s,y)) ∂(outcome I s ρ).law)) := by
  simp_rw [sampledRead]
  apply boundedIntegralLimit (c := c)
  · intro n
    apply measurableRead (outcome I s ρ).readings
    exact fun u v => (((a n).map fun p => ⟪u,T p v⟫_ℂ).measurable).comp measurable_prodMk_left
  · exact fun _ _ => (readBound _ _).trans (hb _)
  exact fun y => (ha (s,y)).read (fun _ => hb _) _

end QG.Witness
