import QG.Approximation.FiniteNets.MixedLines

/-! Each length is allowed its own label tests. Shorter subwords, including the empty word, keep the controls assigned to the original length. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

structure LabelLists where
  sets : ℕ → ℕ → Set Label
  grows : ∀ n, Monotone (sets n)
  cover : ∀ n z, ∃ j, sets n j ∈ 𝓝 z

variable {j n : ℕ}

def onDate (j : ℕ) : ProductLetter → Prop
  | .time ζ => ‖ζ.val‖ ≤ j
  | _ => True

namespace LabelLists

variable (L : LabelLists)

def tested (j : ℕ) (u : List Pulse) :=
  ∃ n ≤ j, Pack (L.sets n j) n u

def mixed (j : ℕ) (w : List ProductLetter) :=
  ∃ n ≤ j, w.length ≤ n ∧ ∀ l ∈ w, Accepts (L.sets n j) l ∧ onDate j l

def conditions (n : ℕ) (w : Cutoffs.Mixed n) (j : ℕ) :=
  {z : Cutoffs.Sample n | ∀ i, Cutoffs.labelAt z i ∈ L.sets w.length j ∧
    (z.1 i).2.1 ∈ L.sets w.length j}

theorem nested (n : ℕ) (w : Cutoffs.Mixed n) : Monotone (L.conditions n w) :=
  fun _ _ h _ hy i => ⟨L.grows _ h (hy i).1,L.grows _ h (hy i).2⟩

theorem covers (n : ℕ) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    ∃ j, L.conditions n w j ∈ 𝓝 z := by
  have he (i : Fin n) : ∀ᶠ j in atTop, ∀ᶠ y in 𝓝 z,
      Cutoffs.labelAt y i ∈ L.sets w.length j ∧ (y.1 i).2.1 ∈ L.sets w.length j := by
    obtain ⟨a,ha⟩ := L.cover w.length (Cutoffs.labelAt z i)
    obtain ⟨b,hb⟩ := L.cover w.length (z.1 i).2.1
    have h₁ : Continuous fun y : Cutoffs.Sample n => Cutoffs.labelAt y i := by
      unfold Cutoffs.labelAt
      fun_prop
    have h₂ : Continuous fun y : Cutoffs.Sample n => (y.1 i).2.1 := by fun_prop
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with j hj hk
    filter_upwards [(h₁.tendsto z).eventually (ha),
      (h₂.tendsto z).eventually (hb)] with y h g
    exact ⟨L.grows _ hj h,L.grows _ hk g⟩
  obtain ⟨j,hj⟩ := (eventually_all.mpr he).exists
  exact ⟨j,eventually_all.mpr hj⟩

def samples : TestLists := ⟨L.conditions,L.nested,L.covers⟩

theorem accepts {hbar : ℝ} {z : Cutoffs.Sample n} {w : Cutoffs.Mixed n}
    (hz : z ∈ L.samples.bounded hbar n w j) :
    L.mixed j (w.map (sampleLetter hbar z)) := by
  refine ⟨w.length,hz.2.1,(List.length_map ..).le,fun l hl => ?_⟩
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hl
  cases m with
  | energy => exact ⟨trivial,trivial⟩
  | heat i =>
    have hb := (Finset.single_le_sum
      (f := fun a => max ‖(sampleDate hbar z a).val‖
        (max (labelSize (Cutoffs.labelAt z a)) (labelSize (z.1 a).2.1)))
      (fun _ _ => le_max_of_le_left (norm_nonneg _)) (Finset.mem_univ i)).trans hz.2.2
    exact ⟨trivial, le_of_max_le_left hb⟩
  | disp i | gen i => exact ⟨(hz.1 i).1,trivial⟩
  | dir i => exact ⟨(hz.1 i).2,trivial⟩

end LabelLists
end QG.Approximation
