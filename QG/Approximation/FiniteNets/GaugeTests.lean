import QG.Approximation.FiniteNets.SchwartzTests
import QG.Approximation.FiniteNets.FourierGauge
import QG.Approximation.FiniteNets.LabelLists

/-! Take increasing Schwartz neighborhoods separately at every length. Any fixed compact set of labels lies in one of the resulting sets. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

def sliceWindow (r j : ℕ) :=
  {u : Slice | ∀ i, envelope r r (spectrum i u) ≤ j}

def windows (r : ℕ → ℕ) : LabelLists where
  sets n j := sliceWindow (r n) j ×ˢ sliceWindow (r n) j
  grows := by
    intro n i j h z hz
    have hl : sliceWindow (r n) i ⊆ sliceWindow (r n) j :=
      fun _ hv a => (hv a).trans (Nat.cast_le.mpr h)
    exact ⟨hl hz.1,hl hz.2⟩
  cover n z := by
    have each (u : Slice) : ∀ᶠ j in atTop, sliceWindow (r n) j ∈ 𝓝 u := by
      have hi (i : Component) : ∀ᶠ j : ℕ in atTop, ∀ᶠ v in 𝓝 u,
          envelope (r n) (r n) (spectrum i v) ≤ j := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_gt_atTop (envelope (r n) (r n) (spectrum i u)))] with j hj
        exact (((continuous_envelope _ _).comp (spectrum i).continuous).tendsto u).eventually_le_const hj
      filter_upwards [eventually_all.mpr hi] with j hj
      exact eventually_all.mpr hj
    obtain ⟨j,hj,hj'⟩ := ((each z.1).and (each z.2)).exists
    exact ⟨j,prod_mem_nhds hj hj'⟩

theorem gauge_tests (p : ℕ) :
    ∃ r, ∀ j, TotallyBounded (row p '' sliceWindow r j) := by
  obtain ⟨r,hr⟩ := finite_schwartz_test (readSpectrum p)
  refine ⟨r,fun j => tb_function fun i => ?_⟩
  change TotallyBounded ((fun u => readSpectrum p (spectrum i u)) '' sliceWindow r j)
  rw [← image_image]
  apply hr _ (j+1) (by positivity)
  rintro _ ⟨u,hu,rfl⟩
  exact (hu i).trans (le_add_of_nonneg_right zero_le_one)

theorem gauge_lists (p : ℕ → ℕ) :
    ∃ L : LabelLists, ∀ n j, TotallyBounded (gauge (p n) '' L.sets n j) := by
  choose r hr using fun n => gauge_tests (p n)
  refine ⟨windows r,fun n j => tb_pair ?_ ?_⟩
  · apply (hr n j).subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.1,hz.1,rfl⟩
  apply (hr n j).subset
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z.2,hz.2,rfl⟩

end QG.Approximation
