import QG.Scalar.Fields.Reconstruction.WaveSmoothSolve

/-! Exact initial zero strips of the Fourier-cut trajectories and their
common spatial derivative limits. -/

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace QG.Scalar.Fields
open ScalarModel
namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

/-- If the initial data and forcing vanish on an initial subinterval,
every cutoff solution vanishes throughout that same interval. -/
theorem CutEvolution.zero_on_initial_strip {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U)
    {d : ℝ} (hdb : d ≤ b) (h₀ : data.initial [] = 0)
    (hf : ∀ t ∈ Icc a d, data.forcing [] t = 0) :
    ∀ n t, t ∈ Icc a d → U n t = 0 := by
  let A (t : ℝ) (k : Axis) (x : Space3) : Matrix ι ι ℝ :=
    Matrix.of fun i j => (s.principal k i j).point [] t x
  obtain ⟨M,_,hB,hM⟩ := s.bounds []
  choose N _ _ hN using fun k : Axis => s.bounds [k]
  let K : ℝ≥0 := ∑ k : Axis, N k
  have hD (t : ℝ) (k : Axis) (i j : ι) (x : Space3) :
      ‖partialD (fun y => A t k y i j) k x‖ ≤ K := by
    change ‖partialD ((s.principal k i j).point [] t) k x‖ ≤ K
    rw [(s.principal k i j).spatialDerivative]
    exact (hN k t k i j x).trans (by exact_mod_cast
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k) : N k ≤ K))
  intro n t ht
  have hE := waveCut_energy_gronwall n A (s.A []) (s.B []) (U n) (data.forcing [])
    (S := 0) K.coe_nonneg M.coe_nonneg
    (fun r _ k i j => (s.principal k i j).repr [] r)
    (fun r _ k i j => (s.principal k i j).smooth [] r)
    (fun r _ k z => s.symmetric r k z) (fun r _ => hM r) (fun r _ => hD r) (fun r _ => hB r)
    (fun r hr => by simp [hf r hr]) (fun r hr => h.2 n r ⟨hr.1, hr.2.trans hdb⟩) t ht
  have hUa : U n a = 0 := by rw [h.1 n, h₀, map_zero]
  have hz : ∑ i, ‖U n t i‖ ^ 2 ≤ 0 := by
    simpa [hUa, gronwallBound] using hE
  funext i
  change U n t i = 0
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg ‖U n t j‖) (Finset.mem_univ i)).trans hz
  exact norm_eq_zero.mp (le_antisymm (by nlinarith only [hi, norm_nonneg (U n t i)]) (norm_nonneg _))

/-- All uncut derivative representatives inherit the zero strip from the
same approximating cutoff solutions. -/
theorem CutEvolution.spatialFamily_zero_on_initial_strip
    {s : WaveSmoothSystem ι} {data : WaveSmoothData ι} {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2}
    (h : s.CutEvolution data a b U) {V : List Axis → ℝ → ι → WaveFourierL2}
    (hV : ∀ w, TendstoUniformlyOn (fun n t => cutDerivativeWord n (U n t) w) (V w) atTop (Icc a b))
    {d : ℝ} (hdb : d ≤ b) (h₀ : data.initial [] = 0) (hf : ∀ t ∈ Icc a d, data.forcing [] t = 0) :
    ∀ w t, t ∈ Icc a d → V w t = 0 := by
  have hz (n : ℕ) (w : List Axis) : cutDerivativeWord n (0 : ι → WaveFourierL2) w = 0 := by
    induction w with
    | nil => rfl
    | cons j w ih => simpa only [cutDerivativeWord, map_zero] using ih
  intro w t ht
  exact tendsto_nhds_unique ((hV w).tendsto_at ⟨ht.1, ht.2.trans hdb⟩)
    (tendsto_const_nhds.congr fun n => (by rw [h.zero_on_initial_strip hdb h₀ hf n t ht, hz]))

end WaveSmoothSystem
end QG.Scalar.Fields
