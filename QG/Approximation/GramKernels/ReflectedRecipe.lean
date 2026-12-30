import QG.Approximation.GramKernels.UniformStamps

/-! A single finite recipe recovers the full equal-time Gram tests, preserving the two reflections by construction. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


variable {k j r : ℕ} {H : Hilbert} {c : Constants} {C : Continuum c.hbar}
    {L : LabelLists} {V : ActivePlane} {D : Dynamics H c.hbar} {ε : ℝ}

theorem mirror_average {f : Mirror → ℂ} {x : ℂ} (h : ∀ m, dist (f m) x ≤ ε) :
    dist (∑ m, (1/4:ℂ)*f m) x ≤ ε := by
  have he : (∑ m : Mirror, (1/4:ℂ)*x) = x := by
    simp [Mirror]
  rw [dist_eq_norm_sub,← he,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g := fun _ => (1/4:ℝ) * ε) ?_).trans ?_)
  · intro m _
    rw [← mul_sub,norm_mul,← dist_eq_norm_sub]
    norm_num
    exact h m
  simp [Mirror]

theorem coherent_recipe {S : Sectors C.H} {l : ℕ → ℕ} {v : Fin k → C.H.E}
    (P : WeightedAxes) (a : PricedLists (c := c) C.D L l) (hm : Mirrors L)
    (ha : SmoothActions C.D C.D.energy) (hg : ExpGrowth C.D)
    (hp : LetterSymmetries S C.D.S) (j : ℕ) (d : Levels k)
    (hv : ∀ i, v i ∈ admissible C.D S (d.sign i)) (he : 0 < ε) :
    ∃ R : Recipe k, R.Approximates d c.hbar (current C.D) L j v ε := by
  obtain ⟨V,E,hr⟩ := responding_stage (C := C) (v := v) a ha hg j
    (fun i => (hv i).1) (half_pos he)
  obtain ⟨g⟩ := E.coordinates_exist
  have ht : L2Small (L.signedPool j) := L2Small.signed (a.pool j)
  obtain ⟨e⟩ := escape_exists P (g.region_small ht)
  obtain ⟨n,hn⟩ := (g.uniform d ht e (j+j) (half_pos he)).exists
  refine ⟨g.recipe (e.field n),fun i t u w hu hw => (dist_triangle _ _ _).trans
    ((add_le_add (hn i t _ (LabelLists.fold_pack hu hw)) ?_).trans_eq (add_halves ε))⟩
  rw [g.reduced_eq]
  exact mirror_average fun m => hr.reflected (C := C) (d := d) a hm hp hv m i t u w hu hw

end QG.Approximation
