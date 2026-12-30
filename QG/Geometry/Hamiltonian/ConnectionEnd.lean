import QG.Geometry.Hamiltonian.EndApprox

/-! Asymptotic frame connection for the symmetric square root.
All error estimates are pointwise in the end coordinates. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

variable {h F e : Metric3}

def curlMetric (h : Metric3) (i a b : Axis) (x : Space3) :=
  (entryD h b a i x - entryD h a i b x) / 2

theorem MetricEnd.flat (hh : MetricEnd h) (a i j : Axis) :
    Falls 7 (flatGamma h a i j) :=
  (((hh.gradient i a j).add (hh.gradient j a i)).sub (hh.gradient a i j)).div_const _

theorem MetricEnd.connection (hh : MetricEnd h) (hi : MetricEnd (fun x => (h x)⁻¹))
    (a i j : Axis) :
    EndApprox 7 (fun x => gamma3 h x a i j) (flatGamma h a i j) := by
  apply (EndApprox.sum Finset.univ fun b _ =>
    (hi.value a b).mul (EndApprox.refl (hh.flat b i j))).congr
  · exact fun x => (gamma_formula h a i j x).symm
  · intro x
    simp [kr]

theorem coframe_half (H : OrthoFrame h F e) (hs : ∀ x, (F x).IsSymm) (hf : MetricEnd F)
    (i a b : Axis) :
    EndApprox 7 (entryD F i a b) (fun x => entryD h i a b x / 2) := by
  have hF := H.coframe.of_le (by decide : 1 ≤ 2)
  have hsq : (fun x => F x * F x) = h := funext fun x => by
    simpa only [(hs x).eq] using H.square x
  have ha := EndApprox.sum Finset.univ fun j _ =>
    (EndApprox.refl (hf.gradient i a j)).mul (hf.value j b)
  have hb := EndApprox.sum Finset.univ fun j _ =>
    (hf.value a j).mul (EndApprox.refl (hf.gradient i j b))
  have hd : EndApprox 7 (entryD h i a b) (fun x => entryD F i a b x + entryD F i a b x) := by
    apply (ha.add hb).congr
    · intro x
      change (matD F i x * F x + F x * matD F i x) a b = matD h i x a b
      rw [← matD_mul hF hF, hsq]
    · intro x
      simp [kr]
  refine ⟨hf.gradient i a b, ?_⟩
  have he (x : Space3) :
      entryD F i a b x - entryD h i a b x / 2 =
      -(1/2) * (entryD h i a b x - (entryD F i a b x + entryD F i a b x)) := by ring
  simp only [he]
  exact hd.error.scale _

theorem omega_leading (H : OrthoFrame h F e) (hs : ∀ x, (F x).IsSymm)
    (hh : MetricEnd h) (hi : MetricEnd (fun x => (h x)⁻¹)) (hf : MetricEnd F) (he : MetricEnd e)
    (i a b : Axis) :
    EndApprox 7 (fun x => omega h F e i x a b) (curlMetric h i a b) := by
  apply (EndApprox.sum Finset.univ fun j _ =>
    ((EndApprox.sum Finset.univ fun k _ => (hf.value a k).mul
      (hh.connection hi k i j)).sub (coframe_half H hs hf i a j)).mul (he.value j b)).congr
  · intro x
    rfl
  · intro x
    simp [kr, flatGamma, curlMetric]
    ring

theorem curlMetric_trace {h : Metric3} (hh : MatSmooth 1 h) (i : Axis) (x : Space3) :
    (∑ j, curlMetric h j i j x) = admVector h i x / 2 := by
  simp only [curlMetric, ← Finset.sum_div, Finset.sum_sub_distrib, admVector, entryD]
  rw [partialD_sum _ (f := fun j y => h y j j) (fun j _ => hh.differentiable le_rfl j j x)]

end QG.Geometry
