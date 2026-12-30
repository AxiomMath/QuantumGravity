import QG.Canonical.FirstOrder
import QG.Geometry.Hamiltonian.RelativeEnergy

/-! Spatial decay and integrability for the first-order constraint pairings. -/

noncomputable section

namespace QG.Canonical.Energy

open QG.ScalarModel QG.Geometry MeasureTheory

variable {c : Constants} {z : Label} {p : Potentials} {n : Function3}

theorem flux_falls (hh : MetricEnd (metric c z p))
    (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1))
    (k : Axis) : Falls 7 (flux (metric c z p) k) := by
  generalize metric c z p = h at hh hi hv ⊢
  have hD (i j : Axis) : EndApprox 0 (fun x => densInv h x i j) (fun _ => kr i j) :=
    (hv.mul (hi.value i j)).congr (fun _ => rfl) (fun _ => one_mul _)
  have hΓ (a i j : Axis) : Falls 7 (fun x => gamma3 h x a i j) :=
    (hh.connection hi a i j).bound
  unfold flux connFlux
  exact (Falls.sum _ fun i _ => Falls.sum _ fun j _ => (hD i j).bound.mul (hΓ k i j)).sub
    (Falls.sum _ fun i _ => Falls.sum _ fun j _ => (hD i k).bound.mul (hΓ j i j))

private theorem piTensor_falls (hp : PotentialEnd p) (i j : Axis) :
    Falls 7 (fun x => piTensor c z p x i j) := by
  have hTrace := Falls.sum Finset.univ fun k _ => (hp.vector k).gradient k
  simp only [piTensor, Matrix.of_apply]
  exact ((((test_falls 1 (z.2.1.val i j)).div_const c.kappa).add
    ((hp.vector j).gradient i)).add ((hp.vector i).gradient j)).sub
    (hTrace.scale (2 / 3 * kr i j))

private theorem momentumVector_entries_fall {h P : Metric3} (hh : MetricEnd h) (i k : Axis)
    (hP : ∀ j, Falls 7 (fun x => P x j k)) : Falls 7 (momentumVector h P i k) := by
  unfold momentumVector
  refine Falls.sum (u := fun j x => h x i j * P x j k) Finset.univ ?_
  intro j _
  have he : Falls 0 (fun x => h x i j) := (hh.value i j).bound
  simpa only [Nat.zero_add] using he.mul (hP j)

set_option maxHeartbeats 800000 in
theorem momentumVector_falls (hp : PotentialEnd p) (hh : MetricEnd (metric c z p))
    (i k : Axis) : Falls 7 (momentumVector (metric c z p) (piTensor c z p) i k) :=
  momentumVector_entries_fall (h := metric c z p) (P := piTensor c z p) hh i k
    (fun j => piTensor_falls (c := c) (z := z) hp j k)

theorem lapse_integrable (hh : MetricEnd (metric c z p))
    (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1))
    (hb : Integrable (bulkEnergy c z p)) (hn : EndField n) :
    Integrable (lapse c (fields z) p n) := by
  obtain ⟨N, hN⟩ := (hn.field.weaken (Nat.zero_le _)).rep
  have hMain : Integrable (fun x => n x * bulkEnergy c z p x) := by
    simpa only [hN, weight_zero, one_mul, mul_comm] using integrable_bounded hb N
  have hFlux := Falls.sum Finset.univ fun k _ => (hn.gradient k).mul (flux_falls hh hi hv k)
  exact hMain.fun_add ((hFlux.integrable (by decide)).div_const c.gamma)

theorem shift_integrable (hp : PotentialEnd p) (hh : MetricEnd (metric c z p))
    (hn : EndField n) (i : Axis) : Integrable (shift c (fields z) p i n) := by
  have hPiPhi := (test_falls 1 z.2.2).mul (test_falls 1 (testD i z.1.2))
  have hPdh := Falls.sum Finset.univ fun k _ => Falls.sum Finset.univ fun l _ =>
    (piTensor_falls (c := c) (z := z) hp k l).mul (hh.gradient i k l)
  have hMain := hn.field.mul (hPiPhi.add hPdh)
  have hFlux := Falls.sum Finset.univ fun k _ =>
    (hn.gradient k).mul (momentumVector_falls hp hh i k)
  exact (hMain.integrable (by decide)).fun_add
    ((hFlux.integrable (by decide)).const_mul 2)

end QG.Canonical.Energy
