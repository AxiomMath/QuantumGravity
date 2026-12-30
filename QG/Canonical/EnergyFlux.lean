import QG.Canonical.FirstOrder

/-! Pointwise divergence identities for the lapse and shift pairings. -/

noncomputable section
open QG.ScalarModel QG.Geometry QG.Geometry.SpatialSimilarity

namespace QG.Canonical.Energy

theorem flux_current {h : Metric3} (hh : MatSmooth 2 h)
    (hd : ∀ x, 0 < (h x).det) : Current (flux h) := by
  intro k
  have hC := densInv_smooth hh hd
  have hG (a i j : Axis) : ContDiff ℝ 1 (fun y => gamma3 h y a i j) :=
    christ_smooth hh hd i a j
  unfold flux connFlux
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hC i j).mul (hG k i j)).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hC i k).mul (hG j i j))

theorem momentumVector_current {h P : Metric3} (hh : MatSmooth 1 h) (hP : MatSmooth 1 P)
    (i : Axis) : Current (momentumVector h P i) := by
  intro k
  exact ContDiff.sum fun j _ => (hh i j).mul (hP j k)

private theorem divergence_mul {f : Function3} {V : Vector3}
    (hf : ContDiff ℝ 1 f) (hV : Current V) (x : Space3) :
    divergence (fun k y => f y * V k y) x =
      f x * divergence V x + ∑ k, partialD f k x * V k x := by
  unfold divergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [partialD_mul (hf.differentiable one_ne_zero x) ((hV k).differentiable one_ne_zero x),
      mul_comm (V k x)]

theorem lapse_eq (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (hh : MatSmooth 2 (z.metric c p)) (hs : ∀ y, (z.metric c p y).IsSymm)
    (hd : ∀ y, 0 < (z.metric c p y).det) (hn : ContDiff ℝ 1 n) (x : Space3) :
    lapse c z p n x = n x * scalarResidual c z p x +
      divergence (fun k y => n y * flux (z.metric c p) k y) x / c.gamma := by
  have hcurv : curvatureVolume (z.metric c p) x = divergence (flux (z.metric c p)) x +
      connBulk (densInv (z.metric c p) x) (gamma3 (z.metric c p) x) :=
    curvatureVolume_eq_div_connFlux_add_connBulk hh hs hd x
  rw [lapse, bulk, z.scalarResidual_eq, hcurv, divergence_mul hn (flux_current hh hd)]
  ring

theorem shift_eq (c : Constants) (z : Fields) (p : Potentials) (i : Axis) (v : Function3)
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ y, 0 < (z.metric c p y).det)
    (hP : MatSmooth 1 (z.momentum c p)) (hs : ∀ y, (z.momentum c p y).IsSymm)
    (hv : ContDiff ℝ 1 v) (x : Space3) :
    shift c z p i v x = v x * momentumResidual c z p x i +
      2 * divergence (fun k y => v y * momentumVector (z.metric c p) (z.momentum c p) i k y) x := by
  have hh₁ : MatSmooth 1 (z.metric c p) := hh.of_le (by decide)
  have hdiv := momentumVector_div (h := z.metric c p) (P := z.momentum c p) (x := x)
    (isUnit_iff_ne_zero.mpr (hd x).ne') (fun k l => (hs x).apply l k)
    (fun a b => hh₁.differentiable le_rfl a b x) (fun a b => hP.differentiable le_rfl a b x) i
  rw [shift, divergence_mul hv (momentumVector_current hh₁ hP i), hdiv]
  simp only [momentumResidual, entryD]
  ring

end QG.Canonical.Energy
