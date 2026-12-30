import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeFlux
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! Stationarity of the relative stress. The common phase drops out of
the two-point kernel before either of its derivatives is taken. -/

noncomputable section
open Filter QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel (cis)
open QG.ScalarModel.BH.Late (vacMetric comparison)
open QG.Canonical.BH.Late (product baseResponse lowerPotential advanced variation)
open scoped Topology ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

variable {Y : Plane → ℂ} {p : Plane} {b : ℝ → ℝ} {k a : ℝ}

private theorem phase_sum (u v : ℝ) : cis (u + v) = cis u * cis v := by
  rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem comparison_separated {F : Barrier} {i : ModeIndex} {h : Bool}
    (hy : comparison F i k 1 b h Y) (p : Plane) (hp : 2 < p.2) :
    Y p = cis (-k * p.1) * Y (0,p.2) := by
  obtain ⟨u, _, _, hu⟩ := hy
  rw [hu p (by simpa using hp), hu (0, p.2) (by simpa using hp)]
  simp only [Late.oneWave, div_one, zero_add]
  rw [mul_add, phase_sum, mul_assoc]

private theorem invariant_part {f l : Radial}
    (x : Plane) (h : ∀ᶠ q in 𝓝 p, f (x + q) = l q) (i : Idx) :
    part i f (x + p) = part i l p := by
  unfold part
  rw [← fderiv_comp_add_left]
  exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq h) _

private theorem kernel_translate
    (hy : ∀ q : Plane, a < q.2 → Y q = cis (-k * q.1) * Y (0,q.2))
    (t : ℝ) {q : Plane} (hp : a < p.2) (hq : a < q.2) :
    product Y ((t,0) + p) ((t,0) + q) = product Y p q := by
  have aux (u : Plane) (hu : a < u.2) : Y ((t,0) + u) = cis (-k*t) * Y u := by
    rw [hy _ (by simpa using hu), hy u hu]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, mul_add, phase_sum, mul_assoc]
  have hc : conj (cis (-k*t)) * cis (-k*t) = 1 := by
    rw [Complex.conj_mul', norm_cis]
    norm_num
  unfold product
  rw [aux p hp, aux q hq, map_mul]
  congr 1
  calc
    _ = (conj (cis (-k*t)) * cis (-k*t)) * (Y p * conj (Y q)) := by ring
    _ = _ := by rw [hc, one_mul]

private theorem mixed_translate
    (hy : ∀ q : Plane, a < q.2 → Y q = cis (-k * q.1) * Y (0,q.2))
    (hp : a < p.2) (t : ℝ) :
    mixed (product Y) ((t,0) + p) = mixed (product Y) p := by
  have h : ∀ᶠ q : Plane in 𝓝 p, a < q.2 := continuousAt_snd.eventually (lt_mem_nhds hp)
  ext i j
  apply invariant_part (p := p) (f := fun q => part j (product Y q) ((t,0) + p))
    (l := fun q => part j (product Y q) p) (t,0) _ i
  filter_upwards [h] with q hq
  exact invariant_part (t,0) (h.mono fun _ hr => kernel_translate hy t hq hr) j

private theorem potential_translate (i : ModeIndex)
    (hy : ∀ q : Plane, a < q.2 → Y q = cis (-k * q.1) * Y (0,q.2))
    (hp : a < p.2) (t : ℝ) :
    lowerPotential (vacMetric 1 b) i (fun q => product Y q q) ((t,0) + p) =
      lowerPotential (vacMetric 1 b) i (fun q => product Y q q) p := by
  let H : Radial := fun q => if i.type = .scalar then product Y q q / q.2 else 0
  have hH (j : Idx) : part j H ((t,0) + p) = part j H p := by
    apply invariant_part
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hp)] with q hq
    simp only [H, kernel_translate hy t hq hq, Prod.snd_add, zero_add]
  have hg : vacMetric 1 b ((t,0) + p) = vacMetric 1 b p := by
    simp [vacMetric, baseMetric]
  have hd (j : Idx) : part j Prod.snd ((t,0) + p) = part j Prod.snd p := by
    simp [part, fderiv_snd]
  unfold lowerPotential F₂ raised
  dsimp only
  unfold H at hH
  simp only [hH, hd, hg, kernel_translate hy t hp hp, Prod.snd_add, zero_add]

/-- All four lowered response entries at every time equal their values on
the zero-time slice, for any pressure satisfying the canonical variation. -/
theorem relative_response_stationary {i : ModeIndex} {U : Plane → Stress}
    (hy : ∀ q : Plane, a < q.2 → Y q = cis (-k * q.1) * Y (0,q.2))
    (hv : variation (vacMetric 1 b) i Y U {q | a < q.2})
    (t x : ℝ) (hx : a < x) :
    (U (t,x)).1 = (U (0,x)).1 := by
  obtain ⟨_, _, _, _, _, hu⟩ := hv
  rw [(hu (t,x) hx).2, (hu (0,x) hx).2]
  have h : (t, (0 : ℝ)) + (0, x) = (t,x) := by simp
  have hT := mixed_translate (p := (0,x)) hy hx t
  have hL := potential_translate (b := b) (p := (0,x)) i hy hx t
  rw [h] at hT hL
  have hg : vacMetric 1 b (t,x) = vacMetric 1 b (0,x) := rfl
  simp only [baseResponse, hT, hL, hg]

end QG.Scalar.Barriers
