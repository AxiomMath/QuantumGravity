import QG.Scalar.Geometry.Dirichlet.HessianVariation

/-! Relative reduced energy and its derivative under a common translation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- Subtract the tangent of the reduced energy at the reference phase. -/
def StationaryEnergy.relative {c : Constants} (B : StationaryEnergy c) (p q : Phase) : ℝ :=
  B.e p - B.e q - fderiv ℝ B.e q (p - q)

private theorem remainder_eq_half {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f 1 - f 0 - f' 0 = f'' t / 2 := by
  let R := f 1 - f 0 - f' 0
  let g (t : ℝ) := f t - f 0 - t * f' 0 - R * t ^ 2
  let g' (t : ℝ) := f' t - f' 0 - R * (2 * t)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    simpa only [g, g', Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (((hf t ht).sub_const (f 0)).sub (hasDerivAt_mul_const (f' 0))).sub
        ((hasDerivAt_pow 2 t).const_mul R)
  have hg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g' (f'' t - R * 2) t := by
    simpa only [g', mul_one] using! ((hff t ht).sub_const (f' 0)).sub
      (((hasDerivAt_id' t).const_mul 2).const_mul R)
  have hends : g 0 = g 1 := by simp [g, R]
  obtain ⟨s, hs, hsg⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) hends
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hends' : g' 0 = g' s := by rw [hsg]; simp [g']
  have hle : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2.le
  obtain ⟨t, ht, htg⟩ := exists_hasDerivAt_eq_zero hs.1
    (fun t ht => (hg' t (hle ht)).continuousAt.continuousWithinAt) hends'
    (fun t ht => hg' t (hle (Ioo_subset_Icc_self ht)))
  exact ⟨t, ⟨ht.1, ht.2.trans hs.2⟩, by linarith only [htg, show R = f 1 - f 0 - f' 0 from rfl]⟩

private theorem affine_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phase → F} (q d : Phase) (t : ℝ) (hf : DifferentiableAt ℝ f (q + t • d)) :
    HasDerivAt (fun s : ℝ => f (q + s • d)) (fderiv ℝ f (q + t • d) d) t := by
  have hline : HasDerivAt (fun s : ℝ => q + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add q
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq t hline rfl

private theorem affine_eval_hasDerivAt {f : Phase → Phase →L[ℝ] ℝ}
    (q d w : Phase) (t : ℝ) (hf : DifferentiableAt ℝ f (q + t • d)) :
    HasDerivAt (fun s : ℝ => f (q + s • d) w) (fderiv ℝ f (q + t • d) d w) t := by
  simpa only [map_zero, add_zero] using!
    (affine_hasDerivAt q d t hf).clm_apply (hasDerivAt_const t w)

private theorem abs_derivative_le_of_sub_bound {f : ℝ → ℝ} {d M : ℝ}
    (hd : HasDerivAt f d 0) (hb : ∀ᶠ h in 𝓝 (0 : ℝ), |f h - f 0| ≤ M * |h|) :
    |d| ≤ M := by
  apply le_of_tendsto hd.tendsto_slope_zero.abs
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hn
  have hpos : 0 < |h| := abs_pos.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hn)
  simp only [zero_add, smul_eq_mul]
  rw [← div_eq_inv_mul, abs_div]
  exact (div_le_iff₀ hpos).2 hh

private theorem inBall_chord {r : ℝ} {u v : Amp} (hu : inBall r u) (hv : inBall r v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : inBall r (v + t • (u - v)) := by
  have he : v + t • (u - v) = (1 - t) • v + t • u := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  have hvs := x_smul (1 - t) hv.1
  have hus := x_smul t hu.1
  refine ⟨x_add hvs hus, (xNorm_add_le hvs hus).trans_lt ?_⟩
  rw [xNorm_smul _ hv.1, xNorm_smul _ hu.1, abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1]
  calc
    (1 - t) * xNorm 2 v + t * xNorm 2 u ≤ (1 - t) * max (xNorm 2 v) (xNorm 2 u) +
        t * max (xNorm 2 v) (xNorm 2 u) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
    _ = max (xNorm 2 v) (xNorm 2 u) := by ring
    _ < r := max_lt hv.2 hu.2


private theorem relative_translate_hasDerivAt {c : Constants} {B : StationaryEnergy c}
    {p q b : Phase} (hp : AnalyticAt ℝ B.e p) (hq : AnalyticAt ℝ B.e q) :
    HasDerivAt (fun h : ℝ => B.relative (p + h • b) (q + h • b))
      (fderiv ℝ B.e p b - fderiv ℝ B.e q b - fderiv ℝ (fderiv ℝ B.e) q b (p - q)) 0 := by
  have hp' : DifferentiableAt ℝ B.e (p + (0 : ℝ) • b) := by simpa using hp.differentiableAt
  have hq' : DifferentiableAt ℝ B.e (q + (0 : ℝ) • b) := by simpa using hq.differentiableAt
  have hq'' : DifferentiableAt ℝ (fderiv ℝ B.e) (q + (0 : ℝ) • b) := by
    simpa using hq.fderiv.differentiableAt
  simpa only [StationaryEnergy.relative, add_sub_add_right_eq_sub, zero_smul, add_zero] using!
    ((affine_hasDerivAt p b 0 hp').sub (affine_hasDerivAt q b 0 hq')).sub
      (affine_eval_hasDerivAt q b (p - q) 0 hq'')

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

include G in
private theorem hessian_at_zero (w : Amp) (hw : X 2 w) :
    fderiv ℝ (fderiv ℝ B.e) 0 (coordinates 2 w) (coordinates 2 w) = 2 * normAmp w ^ 2 := by
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  rw [← coordinates_zero 2, G.hessian_eq h0 hw hw,
    realFrame_pair_congr (G.linearization_zero w hw) EventuallyEq.rfl,
    pair_norm_sq (amplitude_norm_of_X hw).1, ← Complex.ofReal_pow, Complex.ofReal_re]


/-- The relative energy controls the physical L² separation. Its derivative
under a common translation is quadratic in that separation. -/
theorem relative_bounds :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0, ∀ u v, inBall r u → inBall r v →
      let p := coordinates 2 u
      let q := coordinates 2 v
      normAmp (u - v) ^ 2 / 2 ≤ B.relative p q ∧
        B.relative p q ≤ 2 * normAmp (u - v) ^ 2 ∧
        ∀ a, X 2 a →
          |fderiv ℝ B.e p (coordinates 2 a) - fderiv ℝ B.e q (coordinates 2 a) -
            fderiv ℝ (fderiv ℝ B.e) q (coordinates 2 a) (p - q)| ≤
              K * ‖coordinates 2 a‖ * normAmp (u - v) ^ 2 := by
  obtain ⟨rH, hrH, hrHG, C, hC, hH⟩ := G.hessian_lipschitz
  let R := min rH (1 / C)
  let r := R / 2
  have hR : 0 < R := lt_min hrH (div_pos zero_lt_one hC)
  have hr : 0 < r := div_pos hR zero_lt_two
  have hRR : R ≤ rH := min_le_left _ _
  have hrR : r ≤ R := div_le_self hR.le one_le_two
  have hlarge {y : Amp} (hy : inBall R y) : inBall rH y := ⟨hy.1, hy.2.trans_le hRR⟩
  have henergy {y : Amp} (hy : inBall R y) : AnalyticAt ℝ B.e (coordinates 2 y) :=
    G.energy_analytic ⟨hy.1, (hlarge hy).2.trans_le hrHG⟩
  have hsmall {y : Amp} (hy : inBall r y) : inBall R y := ⟨hy.1, hy.2.trans_le hrR⟩
  have h0 : inBall rH 0 := ⟨x_zero _, by simpa only [xNorm_zero] using hrH⟩
  refine ⟨r, hr, hrR.trans (hRR.trans hrHG), C, hC, ?_⟩
  intro u v hu hv
  let p := coordinates 2 u
  let q := coordinates 2 v
  let w := u - v
  let d := coordinates 2 w
  have hw : X 2 w := x_sub hu.1 hv.1
  have hd : d = p - q := coordinates_sub hu.1 hv.1
  have hqd : q + d = p := by rw [hd]; abel
  let chord (t : ℝ) := v + t • w
  have hchord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : inBall r (chord t) :=
    inBall_chord hu hv ht
  have hcoord (t : ℝ) : coordinates 2 (chord t) = q + t • d := by
    change coordinates 2 (v + t • w) = q + t • d
    rw [coordinates_add hv.1 (x_smul t hw), coordinates_smul t hw]
  let F (x : Phase) (t : ℝ) := B.e (x + t • d)
  let F' (x : Phase) (t : ℝ) := fderiv ℝ B.e (x + t • d) d
  let F'' (x : Phase) (t : ℝ) := fderiv ℝ (fderiv ℝ B.e) (x + t • d) d d
  have hF (x : Phase) (t : ℝ) (h : AnalyticAt ℝ B.e (x + t • d)) :
      HasDerivAt (F x) (F' x t) t ∧ HasDerivAt (F' x) (F'' x t) t :=
    ⟨affine_hasDerivAt x d t h.differentiableAt,
      affine_eval_hasDerivAt x d d t h.fderiv.differentiableAt⟩
  have hFq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F q) (F' q t) t ∧ HasDerivAt (F' q) (F'' q t) t :=
    hF q t (hcoord t ▸ henergy (hsmall (hchord t ht)))
  have hrem (x : Phase) : F x 1 - F x 0 - F' x 0 = B.relative (x + d) x := by
    simp [F, F', StationaryEnergy.relative]
  have hremq : F q 1 - F q 0 - F' q 0 = B.relative p q := by rw [hrem, hqd]
  obtain ⟨t, ht, hqrem⟩ := remainder_eq_half
    (fun t ht => (hFq t ht).1) (fun t ht => (hFq t ht).2)
  rw [hremq] at hqrem
  have hdiag (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |F'' q t - 2 * normAmp w ^ 2| ≤ normAmp w ^ 2 := by
    have hb := hH (chord t) 0 (hlarge (hsmall (hchord t ht))) h0 w w hw hw
    rw [coordinates_zero, sub_zero, G.hessian_at_zero w hw] at hb
    have hn : ‖coordinates 2 (chord t)‖ ≤ 1 / C :=
      (coordinates_norm_le_xNorm (hchord t ht).1).trans
        ((hchord t ht).2.le.trans (hrR.trans (min_le_right _ _)))
    have hcoeff : C * ‖coordinates 2 (chord t)‖ ≤ 1 := by
      simpa only [mul_comm] using (le_div_iff₀ hC).mp hn
    have hW : 0 ≤ normAmp w := Real.sqrt_nonneg _
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hW) hW
    have hprod' : C * ‖coordinates 2 (chord t)‖ * normAmp w * normAmp w ≤ normAmp w ^ 2 :=
      hprod.trans_eq (by ring)
    simpa only [hcoord, F'', d] using (hb.trans hprod')
  have hdq := abs_le.mp (hdiag t (Ioo_subset_Icc_self ht))
  have hlow : normAmp w ^ 2 / 2 ≤ B.relative p q := by linarith only [hqrem, hdq.1]
  have hhigh : B.relative p q ≤ 2 * normAmp w ^ 2 := by
    linarith only [hqrem, hdq.2, sq_nonneg (normAmp w)]
  refine ⟨hlow, hhigh, ?_⟩
  intro a ha
  let b := coordinates 2 a
  change |fderiv ℝ B.e p b - fderiv ℝ B.e q b - fderiv ℝ (fderiv ℝ B.e) q b (p - q)| ≤
    C * ‖b‖ * normAmp w ^ 2
  apply abs_derivative_le_of_sub_bound
    (relative_translate_hasDerivAt (b := b) (henergy (hsmall hu)) (henergy (hsmall hv)))
  have hnear : ∀ᶠ h : ℝ in 𝓝 0, |h| * xNorm 2 a < r := by
    have hc : Continuous (fun h : ℝ => |h| * xNorm 2 a) := continuous_abs.mul continuous_const
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hnear] with h hh
  let x := q + h • b
  have hshift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : inBall R (chord t + h • a) := by
    have hs := x_smul h ha
    refine ⟨x_add (hchord t ht).1 hs, (xNorm_add_le (hchord t ht).1 hs).trans_lt ?_⟩
    rw [xNorm_smul h ha]
    have hsum := add_lt_add (hchord t ht).2 hh
    change xNorm 2 (chord t) + |h| * xNorm 2 a < R
    linarith only [hsum, show r = R / 2 from rfl]
  have hcoordShift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      coordinates 2 (chord t + h • a) = x + t • d := by
    change coordinates 2 (chord t + h • a) = q + h • coordinates 2 a + t • d
    rw [coordinates_add (hchord t ht).1 (x_smul h ha), hcoord, coordinates_smul h ha]
    abel
  have hFx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F x) (F' x t) t ∧ HasDerivAt (F' x) (F'' x t) t :=
    hF x t (hcoordShift t ht ▸ henergy (hshift t ht))
  obtain ⟨s, hs, hsrem⟩ := remainder_eq_half
    (f := fun t => F x t - F q t) (f' := fun t => F' x t - F' q t)
    (f'' := fun t => F'' x t - F'' q t)
    (fun t ht => (hFx t ht).1.sub (hFq t ht).1)
    (fun t ht => (hFx t ht).2.sub (hFq t ht).2)
  have hxqd : x + d = p + h • b := by
    change q + h • b + d = p + h • b
    rw [add_right_comm, hqd]
  have hdiff :
      B.relative (p + h • b) (q + h • b) - B.relative p q = (F'' x s - F'' q s) / 2 := by
    rw [← hxqd, ← hrem x, ← hremq]
    linarith only [hsrem]
  have hsi := Ioo_subset_Icc_self hs
  have hvar := hH (chord s + h • a) (chord s) (hlarge (hshift s hsi))
    (hlarge (hsmall (hchord s hsi))) w w hw hw
  rw [hcoordShift s hsi, hcoord] at hvar
  have hsub : x + s • d - (q + s • d) = h • b := by
    change q + h • b + s • d - (q + s • d) = h • b
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs] at hvar
  have hvar' : |F'' x s - F'' q s| ≤ (C * ‖b‖ * normAmp w ^ 2) * |h| :=
    hvar.trans_eq (by ring)
  simp only [zero_smul, add_zero]
  rw [hdiff, abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact (div_le_self (abs_nonneg _) one_le_two).trans hvar'

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
