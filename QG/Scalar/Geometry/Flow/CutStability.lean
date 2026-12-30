import QG.Scalar.Geometry.Flow.ForcedRelative
import QG.Scalar.Geometry.Dirichlet.StrongBranch

/-! Uniform physical L² comparison of the frequency-truncated trajectories. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

/-- Two-sided Grönwall bound for a nonnegative error with a constant additive
source. Shifting by the source permits a single exponential bound. -/
theorem gronwall_with_error_two_sided {f f' : ℝ → ℝ} {C E T : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hpos : ∀ t ∈ Icc (-T) T, 0 ≤ f t)
    (hD : ∀ t ∈ Icc (-T) T, HasDerivAt f (f' t) t)
    (hB : ∀ t ∈ Icc (-T) T, |f' t| ≤ C * f t + E)
    {t : ℝ} (ht : |t| ≤ T) : f t ≤ (f 0 + E) * Real.exp ((1 + C) * |t|) := by
  let σ : ℝ := if 0 ≤ t then 1 else -1
  have hs : |σ| = 1 := by
    dsimp only [σ]
    split <;> norm_num
  have hst : σ * |t| = t := by
    dsimp only [σ]
    split
    next h => rw [one_mul, abs_of_nonneg h]
    next h => rw [neg_one_mul, abs_of_nonpos (le_of_not_ge h), neg_neg]
  have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : σ * x ∈ Icc (-T) T := by
    apply abs_le.mp
    rw [abs_mul, hs, one_mul, abs_of_nonneg hx.1]
    exact hx.2
  let g (x : ℝ) := f (σ * x) + E
  let g' (x : ℝ) := f' (σ * x) * σ
  have hgn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : 0 ≤ g x := add_nonneg (hpos _ (hmem x hx)) hE
  have hg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : HasDerivAt g (g' x) x := by
    simpa only [g, g', Function.comp_apply, mul_one] using!
      ((hD (σ * x) (hmem x hx)).comp x ((hasDerivAt_id' x).const_mul σ)).add_const E
  have hgb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) : ‖g' x‖ ≤ (1 + C) * ‖g x‖ := by
    rw [show g' x = f' (σ * x) * σ from rfl, Real.norm_eq_abs, abs_mul, hs, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (hgn x hx)]
    exact (hB _ (hmem x hx)).trans (by
      change C * f (σ * x) + E ≤ (1 + C) * (f (σ * x) + E)
      nlinarith only [mul_nonneg hC hE, hpos _ (hmem x hx)])
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, (abs_nonneg t).trans ht⟩
  have hg0 : ‖g 0‖ = f 0 + E := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn 0 h0T)]
    change f (σ * 0) + E = f 0 + E
    rw [mul_zero]
  have htab : |t| ∈ Icc (0 : ℝ) T := ⟨abs_nonneg t, ht⟩
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hg0.le
    (fun x hx => by simpa only [add_zero] using hgb x (Ico_subset_Icc_self hx)) |t| htab
  rw [Real.norm_eq_abs, abs_of_nonneg (hgn _ htab), gronwallBound_ε0, sub_zero] at hGr
  change f (σ * |t|) + E ≤ _ at hGr
  rw [hst] at hGr
  exact (le_add_of_nonneg_right hE).trans hGr

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

private theorem cut_relative_bound :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0,
      ∀ {s T M : ℝ} {n m : ℕ} {y z : Amp} {u v : ℝ → Amp}, s ≤ r →
        solves s (fun a => energyCutoff n (G.grad a)) y u T →
        solves s (fun a => energyCutoff m (G.grad a)) z v T →
        (∀ t, |t| ≤ T → ‖coordinates 2 (vectorField (energyCutoff m (G.grad (v t))))‖ ≤ M) →
        ∀ t, |t| ≤ T →
          let f (τ : ℝ) := B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ))
          normAmp (u t - v t) ^ 2 / 2 ≤ f t ∧ f t ≤ 2 * normAmp (u t - v t) ^ 2 ∧
            HasDerivAt f (deriv f t) t ∧
            |deriv f t| ≤ 2 * K * max 0 M * f t + 2 * (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) := by
  obtain ⟨rE, hrE, hrEG, K, hK, hrel⟩ := G.relative_bounds
  obtain ⟨rG, L, hrG, _, hL, hsmall, hgrad, _⟩ := gradient_estimates G
  let r := min rE rG
  have hrG' : r ≤ G.radius := (min_le_left _ _).trans hrEG
  refine ⟨r, lt_min hrE hrG, hrG', K, hK, ?_⟩
  intro s T M n m y z u v hs hu hv hM t ht
  have ht' := abs_le.mp ht
  have huS := (hu.2 t ht').1
  have hvS := (hv.2 t ht').1
  have hbound {w : Amp} (hw : inBall s w) : xNorm 2 (G.grad w) ≤ 1 / 2 := by
    have hw' : inBall rG w := ⟨hw.1, hw.2.trans_le (hs.trans (min_le_right _ _))⟩
    have hLn : 0 ≤ L := zero_le_one.trans (B.bound_ge_one.trans hL)
    calc
      _ ≤ |B.E w| + xNorm 2 (G.grad w) := le_add_of_nonneg_left (abs_nonneg _)
      _ ≤ L * xNorm 2 w := hgrad w hw'
      _ ≤ L * rG := mul_le_mul_of_nonneg_left hw'.2.le hLn
      _ ≤ 1 / 2 := hsmall
  have htail (j : ℕ) {w : Amp} (hw : inBall s w) :
      normAmp (vectorField (energyCutoff j (G.grad w)) - vectorField (G.grad w)) ≤
        ((j : ℝ) + 1)⁻¹ := by
    calc
      _ ≤ 2 * ((j : ℝ) + 1)⁻¹ * xNorm 2 (G.grad w) :=
        (cutoff_velocity_error j (G.grad_X w)).2
      _ ≤ 2 * ((j : ℝ) + 1)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (hbound hw) (by positivity)
      _ = _ := by ring
  have huE : inBall rE (u t) := ⟨huS.1, huS.2.trans_le (hs.trans (min_le_left _ _))⟩
  have hvE : inBall rE (v t) := ⟨hvS.1, hvS.2.trans_le (hs.trans (min_le_left _ _))⟩
  have huG : inBall G.radius (u t) := ⟨huE.1, huE.2.trans_le hrEG⟩
  have hvG : inBall G.radius (v t) := ⟨hvE.1, hvE.2.trans_le hrEG⟩
  let g := G.grad (u t)
  let h := G.grad (v t)
  let a := vectorField (energyCutoff n g)
  let b := vectorField (energyCutoff m h)
  have hg : X 2 g := G.grad_X _
  have hh : X 2 h := G.grad_X _
  have ha : X 2 a := ((hu.2 t ht').2.2 2).1
  have hb : X 2 b := ((hv.2 t ht').2.2 2).1
  let f (τ : ℝ) := B.relative (coordinates 2 (u τ)) (coordinates 2 (v τ))
  have hspan := hrel (u t) (v t) huE hvE
  have hd := G.forced_relative_hasDerivAt huG hvG ha hb
    (solves_coordinates_hasDerivAt hu 2 t ht') (solves_coordinates_hasDerivAt hv 2 t ht')
  have hd' := hd.deriv
  refine ⟨hspan.1, hspan.2.1, hd'.symm ▸ hd, ?_⟩
  change |deriv f t| ≤ _
  rw [hd']
  have hspeed : ‖coordinates 2 b‖ ≤ max 0 M := (hM t ht).trans (le_max_right _ _)
  have hrem := hspan.2.2 b hb
  have hstep : normAmp (u t - v t) ^ 2 ≤ 2 * f t := by
    have hlow : normAmp (u t - v t) ^ 2 / 2 ≤ f t := hspan.1
    linarith only [hlow]
  have hrem' : K * ‖coordinates 2 b‖ * normAmp (u t - v t) ^ 2 ≤ 2 * K * max 0 M * f t := by
    calc
      _ ≤ K * max 0 M * normAmp (u t - v t) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hspeed hK.le) (sq_nonneg _)
      _ ≤ K * max 0 M * (2 * f t) :=
        mul_le_mul_of_nonneg_left hstep (mul_nonneg hK.le (le_max_left _ _))
      _ = _ := by ring
  have hg' : normAmp g ≤ 1 / 2 := (amplitude_norm_of_X hg).2.trans (hbound huS)
  have hh' : normAmp h ≤ 1 / 2 := (amplitude_norm_of_X hh).2.trans (hbound hvS)
  have hdiff : normAmp (g - h) ≤ 1 :=
    (normAmp_sub_le_add (amplitude_norm_of_X hg).1 (amplitude_norm_of_X hh).1).trans
      (by linarith only [hg', hh'])
  have hev : normAmp (a - vectorField g) + normAmp (b - vectorField h) ≤
      ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := add_le_add (htail n huS) (htail m hvS)
  have hdiff_nonneg : 0 ≤ normAmp (g - h) := Real.sqrt_nonneg _
  have hpair : |(pairAmp (g - h) (a - b)).re| ≤ ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ :=
    (forced_velocity_pair_bound hg hh (amplitude_norm_of_X ha).1 (amplitude_norm_of_X hb).1).trans
      ((mul_le_mul_of_nonneg_left hev hdiff_nonneg).trans
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hdiff (show 0 ≤ ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ by positivity)))
  change |_ + 2 * (pairAmp (g - h) (a - b)).re| ≤ _
  refine (abs_add_le _ _).trans (add_le_add (hrem.trans hrem') ?_)
  rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hpair zero_le_two

/-- Cutoff trajectories with a uniform bound on their order-two speed
are uniformly Cauchy in physical L² on their common time interval. -/
theorem cut_cauchy :
    ∃ r > 0, r ≤ G.radius ∧ ∀ {s T M : ℝ} {y : Amp} {u : ℕ → ℝ → Amp},
      s ≤ r → X 2 y →
      (∀ n, solves s (fun z => energyCutoff n (G.grad z)) (energyCutoff n y) (u n) T) →
      (∀ n t, |t| ≤ T → ‖coordinates 2 (vectorField (energyCutoff n (G.grad (u n t))))‖ ≤ M) →
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ t, |t| ≤ T →
        normAmp (u n t - u m t) ≤ ε := by
  obtain ⟨r, hr, hrG, K, hK, hrel⟩ := G.cut_relative_bound
  refine ⟨r, hr, hrG, ?_⟩
  intro s T M y u hs hy hu hM ε hε
  let C := 2 * K * max 0 M
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg zero_le_two hK.le) (le_max_left _ _)
  let D := Real.exp ((1 + C) * max 0 T)
  have hD : 0 < D := Real.exp_pos _
  let δ := min 1 (ε ^ 2 / (24 * D))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (pow_pos hε _) (mul_pos (by norm_num) hD))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : 24 * δ * D ≤ ε ^ 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 24) hD)).mp
      (min_le_right 1 (ε ^ 2 / (24 * D)))
    change δ * (24 * D) ≤ ε ^ 2 at h
    linarith only [h]
  let q (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hq (n : ℕ) : 0 ≤ q n := by dsimp only [q]; positivity
  have hqLim : Tendsto q atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hcut : L2Limit atTop (fun n => energyCutoff n y) y :=
    L2Limit_of_coordinates hy (Eventually.of_forall fun n => energyCutoff_smooth hy n 2)
      (coordinates_cutoff_tendsto hy)
  have hinit : ∀ᶠ n : ℕ in atTop, normAmp (energyCutoff n y - y) < δ :=
    hcut.2.2.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hinit.and (hqLim.eventually (gt_mem_nhds hδ)))
  refine ⟨N, ?_⟩
  intro n hn m hm t ht
  let f (τ : ℝ) := B.relative (coordinates 2 (u n τ)) (coordinates 2 (u m τ))
  let E := 2 * (q n + q m)
  have hE : 0 ≤ E := mul_nonneg zero_le_two (add_nonneg (hq n) (hq m))
  have hF (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :=
    hrel hs (hu n) (hu m) (hM m) τ (abs_le.mpr hτ)
  have hpos (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : 0 ≤ f τ :=
    (div_nonneg (sq_nonneg _) zero_le_two).trans (hF τ hτ).1
  have hDif (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : HasDerivAt f (deriv f τ) τ := (hF τ hτ).2.2.1
  have hBd (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : |deriv f τ| ≤ C * f τ + E := (hF τ hτ).2.2.2
  have hGr := gronwall_with_error_two_sided hC hE hpos hDif hBd ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hi : normAmp (u n 0 - u m 0) ≤ 2 * δ := by
    have he := (hu n).1.sub (hu m).1
    have hc : normAmp (u n 0 - u m 0) = normAmp (energyCutoff n y - energyCutoff m y) := by
      simp only [normAmp, realFrame_pair_congr he he]
    have hsplit : energyCutoff n y - energyCutoff m y =
        (energyCutoff n y - y) - (energyCutoff m y - y) := by abel
    rw [hc, hsplit]
    have hyn := (amplitude_norm_of_X (energyCutoff_smooth hy n 2)).1
    have hym := (amplitude_norm_of_X (energyCutoff_smooth hy m 2)).1
    have hyA := (amplitude_norm_of_X hy).1
    exact (normAmp_sub_le_add (amplitude_sub hyn hyA) (amplitude_sub hym hyA)).trans
      (by linarith only [(hN n hn).1, (hN m hm).1])
  have hf0 : f 0 ≤ 8 * δ := by
    have hn : 0 ≤ normAmp (u n 0 - u m 0) := Real.sqrt_nonneg _
    have hi' := pow_le_pow_left₀ hn hi 2
    have hδsq : δ * δ ≤ δ := mul_le_of_le_one_left hδ.le hδ1
    exact (hF 0 h0).2.1.trans (by nlinarith only [hi', hδsq])
  have hE' : E ≤ 4 * δ := by
    change 2 * (q n + q m) ≤ 4 * δ
    linarith only [(hN n hn).2, (hN m hm).2]
  have hExp : Real.exp ((1 + C) * |t|) ≤ D := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _)) (add_nonneg zero_le_one hC))
  have hf : f t ≤ 12 * δ * D := hGr.trans
    (mul_le_mul (by linarith only [hf0, hE']) hExp (Real.exp_pos _).le (by positivity))
  have hlow : normAmp (u n t - u m t) ^ 2 / 2 ≤ f t := (hF t (abs_le.mp ht)).1
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) hε.le
    (by linarith only [hlow, hf, hδD])

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
