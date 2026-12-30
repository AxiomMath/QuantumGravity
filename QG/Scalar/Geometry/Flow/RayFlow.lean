import QG.Scalar.Geometry.Flow.HistoryRay
import QG.Scalar.Geometry.Flow.AffineFamily

/-! Propagation of initially controlled rays through the Einstein flow. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem ray_size_bound {x : ℝ → Amp} {w : Amp} {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ : 0 < δ) (hsize : xNorm 6 (x 0) ≤ δ)
    (hx : ∀ h, |h| ≤ ρ₀ → SmoothEnergy (x h))
    (hd : HasDerivAt (fun h => coordinates 6 (x h)) (coordinates 6 w) 0) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∀ h, |h| ≤ ρ → xNorm 6 (x h) ≤ 2 * δ := by
  have hzero : |(0 : ℝ)| ≤ ρ₀ := by simpa only [abs_zero] using hρ₀.le
  have hstart : phaseXTwo (coordinates 6 (x 0)) < 2 * δ := by
    unfold phaseXTwo
    rw [← xNorm_sq (hx 0 hzero 6), Real.sqrt_sq (xNorm_nonneg _ _)]
    linarith
  have hc : ContinuousAt (fun h => phaseXTwo (coordinates 6 (x h))) 0 :=
    phaseXTwo_continuous.continuousAt.comp' hd.continuousAt
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), phaseXTwo (coordinates 6 (x h)) < 2 * δ :=
    hc.eventually_mem (Iio_mem_nhds hstart)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp he
  let ρ := min ρ₀ (ε / 2)
  refine ⟨ρ, lt_min hρ₀ (half_pos hε), min_le_left _ _, fun h hh => ?_⟩
  have hdε : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero]
    exact (hh.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have h := hnear hdε
  unfold phaseXTwo at h
  rw [← xNorm_sq (hx _ (hh.trans (min_le_left _ _)) 6), Real.sqrt_sq (xNorm_nonneg _ _)] at h
  exact h.le

private theorem flow_quotient_limit {ρ C T : ℝ} {u : ℝ → ℝ → Amp} {M : ℕ → ℝ}
    (hρ : 0 < ρ) (hC : 0 < C)
    (hs : ∀ h, |h| ≤ ρ → ∀ t, |t| ≤ T → SmoothEnergy (u h t))
    (hM : ∀ h, |h| ≤ ρ → ∀ t, |t| ≤ T → ∀ m, xNorm m (u h t) ≤ M m)
    (hw : ∀ a b, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ → ∀ t, |t| ≤ T →
      normAmp (variationQuotient a (u a t) (u 0 t) - variationQuotient b (u b t) (u 0 t)) ≤
        C * (Real.sqrt |a| + Real.sqrt |b|)) :
    ∃ v : ℝ → Amp, (∀ t ∈ Icc (-T) T, SmoothEnergy (v t)) ∧ ∀ m, TendstoUniformlyOn
      (fun h t => coordinates m (variationQuotient h (u h t) (u 0 t)))
      (coordinates m ∘ v) (𝓝[≠] 0) (Icc (-T) T) := by
  have hz : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
  refine strong_quotient_limit (S := Icc (-T) T)
    (q := fun h t => variationQuotient h (u h t) (u 0 t)) hρ hC ?_ ?_ ?_
  · intro h _ hh t ht m
    exact variationQuotient_X h (hs h hh t (abs_le.mpr ht) m) (hs 0 hz t (abs_le.mpr ht) m)
  · intro a b ha ha' hb hb' t ht
    exact hw a b (abs_pos.mp ha) ha' (abs_pos.mp hb) hb' t (abs_le.mpr ht)
  · intro m
    let D := 2 * |M m| + 1
    refine ⟨D, by dsimp only [D]; positivity, ?_⟩
    intro h _ hh t ht
    have ht' := abs_le.mpr ht
    have hu := hs h hh t ht' m
    have h₀ := hs 0 hz t ht' m
    rw [variationQuotient, xNorm_smul _ (x_sub hu h₀), abs_inv, div_eq_mul_inv, mul_comm D]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
    calc
      _ ≤ xNorm m (u h t) + xNorm m (u 0 t) := xNorm_sub_le_add hu h₀
      _ ≤ M m + M m := add_le_add (hM h hh t ht' m) (hM 0 hz t ht' m)
      _ ≤ D := by dsimp only [D]; linarith [le_abs_self (M m)]

variable {c : Constants} (F : EinsteinFlow c)

/-- At a sufficiently small common size, the actual flow transports the ray's
weak control and has a uniform all-order limit of its difference quotients. -/
theorem ray_flow :
    ∃ d > 0, d ≤ F.size ∧ ∀ {δ : ℝ} {x : ℝ → Amp} {w : Amp},
      δ ∈ Ioc 0 d → RayDerivative c x w → xNorm 6 (x 0) ≤ δ →
      let T := F.time / δ
      let u := fun h => F.flow (x h)
      ∃ ρ > 0, (∀ h : ℝ, |h| ≤ ρ → solves F.radius F.gradient.grad (x h) (u h) T) ∧
        (∀ t, |t| ≤ T → ControlledRay (fun h => u h t)) ∧
        ∃ v : ℝ → Amp, (∀ t ∈ Icc (-T) T, SmoothEnergy (v t)) ∧ ∀ m, TendstoUniformlyOn
          (fun h t => coordinates m (variationQuotient h (u h t) (u 0 t)))
          (coordinates m ∘ v) (𝓝[≠] 0) (Icc (-T) T) := by
  obtain ⟨r, hr, hrF, hcurve⟩ := HamiltonianBranch.curve_quotient.{0} F.toHamiltonianBranch
  have hgrow : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := min F.size (r / (4 * F.growth))
  have hd : 0 < d := lt_min F.sizes.1 (div_pos hr (mul_pos (by norm_num) hgrow))
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  intro δ x w hδ hx hsize
  obtain ⟨ρ₀, hρ₀, L₀, hL₀, N, hinput, hLip₀, hCauchy₀⟩ := hx.control
  obtain ⟨ρ, hρ, hρle, hsmall⟩ := ray_size_bound hρ₀ hδ.1 hsize
    (fun h hh => (hinput h hh).1) (hx.strong 6)
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨mul_pos (by norm_num) hδ.1, mul_le_mul_of_nonneg_left (hδ.2.trans (min_le_left ..)) (by norm_num)⟩
  have hcap : F.growth * (2 * δ) < r := by
    have hδr : δ ≤ r / (4 * F.growth) := hδ.2.trans (min_le_right ..)
    have hprod := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hgrow)).mp hδr
    linarith
  let T := F.time / δ
  let u (h : ℝ) := F.flow (x h)
  have hT : 0 < T := div_pos F.sizes.2.1 hδ.1
  have hTbig : T ≤ 4 * F.time / (2 * δ) := by
    have he : 4 * F.time / (2 * δ) = 2 * T := by dsimp only [T]; field_simp; ring
    rw [he]
    linarith
  have hxS (h : ℝ) (hh : |h| ≤ ρ) : SmoothEnergy (x h) := (hinput h (hh.trans hρle)).1
  have hsol (h : ℝ) (hh : |h| ≤ ρ) : solves r F.gradient.grad (x h) (u h) T := by
    obtain ⟨h₀, hs⟩ := F.solves_of_growth_bound (hxS h hh) (hsmall h hh) hδ₂ hcap
    exact ⟨h₀, fun t ht => hs t (abs_le.mp ((abs_le.mpr ht).trans hTbig))⟩
  obtain ⟨M, hM⟩ := F.uniform (2 * δ) hδ₂ N
  have hbounded (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) (m : ℕ) :
      xNorm m (u h t) ≤ M m :=
    hM (x h) (hxS h hh) (hsmall h hh) (hinput h (hh.trans hρle)).2 t (ht.trans hTbig) m
  let L := max L₀ (max (M 3) (M 8))
  have hL₀L : L₀ ≤ L := le_max_left _ _
  have hL : 0 ≤ L := hL₀.trans hL₀L
  have hM₃ : M 3 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hM₈ : M 8 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hLip (h : ℝ) (hh : |h| ≤ ρ) : normAmp (x h - x 0) ≤ L * |h| :=
    (hLip₀ h (hh.trans hρle)).trans (mul_le_mul_of_nonneg_right hL₀L (abs_nonneg _))
  have hCauchy (a b : ℝ) (ha : a ≠ 0) (hρa : |a| ≤ ρ) (hb : b ≠ 0) (hρb : |b| ≤ ρ) :
      normAmp (variationQuotient a (x a) (x 0) - variationQuotient b (x b) (x 0)) ≤
        L * (Real.sqrt |a| + Real.sqrt |b|) :=
    (hCauchy₀ a b ha (hρa.trans hρle) hb (hρb.trans hρle)).trans
      (mul_le_mul_of_nonneg_right hL₀L (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  obtain ⟨C, hC, hweak⟩ := hcurve (ι := Unit) (S := univ)
    (x := fun h _ => x h) (u := fun h _ => u h) hT.le hρ hL
    (fun _ _ => hxS) (fun _ _ => hLip) (fun _ _ => hCauchy) (fun _ _ => hsol) (by
      intro i hi h hh t ht m hm
      refine (hbounded h hh t ht m).trans ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hM₃
      · exact hM₈)
  have hweak' (a b : ℝ) (ha : a ≠ 0) (hρa : |a| ≤ ρ) (hb : b ≠ 0) (hρb : |b| ≤ ρ)
      (t : ℝ) (ht : |t| ≤ T) :
      normAmp (variationQuotient a (u a t) (u 0 t) - variationQuotient b (u b t) (u 0 t)) ≤
        C * (Real.sqrt |a| + Real.sqrt |b|) :=
    hweak () (mem_univ ()) a b ha hρa hb hρb t ht
  have hS (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) : SmoothEnergy (u h t) :=
    ((hsol h hh).2 t (abs_le.mp ht)).2.1
  refine ⟨ρ, hρ, ?_, ?_, flow_quotient_limit hρ hC hS hbounded hweak'⟩
  · intro h hh
    obtain ⟨h₀, hs⟩ := hsol h hh
    exact ⟨h₀, fun t ht => ⟨⟨(hs t ht).1.1, (hs t ht).1.2.trans_le hrF⟩, (hs t ht).2⟩⟩
  · obtain ⟨K, hK, hstable⟩ := F.stable
    have hz : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
    let D := 2 * L * Real.exp (K * L * T)
    have hLD (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) :
        normAmp (u h t - u 0 t) ≤ D * |h| := by
      calc
        _ ≤ 2 * normAmp (x h - x 0) * Real.exp (K * L * |t|) :=
          hstable hrF (hsol h hh) (hsol 0 hz)
            (fun s hs => (hbounded 0 hz s hs 3).trans hM₃) t ht
        _ ≤ 2 * (L * |h|) * Real.exp (K * L * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hLip h hh) zero_le_two)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le hL)))
            (Real.exp_pos _).le (by positivity)
        _ = D * |h| := by dsimp only [D]; ring
    intro t ht
    let A := max D C
    refine ⟨ρ, hρ, A, hC.le.trans (le_max_right _ _), M, ?_, ?_, ?_⟩
    · exact fun h hh => ⟨hS h hh t ht, hbounded h hh t ht⟩
    · exact fun h hh => (hLD h hh t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · intro a b ha hρa hb hρb
      exact (hweak' a b ha hρa hb hρb t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end QG.Scalar.Geometry.EinsteinFlow
