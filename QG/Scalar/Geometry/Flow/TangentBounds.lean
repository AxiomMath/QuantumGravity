import QG.Scalar.Geometry.Flow.AffineFamily
import QG.Scalar.Geometry.Flow.CurveLimit
import QG.Scalar.Geometry.Flow.FamilyContinuity
import QG.Scalar.Geometry.Flow.StrongVariation
import QG.Scalar.Geometry.Flow.TangentMap

/-! Joint continuity of the directional tangent on uniformly bounded families. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3000000

variable {c : Constants}

/-- The directional tangent is jointly continuous in the family parameter
and time in every weighted phase norm on a common signed interval. -/
theorem tangent_continuous (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {P : Type} [TopologicalSpace P] {S : Set P} {x w : P → Amp}
        {L : ℕ → ℝ} {δ : ℝ},
        δ ∈ Ioc 0 d →
        (∀ p ∈ S, SmoothEnergy (x p) ∧ SmoothEnergy (w p) ∧ xNorm 6 (x p) ≤ δ) →
        (∀ p ∈ S, ∀ m, xNorm m (x p) ≤ L m ∧ xNorm m (w p) ≤ L m) →
        ContinuousOn (coordinates 2 ∘ x) S → ContinuousOn (coordinates 2 ∘ w) S →
        ∀ m, ContinuousOn (fun p : P × ℝ => coordinates m (F.tangent (x p.1) (w p.1) p.2))
          (S ×ˢ Icc (-(F.time / δ)) (F.time / δ)) := by
  obtain ⟨r, hr, hrF, hcurve⟩ := F.toHamiltonianBranch.curve_limit
  have hgrow : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := min F.size (r / (4 * F.growth))
  have hd : 0 < d := lt_min F.sizes.1 (div_pos hr (mul_pos (by norm_num) hgrow))
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  intro P _ S x w L δ hδ hs hL hx hw
  let T := F.time / δ
  let J := S ×ˢ Icc (-T) T
  let K (m : ℕ) := max 0 (L m)
  let ρ := δ / (1 + K 6)
  let z (h : ℝ) (p : P) := x p + h • w p
  let u (h : ℝ) (p : P) := F.flow (z h p)
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨mul_pos zero_lt_two hδ.1, mul_le_mul_of_nonneg_left (hδ.2.trans (min_le_left ..)) zero_le_two⟩
  have hsmall : F.growth * (2 * δ) < r := by
    have hcap : δ ≤ r / (4 * F.growth) := hδ.2.trans (min_le_right ..)
    have hprod := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hgrow)).mp hcap
    linarith
  have hT : 0 ≤ T := (div_pos F.sizes.2.1 hδ.1).le
  have htime : T ≤ 4 * F.time / (2 * δ) := by
    have he : 4 * F.time / (2 * δ) = 2 * T := by
      dsimp only [T]
      field_simp [hδ.1.ne']
      ring
    rw [he, two_mul]
    exact le_add_of_nonneg_right hT
  have hK (m : ℕ) : 0 ≤ K m := le_max_left _ _
  have hden : 0 < 1 + K 6 := add_pos_of_pos_of_nonneg zero_lt_one (hK 6)
  have hρ : 0 < ρ := div_pos hδ.1 hden
  have hzero : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
  have hρK : ρ * K 6 ≤ δ := by
    calc
      _ ≤ ρ * (1 + K 6) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
      _ = δ := div_mul_cancel₀ _ hden.ne'
  have hz0 (p : P) : z 0 p = x p := by simp only [z, zero_smul, add_zero]
  have hzS (p : P) (hp : p ∈ S) (h : ℝ) : SmoothEnergy (z h p) :=
    fun m => x_add ((hs p hp).1 m) (x_smul h ((hs p hp).2.1 m))
  have hzNorm (p : P) (hp : p ∈ S) (h : ℝ) (m : ℕ) :
      xNorm m (z h p) ≤ xNorm m (x p) + |h| * xNorm m (w p) := by
    calc
      _ ≤ xNorm m (x p) + xNorm m (h • w p) :=
        xNorm_add_le ((hs p hp).1 m) (x_smul h ((hs p hp).2.1 m))
      _ = _ := by rw [xNorm_smul _ ((hs p hp).2.1 m)]
  have hzSize (p : P) (hp : p ∈ S) (h : ℝ) (hh : |h| ≤ ρ) : xNorm 6 (z h p) ≤ 2 * δ := by
    have hdirection : |h| * xNorm 6 (w p) ≤ δ :=
      (mul_le_mul hh ((hL p hp 6).2.trans (le_max_right _ _)) (xNorm_nonneg _ _) hρ.le).trans hρK
    exact (hzNorm p hp h 6).trans ((add_le_add (hs p hp).2.2 hdirection).trans_eq (two_mul δ).symm)
  let L₀ (m : ℕ) := K m + ρ * K m
  have hzBounds (p : P) (hp : p ∈ S) (h : ℝ) (hh : |h| ≤ ρ) (m : ℕ) : xNorm m (z h p) ≤ L₀ m :=
    (hzNorm p hp h m).trans (add_le_add ((hL p hp m).1.trans (le_max_right _ _))
      (mul_le_mul hh ((hL p hp m).2.trans (le_max_right _ _)) (xNorm_nonneg _ _) hρ.le))
  obtain ⟨M, hM⟩ := F.uniform (2 * δ) hδ₂ L₀
  have hsol (p : P) (hp : p ∈ S) (h : ℝ) (hh : |h| ≤ ρ) : solves r F.gradient.grad (z h p) (u h p) T := by
    obtain ⟨hi, hsol⟩ := F.solves_of_growth_bound (hzS p hp h) (hzSize p hp h hh) hδ₂ hsmall
    exact ⟨hi, fun t ht => hsol t (Icc_subset_Icc (neg_le_neg htime) htime ht)⟩
  have hflow (p : P) (hp : p ∈ S) (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) (m : ℕ) :
      xNorm m (u h p t) ≤ M m :=
    hM (z h p) (hzS p hp h) (hzSize p hp h hh) (hzBounds p hp h hh) t (ht.trans htime) m
  have hinit (p : P) (h : ℝ) (hh : h ≠ 0) : variationQuotient h (z h p) (z 0 p) = w p := by
    rw [hz0]
    change variationQuotient h (x p + h • w p) (x p) = _
    rw [variationQuotient, add_sub_cancel_left, inv_smul_smul₀ hh]
  have hdata (p : P) (hp : p ∈ S) (h : ℝ) : normAmp (z h p - z 0 p) ≤ K 2 * |h| := by
    rw [hz0, show z h p - x p = h • w p from add_sub_cancel_left (x p) (h • w p)]
    obtain ⟨hwA, hwN⟩ := amplitude_norm_of_order ((hs p hp).2.1 2)
    change normAmp ((h : ℂ) • w p) ≤ _
    rw [← ampLp_norm (amplitude_smul _ hwA), ampLp_smul _ hwA, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm hwA, mul_comm (K 2)]
    exact mul_le_mul_of_nonneg_left (hwN.trans ((hL p hp 2).2.trans (le_max_right _ _))) (abs_nonneg _)
  obtain ⟨v, hv, hlim⟩ := hcurve (ι := P) (x := z) (u := u) (L := K 2) hT hρ (hK 2)
    (fun p hp h _ => hzS p hp h) (fun p hp h _ => hdata p hp h)
    (fun p _ a b ha _ hb _ => by
      rw [hinit p a ha, hinit p b hb, sub_self, normAmp_zero]
      exact mul_nonneg (hK 2) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hsol hflow
  have hder (p : P × ℝ) (hp : p ∈ J) (m : ℕ) :
      HasDerivAt (fun h : ℝ => coordinates m (F.flow (x p.1 + h • w p.1) p.2))
        (coordinates m (v p)) 0 := by
    apply quotient_derivative (u := fun h => u h p.1 p.2) _ ((hlim m).tendsto_at hp)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with h hh
    have hh' : |h| < ρ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
    exact ((hsol p.1 hp.1 h hh'.le).2 p.2 hp.2).2.1 m
  have hzCont (a : ℝ) : ContinuousOn (coordinates 2 ∘ z a) S := by
    apply (hx.add (hw.const_smul a)).congr
    intro p hp
    change coordinates 2 (x p + a • w p) = coordinates 2 (x p) + a • coordinates 2 (w p)
    rw [coordinates_add ((hs p hp).1 2) (x_smul a ((hs p hp).2.1 2)),
      coordinates_smul a ((hs p hp).2.1 2)]
  have hcont (a : ℝ) (ha : |a| ≤ ρ) (m : ℕ) :
      ContinuousOn (fun p : P × ℝ => coordinates m (u a p.1 p.2)) J :=
    F.toHamiltonianBranch.family_continuous hrF (fun p hp => hzS p hp a) (hzCont a)
      (fun p hp => hsol p hp a ha) (fun p hp => hflow p hp a ha) m
  intro m
  have hvCont : ContinuousOn (coordinates m ∘ v) J := by
    apply (hlim m).continuousOn
    apply Eventually.frequently
    filter_upwards [small_step hρ] with h hh
    apply (((hcont h hh m).sub (hcont 0 hzero m)).const_smul h⁻¹).congr
    intro p hp
    have hu := ((hsol p.1 hp.1 h hh).2 p.2 hp.2).2.1 m
    have h₀ := ((hsol p.1 hp.1 0 hzero).2 p.2 hp.2).2.1 m
    change coordinates m (variationQuotient h (u h p.1 p.2) (u 0 p.1 p.2)) =
      h⁻¹ • (coordinates m (u h p.1 p.2) - coordinates m (u 0 p.1 p.2))
    rw [variationQuotient, coordinates_smul _ (x_sub hu h₀), coordinates_sub hu h₀]
  refine hvCont.congr fun p hp => ?_
  obtain ⟨htan, hae⟩ := F.tangent_spec (hv p hp) (hder p hp)
  exact SmallBranch.coordinates_congr (htan m) (hv p hp m) hae

end QG.Scalar.Geometry.EinsteinFlow
