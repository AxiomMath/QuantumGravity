import QG.Scalar.Geometry.Dirichlet.VariationEnergy
import QG.Scalar.Geometry.Flow.CutStability

/-! Physical L² estimates and uniqueness for forced variations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The physical variation norm is controlled by its initial norm and
the forcing bound, independently of the size of the skew velocity. -/
theorem variation_estimate :
    ∃ r > 0, r ≤ G.radius ∧ ∀ T M : ℝ, 0 ≤ T → 0 ≤ M → ∃ C > 0,
      ∀ y v a b h : ℝ → Amp,
        (∀ t, |t| ≤ T → inBall r (y t) ∧ X 2 (v t) ∧ X 2 (a t) ∧ X 2 (b t) ∧ X 2 (h t) ∧
          HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (a t)) t ∧
          HasDerivAt (coordinates 2 ∘ v) (coordinates 2 (b t)) t ∧ ‖coordinates 2 (a t)‖ ≤ M ∧
          (pairAmp (G.linearization (y t) (v t)) (b t)).re =
            (pairAmp (G.linearization (y t) (v t)) (h t)).re) →
        ∀ R ≥ 0, (∀ t, |t| ≤ T → normAmp (h t) ≤ R) →
          ∀ t, |t| ≤ T → normAmp (v t) ≤ C * (normAmp (v 0) + R) := by
  obtain ⟨rD, hrD, hrDG, K, hK, hD⟩ := G.variation_energy_growth
  obtain ⟨rE, hrE, _, hE⟩ := G.hessian_coercive
  let r := min rD rE
  refine ⟨r, lt_min hrD hrE, (min_le_left _ _).trans hrDG, ?_⟩
  intro T M hT hM
  let L := K * M + 4
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hK.le hM) (by norm_num)
  let F := Real.exp ((1 + L) * T)
  have hF : 0 < F := Real.exp_pos _
  let C := Real.sqrt (4 * F)
  have hC : 0 < C := Real.sqrt_pos.mpr (mul_pos (by norm_num) hF)
  refine ⟨C, hC, ?_⟩
  intro y v a b h hpath R hR hforce t ht
  let E (s : ℝ) := B.variationEnergy (y s) (v s)
  have hcmp (s : ℝ) (hs : s ∈ Icc (-T) T) :
      normAmp (v s) ^ 2 ≤ E s ∧ E s ≤ 3 * normAmp (v s) ^ 2 := by
    obtain ⟨hy, hv, _⟩ := hpath s (abs_le.mpr hs)
    exact hE (y s) ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩ (v s) hv
  have hpos (s : ℝ) (hs : s ∈ Icc (-T) T) : 0 ≤ E s :=
    (sq_nonneg _).trans (hcmp s hs).1
  have hder (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt E (deriv E s) s ∧ |deriv E s| ≤ L * E s + 4 * R ^ 2 := by
    have hs' := abs_le.mpr hs
    obtain ⟨hy, hv, ha, hb, hh, hY, hV, hA, hp⟩ := hpath s hs'
    have hyD : inBall rD (y s) := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    obtain ⟨d, hd, hdb⟩ := hD hyD hv ha hb hh hY hV hp
    have he : deriv E s = d := hd.deriv
    refine ⟨he.symm ▸ hd, ?_⟩
    rw [he]
    have hYoung : 8 * R * normAmp (v s) ≤ 4 * normAmp (v s) ^ 2 + 4 * R ^ 2 := by
      nlinarith only [sq_nonneg (normAmp (v s) - R)]
    refine hdb.trans ?_
    calc
      _ ≤ K * M * normAmp (v s) ^ 2 + 8 * R * normAmp (v s) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hK.le) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hforce s hs') (by norm_num)) (Real.sqrt_nonneg _))
      _ ≤ L * normAmp (v s) ^ 2 + 4 * R ^ 2 := by dsimp only [L]; linarith only [hYoung]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hcmp s hs).1 hL) le_rfl
  have hGr := gronwall_with_error_two_sided hL (mul_nonneg (by norm_num) (sq_nonneg R)) hpos
    (fun s hs => (hder s hs).1) (fun s hs => (hder s hs).2) ht
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hN0 : 0 ≤ normAmp (v 0) := Real.sqrt_nonneg _
  have hinit : E 0 + 4 * R ^ 2 ≤ 4 * (normAmp (v 0) + R) ^ 2 := by
    nlinarith only [(hcmp 0 h0).2, mul_nonneg hN0 hR, sq_nonneg (normAmp (v 0))]
  have hExp : Real.exp ((1 + L) * |t|) ≤ F := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht (add_nonneg zero_le_one hL))
  have hBound : normAmp (v t) ^ 2 ≤ (C * (normAmp (v 0) + R)) ^ 2 := by
    calc
      _ ≤ E t := (hcmp t (abs_le.mp ht)).1
      _ ≤ _ := hGr
      _ ≤ (4 * (normAmp (v 0) + R) ^ 2) * F :=
        mul_le_mul hinit hExp (Real.exp_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by rw [mul_pow, show C ^ 2 = 4 * F from Real.sq_sqrt (by positivity)]; ring
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg hC.le (add_nonneg hN0 hR)) hBound


/-- A forced variation for the untruncated Hamiltonian multiplier,
specified in the order-two phase coordinates. -/
def FullVariation (r T M : ℝ) (y v a h : ℝ → Amp) : Prop :=
  let b (t : ℝ) := vectorField (G.linearization (y t) (v t)) + h t
  ∀ t, |t| ≤ T → inBall r (y t) ∧ X 2 (v t) ∧ X 2 (a t) ∧ X 2 (b t) ∧ X 2 (h t) ∧
    HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (a t)) t ∧
    HasDerivAt (coordinates 2 ∘ v) (coordinates 2 (b t)) t ∧ ‖coordinates 2 (a t)‖ ≤ M

/-- For the full Hamiltonian multiplier the cancellation required by the
physical estimate follows from its skewness. -/
theorem variation_estimate_full :
    ∃ r > 0, r ≤ G.radius ∧ ∀ T M : ℝ, 0 ≤ T → 0 ≤ M → ∃ C > 0,
      ∀ y v a h : ℝ → Amp, G.FullVariation r T M y v a h →
        ∀ R ≥ 0, (∀ t, |t| ≤ T → normAmp (h t) ≤ R) →
          ∀ t, |t| ≤ T → normAmp (v t) ≤ C * (normAmp (v 0) + R) := by
  obtain ⟨r, hr, hrG, hest⟩ := G.variation_estimate
  refine ⟨r, hr, hrG, ?_⟩
  intro T M hT hM
  obtain ⟨C, hC, hbound⟩ := hest T M hT hM
  refine ⟨C, hC, ?_⟩
  intro y v a h hv R hR hforce t ht
  let b (s : ℝ) := vectorField (G.linearization (y s) (v s)) + h s
  refine hbound y v a b h (fun s hs => ?_) R hR hforce t ht
  obtain ⟨hy, hvX, ha, hb, hh, hY, hV, hA⟩ := hv s hs
  refine ⟨hy, hvX, ha, hb, hh, hY, hV, hA, ?_⟩
  let S := G.linearization (y s) (v s)
  have hS : X 2 S := G.linearization_X _ _
  have hJ : X 2 (vectorField S) := by
    change X 2 (vectorField S + h s) at hb
    simpa only [add_sub_cancel_right] using x_sub hb hh
  have hz : (pairAmp S (vectorField S)).re = 0 := by
    linarith only [vectorField_pair_skew S S]
  change (pairAmp S (vectorField S + h s)).re = (pairAmp S (h s)).re
  rw [pair_add_right (amplitude_norm_of_X hJ).1 (amplitude_norm_of_X hh).1
    (amplitude_norm_of_X hS).1, Complex.add_re, hz, zero_add]

/-- The same physical estimate holds for every frequency cutoff with a
radius and constants independent of the cutoff. -/
theorem variation_estimate_cut :
    ∃ r > 0, r ≤ G.radius ∧ ∀ T M : ℝ, 0 ≤ T → 0 ≤ M → ∃ C > 0,
      ∀ (N : ℕ) (y v a h : ℝ → Amp),
        (∀ t, |t| ≤ T → inBall r (y t) ∧ X 2 (v t) ∧ X 2 (a t) ∧ X 2 (h t) ∧
          HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (a t)) t ∧
          HasDerivAt (coordinates 2 ∘ v)
            (coordinates 2 (vectorField (energyCutoff N (G.linearization (y t) (v t))) + h t)) t ∧
          ‖coordinates 2 (a t)‖ ≤ M) →
        ∀ R ≥ 0, (∀ t, |t| ≤ T → normAmp (h t) ≤ R) →
          ∀ t, |t| ≤ T → normAmp (v t) ≤ C * (normAmp (v 0) + R) := by
  obtain ⟨r, hr, hrG, hest⟩ := G.variation_estimate
  refine ⟨r, hr, hrG, ?_⟩
  intro T M hT hM
  obtain ⟨C, hC, hbound⟩ := hest T M hT hM
  refine ⟨C, hC, ?_⟩
  intro N y v a h hpath R hR hforce t ht
  let b (s : ℝ) := vectorField (energyCutoff N (G.linearization (y s) (v s))) + h s
  refine hbound y v a b h (fun s hs => ?_) R hR hforce t ht
  obtain ⟨hy, hv, ha, hh, hY, hV, hA⟩ := hpath s hs
  let S := G.linearization (y s) (v s)
  have hS := G.linearization_X (y s) (v s)
  have hJ := cutJ_X N hS
  refine ⟨hy, hv, ha, x_add hJ hh, hh, hY, hV, hA, ?_⟩
  change (pairAmp S (vectorField (energyCutoff N S) + h s)).re = (pairAmp S (h s)).re
  rw [pair_add_right (amplitude_norm_of_X hJ).1 (amplitude_norm_of_X hh).1
    (amplitude_norm_of_X hS).1, Complex.add_re, pairAmp_cutJ_self, zero_add]

private theorem ae_of_coordinates_eq {u v : Amp} (hu : X 2 u) (hv : X 2 v)
    (h : coordinates 2 u = coordinates 2 v) : u =ᵐ[volume] v := by
  have hx := x_sub hu hv
  have hb := xNorm_le_coordinates hx
  rw [coordinates_sub hu hv, h, sub_self, norm_zero, mul_zero] at hb
  have hn := ((amplitude_norm_of_X hx).2.trans hb).antisymm (Real.sqrt_nonneg _)
  exact (norm_eq_zero_ae (amplitude_norm_of_X hx).1 hn).mono fun k hk => sub_eq_zero.mp hk

/-- Subtraction commutes with the represented linearization in the
physical almost-everywhere quotient. -/
theorem linearization_sub_ae {y u v : Amp} (hy : inBall G.radius y) (hu : X 2 u) (hv : X 2 v) :
    G.linearization y (u - v) =ᵐ[volume] G.linearization y u - G.linearization y v := by
  apply ae_of_coordinates_eq (G.linearization_X _ _) (x_sub (G.linearization_X _ _) (G.linearization_X _ _))
  rw [coordinates_sub (G.linearization_X _ _) (G.linearization_X _ _),
    G.coordinates_linearization hy (u - v), G.coordinates_linearization hy u,
    G.coordinates_linearization hy v, coordinates_sub hu hv, map_sub]

/-- Two variations along the same base path with the same forcing and
initial physical amplitude agree at every date in the closed interval. -/
theorem variation_unique_full :
    ∃ r > 0, r ≤ G.radius ∧
      ∀ {T M : ℝ}, 0 ≤ T → 0 ≤ M → ∀ {y v w a h : ℝ → Amp},
        G.FullVariation r T M y v a h → G.FullVariation r T M y w a h →
        v 0 =ᵐ[volume] w 0 → ∀ t, |t| ≤ T → v t =ᵐ[volume] w t := by
  obtain ⟨r, hr, hrG, hest⟩ := G.variation_estimate
  refine ⟨r, hr, hrG, ?_⟩
  intro T M hT hM y v w a h hv hw h0 t ht
  by_cases hT0 : T = 0
  · have ht0 : t = 0 := abs_eq_zero.mp ((ht.trans_eq hT0).antisymm (abs_nonneg _))
    simpa only [ht0] using h0
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  let d (s : ℝ) := v s - w s
  let bV (s : ℝ) := vectorField (G.linearization (y s) (v s)) + h s
  let bW (s : ℝ) := vectorField (G.linearization (y s) (w s)) + h s
  let b (s : ℝ) := bV s - bW s
  have hinit : normAmp (d 0) = 0 := by
    have he : d 0 =ᵐ[volume] (0 : Amp) := by
      filter_upwards [h0] with k hk
      simp only [d, Pi.sub_apply, hk, sub_self, Pi.zero_apply]
    rw [normAmp, realFrame_pair_congr he he, ← normAmp, normAmp_zero]
  have hin : ∀ s ∈ Ioo (-T) T, v s =ᵐ[volume] w s := by
    intro s hs
    have hsT : |s| < T := abs_lt.mpr hs
    let U := (|s| + T) / 2
    have hU : 0 ≤ U := by dsimp only [U]; linarith only [abs_nonneg s, hT]
    have hUT : U < T := by dsimp only [U]; linarith only [hsT]
    have hsU : |s| ≤ U := by dsimp only [U]; linarith only [hsT]
    obtain ⟨C, _, hbound⟩ := hest U M hU hM
    have hest' := hbound y d a b (fun _ => 0) (fun τ hτ => ?_) 0 le_rfl
      (fun _ _ => normAmp_zero.le) s hsU
    · rw [hinit, add_zero, mul_zero] at hest'
      have hn := hest'.antisymm (Real.sqrt_nonneg _)
      have hS := hsT.le
      have hx := x_sub (hv s hS).2.1 (hw s hS).2.1
      exact (norm_eq_zero_ae (amplitude_norm_of_X hx).1 hn).mono fun k hk => sub_eq_zero.mp hk
    · have hτT : |τ| < T := hτ.trans_lt hUT
      obtain ⟨hy, hvX, ha, hbV, _, hY, hdV, hA⟩ := hv τ hτT.le
      obtain ⟨_, hwX, _, hbW, _, _, hdW, _⟩ := hw τ hτT.le
      have hdX := x_sub hvX hwX
      have hbX := x_sub hbV hbW
      have hnear : (coordinates 2 ∘ d) =ᶠ[𝓝 τ] (coordinates 2 ∘ v - coordinates 2 ∘ w) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hτT)] with q hq
        have hqT := (abs_lt.mpr hq).le
        exact coordinates_sub (hv q hqT).2.1 (hw q hqT).2.1
      have hd : HasDerivAt (coordinates 2 ∘ d) (coordinates 2 (b τ)) τ := by
        have hdiff := (hdV.sub hdW).congr_of_eventuallyEq hnear
        exact (coordinates_sub hbV hbW).symm ▸ hdiff
      let S := G.linearization (y τ) (d τ)
      have hyG : inBall G.radius (y τ) := ⟨hy.1, hy.2.trans_le hrG⟩
      have hlin := G.linearization_sub_ae hyG hvX hwX
      have hvec : b τ =ᵐ[volume] vectorField S := by
        filter_upwards [hlin] with k hk
        funext i
        have hk' := congrFun hk i
        change bV τ k i - bW τ k i = vectorField S k i
        simp only [bV, bW, Pi.add_apply, vectorField, S, d]
        rw [hk']
        simp only [Pi.sub_apply]
        ring
      have hz : (pairAmp S (vectorField S)).re = 0 := by linarith only [vectorField_pair_skew S S]
      have hZ : (pairAmp S (0 : Amp)).re = 0 := by simp [pairAmp]
      refine ⟨hy, hdX, ha, hbX, x_zero _, hY, hd, hA, ?_⟩
      change (pairAmp S (b τ)).re = (pairAmp S (0 : Amp)).re
      rw [realFrame_pair_congr EventuallyEq.rfl hvec, hz, hZ]
  have heq : EqOn (coordinates 2 ∘ v) (coordinates 2 ∘ w) (Ioo (-T) T) := by
    intro s hs
    have hS := (abs_lt.mpr hs).le
    exact SmallBranch.coordinates_congr (hv s hS).2.1 (hw s hS).2.1 (hin s hs)
  have hvC : ContinuousOn (coordinates 2 ∘ v) (Icc (-T) T) := by
    intro s hs
    exact ((hv s (abs_le.mpr hs)).2.2.2.2.2.2.1).continuousAt.continuousWithinAt
  have hwC : ContinuousOn (coordinates 2 ∘ w) (Icc (-T) T) := by
    intro s hs
    exact ((hw s (abs_le.mpr hs)).2.2.2.2.2.2.1).continuousAt.continuousWithinAt
  have hclosure : Icc (-T) T ⊆ closure (Ioo (-T) T) := by
    rw [closure_Ioo (by linarith only [hTp] : -T ≠ T)]
  exact ae_of_coordinates_eq (hv t ht).2.1 (hw t ht).2.1
    (heq.of_subset_closure hvC hwC Ioo_subset_Icc_self hclosure (abs_le.mp ht))

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
