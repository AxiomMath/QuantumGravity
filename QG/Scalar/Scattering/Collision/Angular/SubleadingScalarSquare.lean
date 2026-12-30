import QG.Scalar.Scattering.Collision.Angular.SubleadingPhase

/-! The two actual scalar rows give the prescribed imaginary coefficient
after the subtraction of the measured forward phase. The estimate is
uniform on each compact set of transfers away from the two poles. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- A common positive margin at both endpoint poles. -/
theorem subleading_compact_margin {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) :
    ∃ δ > (0 : ℝ), ∀ r ∈ K, δ ≤ r*(1-r) := by
  by_cases h : K.Nonempty
  · have hc : Continuous (fun r : ℝ => r*(1-r)) := by fun_prop
    obtain ⟨r,hr,hmin⟩ := hK.exists_isMinOn h hc.continuousOn
    exact ⟨_,mul_pos (hk hr).1 (sub_pos.mpr (hk hr).2),fun _ hs => hmin hs⟩
  · exact ⟨1,one_pos,fun r hr => (h ⟨r,hr⟩).elim⟩

theorem subleading_tendsto_pow_eight :
    Tendsto (fun t : ℝ => t^8) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.pow 8
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact pow_pos (show 0 < t from ht) 8

/-- An estimate on the eighth-power parametrization holds on a full
right neighbourhood of zero. -/
theorem subleading_of_pow_eight {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P (t^8)) : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), P ξ := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [Real.sqrt_zero] using h
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.mpr (show 0 < t from ht)
  filter_upwards [eventually_mem_nhdsWithin, hs.eventually (hs.eventually (hs.eventually h))]
    with ξ hξ hx
  have hξ' : (0 : ℝ) ≤ ξ := le_of_lt hξ
  rwa [show (8 : ℕ) = 2*2*2 by decide, pow_mul, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hξ'] at hx

private theorem replacement_price (C D E : ℝ) :
    Tendsto (fun t : ℝ => C*t*(16*Real.pi + (3*D+3*E)*(1+|Real.log t|)^6))
      (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (ht.const_mul (C*(16*Real.pi))).add
    ((subleading_log_price 6).const_mul (C*(3*D+3*E)))
  rw [mul_zero,mul_zero,add_zero] at h
  exact h.congr fun t => by ring

private theorem replacement_pair_bound {C t D E u v w z x y : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hu : 8*Real.pi*u ≤ D) (hv : 8*Real.pi*v ≤ E)
    (hw : 8*Real.pi*w ≤ D) (hz : 8*Real.pi*z ≤ E)
    (hx : |x| ≤ C*t*(1+u+v+w)) (hy : |y| ≤ C*t*(1+w+z+v)) :
    |8*Real.pi*(x+y)| ≤ C*t*(16*Real.pi + (3*D+3*E)) := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 8*Real.pi)]
  calc
    _ ≤ 8*Real.pi*(C*t*(1+u+v+w) + C*t*(1+w+z+v)) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy)) (by positivity)
    _ = C*t*(8*Real.pi*((1+u+v+w)+(1+w+z+v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hu,hv,hw,hz]) (by positivity)

set_option maxHeartbeats 900000 in
private theorem replacement_both (c : Constants) (A : CollisionData) {K : Set ℝ}
    (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a b : Angle, subleadingAngle a b ∈ K →
      let ξ := t^8
      let H (u l : Angle) := subleadingRow c A ξ (subleadingAngle u l)
      let F (u l : Angle) := subleadingRegularized ξ (subleadingAngle u l)
      |8*Real.pi*(∫ l, H a l*H b l ∂phaseTwo) - 8*Real.pi*(∫ l, F a l*F b l ∂phaseTwo) -
        4*(commonPhase c A ξ - Real.log ((1+ξ)/ξ))*subleadingBorn (subleadingAngle a b)| < ε := by
  obtain ⟨δ,hδ,hm⟩ := subleading_compact_margin hK hk
  obtain ⟨C,hC,hrep⟩ := subleadingReplacement hδ
  obtain ⟨D,_,hrow⟩ := subleadingRow_angular_integrable c A
  obtain ⟨E,_,hpole⟩ := subleadingRow_l1
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hrep, hrow, hpole,
    subleadingRow_interior c A, (replacement_price C D E).eventually (gt_mem_nhds hε)]
    with t ht hrep hrow hpole haway hsmall
  intro a b hab ξ H F
  have hξ : 0 < ξ := pow_pos ht.1 8
  have hd := hm _ hab
  have hd' : δ ≤ subleadingAngle b a * (1-subleadingAngle b a) := by
    rw [subleadingAngle_comm b]; exact hd
  have hH (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hd : t^2 ≤ r*(1-r)) :
      |subleadingRow c A ξ r - subleadingBorn r| ≤ 2*t :=
    (haway r hr hd).trans (by linarith [ht.1])
  have hF (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hd : t^2 ≤ r*(1-r)) :
      |subleadingRegularized ξ r - subleadingBorn r| ≤ 2*t := subleadingRow_approx ht.1 ht.2 hr hd
  have hi (u : Angle) := subleadingRegularized_row_integrable hξ u
  have h₁ := hrep a b hd (subleadingRow c A ξ) (subleadingRegularized ξ) (subleadingRow c A ξ)
    (fun r hr h => ⟨hH r hr h,hF r hr h,hH r hr h⟩) (hrow a).1 (hi a) (hrow b).1
  have h₂ := hrep b a hd' (subleadingRow c A ξ) (subleadingRegularized ξ) (subleadingRegularized ξ)
    (fun r hr h => ⟨hH r hr h,hF r hr h,hF r hr h⟩) (hrow b).1 (hi b) (hi a)
  rw [subleadingAngle_comm b a] at h₂
  have he := subleading_phase_distribute c A hξ a b
  dsimp only at he
  rw [he]
  have hh := replacement_pair_bound hC ht.1 (hrow a).2 (hpole a) (hrow b).2 (hpole b) h₁ h₂
  rw [← mul_assoc 3 D, ← mul_assoc 3 E, ← add_mul] at hh
  exact hh.trans_lt hsmall

/-- The exact measured phase cancels the endpoint logarithms of the
scalar square, uniformly on the compact sets of `Subleading`. -/
theorem subleadingScalarSquare_uniform (c : Constants) (A : CollisionData)
    (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∀ a b : Angle, subleadingAngle a b ∈ K →
      let r := subleadingAngle a b
      let H (u l : Angle) := subleadingRow c A ξ (subleadingAngle u l)
      |8*Real.pi*(∫ l, H a l*H b l ∂phaseTwo) - 4*commonPhase c A ξ*subleadingBorn r -
        subleadingScalarSquare r| < ε := by
  apply subleading_of_pow_eight
  filter_upwards [replacement_both c A hK hk (half_pos hε),
    subleading_tendsto_pow_eight.eventually
      (subleadingRegularized_uniform K hK hk _ (half_pos hε))] with t h₁ h₂
  let ξ := t^8
  intro a b hab r H
  let F (u l : Angle) := subleadingRegularized ξ (subleadingAngle u l)
  let p := subleadingBorn r
  let L := Real.log ((1+ξ)/ξ)
  have hs : |8*Real.pi*(∫ l, F a l*F b l ∂phaseTwo) - 4*L*p - subleadingScalarSquare r| < ε/2 :=
    h₂ a b hab
  have ht : |8*Real.pi*(∫ l, H a l*H b l ∂phaseTwo) - 8*Real.pi*(∫ l, F a l*F b l ∂phaseTwo) -
      4*(commonPhase c A ξ - L)*p| < ε/2 := h₁ a b hab
  change |8*Real.pi*(∫ l, H a l*H b l ∂phaseTwo) - 4*commonPhase c A ξ*p -
    subleadingScalarSquare r| < ε
  rw [abs_lt] at ht hs ⊢
  constructor <;> linarith only [ht.1,ht.2,hs.1,hs.2]

end QG.Scalar.Scattering
