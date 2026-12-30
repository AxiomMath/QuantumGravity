import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLists
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! The cavity trace budget on the actual main and low window of the canonical stationary mesh. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open private candidates lowOscillator from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLists

variable {s : IdleLaw.Setting} {d : Mesh s}

private theorem spacing_mul_mass (hR : 0 < s.2.1) (hL : 0 < length₂ s) :
    s.2.1 * spacing s = 2 * Real.pi / length₂ s := by
  unfold spacing
  field_simp

/-- Counting the actual distinct bins gives a uniform linear bound in
the squared logarithmic time. In the low range, rounding collisions
can only decrease the count. -/
theorem stationaryList_card_le (D : Allocation d) (hR : 0 < s.2.1) (hL : 1 ≤ length₂ s)
    {K H : ℝ} (hK : (d.list.card : ℝ) ≤ K) (hH : d.high ≤ H) (m : ℕ) :
    ((D.I m).card : ℝ) ≤ (K * (H / (2 * Real.pi) + 1) + 2) * length₂ s := by
  have hLp := zero_lt_one.trans_le hL
  have hπ : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hd := d.allowed.2.1.trans d.allowed.2.2.1
  have hH₀ := hd.le.trans hH
  have hK₀ := (Nat.cast_nonneg _).trans hK
  have hsub : D.I m ⊆ candidates d m := by
    intro i hi
    have h := (stationaryList_spec d hR hLp m i).mpr ((D.bands m i).mp hi)
    exact (Finset.mem_filter.mp h).1
  have hcard : ((D.I m).card : ℝ) ≤ ((candidates d m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hcard.trans ?_
  by_cases hm : main d m
  · rw [candidates, ite_eq_left hm]
    change ((d.list ×ˢ Finset.range (⌊d.high / (s.2.1 * spacing s)⌋₊ + 1)).card : ℝ) ≤ _
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, spacing_mul_mass hR hLp]
    have hf : (⌊d.high / (2 * Real.pi / length₂ s)⌋₊ : ℝ) ≤ H / (2 * Real.pi) * length₂ s := by
      calc
        _ ≤ d.high / (2 * Real.pi / length₂ s) := Nat.floor_le (by positivity)
        _ = d.high / (2 * Real.pi) * length₂ s := by rw [div_div_eq_mul_div]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hH (by positivity)) hLp.le
    have hmul : (d.list.card : ℝ) * ((⌊d.high / (2 * Real.pi / length₂ s)⌋₊ : ℝ) + 1) ≤
        K * ((H / (2 * Real.pi) + 1) * length₂ s) := by
      apply mul_le_mul hK _ (by positivity) hK₀
      linarith
    calc
      _ ≤ K * ((H / (2 * Real.pi) + 1) * length₂ s) := hmul
      _ ≤ _ := by linarith only [show 0 ≤ 2 * length₂ s by positivity]
  · rw [candidates, ite_eq_right hm]
    have hi := Nat.cast_le (α := ℝ).mpr (Finset.card_image_le
      (s := Finset.range (⌊(0.2 : ℝ) * length₂ s / (2 * Real.pi)⌋₊ + 1))
      (f := lowOscillator (s := s) m))
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hi
    have hf : (⌊(0.2 : ℝ) * length₂ s / (2 * Real.pi)⌋₊ : ℝ) ≤ length₂ s := by
      refine (Nat.floor_le (by positivity)).trans ?_
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hLp.le (show 0 ≤ 2 * Real.pi - 1 by linarith)]
    exact hi.trans (by nlinarith [mul_nonneg (show 0 ≤ K * (H / (2 * Real.pi) + 1) by positivity) hLp.le])

/-- Main and low lists both have a positive uniform lower bound on the
scaled oscillator frequencies when the design's lower band data are fixed. -/
theorem stationaryList_scaledFrequency_ge (D : Allocation d) (hR : 0 < s.2.1)
    (hL : 10 * Real.pi ≤ length₂ s) {a x₀ : ℝ}
    (ha' : a ≤ d.low) (hx : 0 < x₀) (hx' : x₀ ≤ d.x₀) {m : ℕ} :
    ∀ i ∈ D.I m, min (x₀ * a) (1 / 20) ≤ IdleLaw.mass s m * IdleLaw.mass s i.2 := by
  intro i hi
  obtain ⟨hi₀, hlisted⟩ := (D.bands m i).mp hi
  have hLp : 0 < length₂ s := (by positivity : 0 < 10 * Real.pi).trans_le hL
  have hspace : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  by_cases hm : main d m
  · rw [ite_eq_left hm] at hlisted
    have h₁ : x₀ * s.2.1 ≤ IdleLaw.mass s m :=
      (mul_le_mul_of_nonneg_right hx' hR.le).trans hm.1
    have h₂ : a ≤ s.2.1 * IdleLaw.mass s i.2 := ha'.trans hlisted.2.1
    have h := mul_le_mul_of_nonneg_left h₂ hx.le
    rw [← mul_assoc] at h
    exact (min_le_left _ _).trans (h.trans
      (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (Nat.cast_nonneg _) hspace.le)))
  · rw [ite_eq_right hm] at hlisted
    obtain ⟨hlow, _, n, hn, hround⟩ := hlisted
    let E := IdleLaw.mass s m
    let y := (n : ℝ) * 2 * Real.pi / length₂ s
    let z := E * spacing s
    have hE : 0 < E := (mul_pos (zero_lt_one.trans d.allowed.2.2.2.2.2.2.1)
      (Real.sqrt_pos.mpr hLp)).trans hlow.1
    have hz : 0 < z := mul_pos hE hspace
    have hz1 : z ≤ Real.pi / length₂ s := by
      have hE' : E ≤ s.2.1 / 2 := hlow.2.le.trans (by
        simpa only [div_eq_mul_inv, one_mul, mul_comm] using
          mul_le_mul_of_nonneg_right d.allowed.2.2.2.1.2.le hR.le)
      calc
        z ≤ s.2.1 / 2 * spacing s := mul_le_mul_of_nonneg_right hE' hspace.le
        _ = Real.pi / length₂ s := by rw [div_mul_eq_mul_div, spacing_mul_mass hR hLp]; ring
    have hz2 : z ≤ 1 / 10 := hz1.trans ((div_le_iff₀ hLp).mpr (by linarith))
    have hrounding := QG.Scalar.Records.nearest (y / z) (div_nonneg
      ((show (0 : ℝ) ≤ 0.1 by norm_num).trans hn.1) hz.le)
    change Driven.nearest (y / z) = i.2 at hround
    rw [hround, abs_le] at hrounding
    have h₁ : y / z - 1 / 2 ≤ (i.2 : ℝ) := by linarith [hrounding.1]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hz.le
    rw [sub_mul, div_mul_cancel₀ _ hz.ne'] at h₂
    have hfinal : (1 : ℝ) / 20 ≤ (i.2 : ℝ) * z := by linarith [hn.1]
    refine (min_le_right _ _).trans ?_
    simpa only [z, E, IdleLaw.mass, mul_left_comm] using hfinal


private def floorBase (ρ δ : ℝ) : ℝ := (1 - Real.exp (-(ρ * δ)))⁻¹

private theorem floorBase_one_le {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 ≤ floorBase ρ δ := by
  have hp : 0 < 1 - Real.exp (-(ρ * δ)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hρ hδ)))
  exact (one_le_inv₀ hp).mpr (by linarith [Real.exp_pos (-(ρ * δ))])

private def traceCoefficient (ρ δ K : ℝ) : ℝ :=
  K * (Real.log 2 + Real.log (floorBase ρ δ)) + 2

private def traceMargin (ρ δ K : ℝ) : ℝ := Real.sqrt (20 * traceCoefficient ρ δ K / ρ) + 2

private theorem traceCoefficient_pos {ρ δ K : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hK : 0 ≤ K) :
    0 < traceCoefficient ρ δ K := by
  unfold traceCoefficient
  linarith [mul_nonneg hK (add_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
    (Real.log_nonneg (floorBase_one_le hρ hδ)))]

private theorem cavityTraceBudget_le {F : Barrier} (g : Gates F d) {m : ℕ}
    {ρ δ K : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hK : 0 ≤ K) (hrate : ρ ≤ d.rate)
    (hL : 3 ≤ length₂ s) (hmargin : traceMargin ρ δ K ≤ d.C)
    (hE : d.C * Real.sqrt (length₂ s) ≤ IdleLaw.mass s m)
    (hN : ((g.slots.I m).card : ℝ) ≤ K * length₂ s) :
    cavityTraceBudget g m ρ δ ≤ Real.exp (-length₂ s / d.C) := by
  let E := IdleLaw.mass s m
  let L := length₂ s
  let N := (g.slots.I m).card
  let B := floorBase ρ δ
  let A := traceCoefficient ρ δ K
  have hc : 1 < d.C := d.allowed.2.2.2.2.2.2.1
  have hLp : 0 < L := by linarith
  have hA : 0 < A := traceCoefficient_pos hρ hδ hK
  have hC : Real.sqrt (20 * A / ρ) ≤ d.C := by
    change Real.sqrt (20 * A / ρ) + 2 ≤ d.C at hmargin
    linarith
  have hB : 1 ≤ B := floorBase_one_le hρ hδ
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hlogB := Real.log_nonneg hB
  have hlog2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hC₂ : 20 * A / ρ ≤ d.C ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_lt_one.trans hc).le).mpr hC
    simpa only [Real.sq_sqrt (show 0 ≤ 20 * A / ρ by positivity)] using h
  have hE₂ : d.C ^ 2 * L ≤ E ^ 2 := by
    have h₀ : 0 ≤ d.C * Real.sqrt L := by positivity
    have h := (sq_le_sq₀ h₀ (h₀.trans hE)).mpr hE
    simpa only [mul_pow, Real.sq_sqrt hLp.le] using h
  have hscale : A * L ≤ ρ * E ^ 2 / 20 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mpr
    rw [show A * L * 20 = (20 * A / ρ * L) * ρ by field_simp]
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hC₂ hLp.le).trans hE₂) hρ.le
  have hz : 2 * L ≤ A * L := by
    apply mul_le_mul_of_nonneg_right _ hLp.le
    unfold A traceCoefficient
    linarith [mul_nonneg hK (add_nonneg hlog2 hlogB)]
  have hcommon : ρ * E ^ 2 / 20 ≤ d.rate * E ^ 2 / 20 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrate (sq_nonneg _)) (by norm_num)
  have hwindow : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ Real.exp (-2 * L) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hz.trans (hscale.trans hcommon), mul_nonneg (hρ.le.trans hrate) (sq_nonneg E)]
  have hdebit : Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ N ≤ Real.exp (-2 * L) := by
    have he : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [he, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hN hlog2
    have hexpand : A * L = K * L * (Real.log 2 + Real.log B) + 2 * L := by
      unfold A traceCoefficient B
      ring
    nlinarith [hscale.trans hcommon, mul_nonneg (mul_nonneg hK hLp.le) hlogB]
  have hfloor : Real.exp (-(d.rate - ρ / 10) * E ^ 2) * B ^ N ≤ Real.exp (-2 * L) := by
    rw [← Real.exp_log hB₀, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hN hlogB
    have hexpand : A * L = K * L * (Real.log 2 + Real.log B) + 2 * L := by
      unfold A traceCoefficient B
      ring
    have hr : ρ / 20 ≤ d.rate - ρ / 10 := by linarith
    have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg E)
    nlinarith [mul_nonneg (mul_nonneg hK hLp.le) hlog2]
  change 2 * Real.exp (-(d.rate * E ^ 2 / 4)) +
      Real.exp (-(d.rate * E ^ 2 / 20)) * (2 : ℝ) ^ N +
      Real.exp (-(d.rate - ρ / 10) * E ^ 2) * B ^ N ≤ _
  calc
    _ ≤ 4 * Real.exp (-2 * L) := by linarith
    _ ≤ Real.exp (-L) := by
      calc
        _ ≤ Real.exp L * Real.exp (-2 * L) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp L]) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      apply (le_div_iff₀ (zero_lt_one.trans hc)).mpr
      nlinarith [mul_nonneg (show 0 ≤ d.C - 1 by linarith) hLp.le])

private theorem traceLaw_mono {F : Barrier} (g : Gates F d) {m : ℕ} {a b : ℝ}
    (h : traceLaw g m a) (hab : a ≤ b) : traceLaw g m b :=
  h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hab (by norm_num)))

/-- The tolerance in `Opening.trace` holds on every main and low level,
for every mixer with the original mesh. The lower rate, low bin edge,
main fraction, upper bin edge and line count are fixed design bounds.
The choice of the low-regime margin precedes the mass cutoff. -/
theorem stationaryTrace_uniform_largeMass (ρ a x₀ H K : ℝ) (hρ : 0 < ρ) (ha : 0 < a)
    (hx : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, ∃ M₀ : ℝ,
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        C₀ ≤ d.C → d.C ≤ Cmax → ∀ {F : Barrier} (g : Gates F d) (m : ℕ),
        main d m ∨ lowRange d m → traceLaw g m (Real.exp (-length₂ s / d.C)) := by
  let δ : ℝ := min (x₀ * a) (1 / 20)
  let N₀ := K * (H / (2 * Real.pi) + 1) + 2
  have hδ : 0 < δ := lt_min (mul_pos hx ha) (by norm_num)
  have hN₀ : 0 ≤ N₀ := by positivity
  refine ⟨traceMargin ρ δ N₀, fun Cmax => ?_⟩
  have hlog := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (Cmax / x₀ + 1)).and
    (eventually_ge_atTop (10 * Real.pi : ℝ))
  have hev := (Real.tendsto_log_atTop.eventually hlog).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun {s} hM d hrate hlo hxlo hhi hcard hC₀ hCmax {F} g m hr => ?_⟩
  obtain ⟨⟨hlarge, ht⟩, hR₁⟩ := hM₀ s.2.1 hM
  let t := Real.log s.2.1
  have hR := zero_lt_one.trans_le hR₁
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht₀ : 0 < t := by linarith
  have hL : 10 * Real.pi ≤ length₂ s := by
    change 10 * Real.pi ≤ t ^ 2
    nlinarith [mul_nonneg ht₀.le (show 0 ≤ t - 1 by linarith)]
  have hL₃ : 3 ≤ length₂ s := by linarith
  have hgrid : 0 < spacing s := div_pos (by positivity) (mul_pos hR (by linarith))
  have hsmall : Cmax * t ≤ x₀ * s.2.1 := by
    change Cmax / x₀ + 1 ≤ Real.exp t / t ^ 1 at hlarge
    rw [pow_one, Real.exp_log hR, le_div_iff₀ ht₀] at hlarge
    have hp := mul_le_mul_of_nonneg_left hlarge hx.le
    rw [show x₀ * ((Cmax / x₀ + 1) * t) = (Cmax + x₀) * t by field_simp] at hp
    nlinarith [mul_nonneg hx.le ht₀.le]
  have hE : d.C * Real.sqrt (length₂ s) ≤ IdleLaw.mass s m := by
    rcases hr with hm | hm
    · rw [length₂, Real.sqrt_sq ht₀.le]
      exact ((mul_le_mul_of_nonneg_right hCmax ht₀.le).trans hsmall).trans
        ((mul_le_mul_of_nonneg_right hxlo hR.le).trans hm.1)
    · exact hm.1.le
  have hm : 0 < m := by
    by_contra! hn
    have hz : m = 0 := Nat.eq_zero_of_le_zero hn
    have hg : 0 < d.C * Real.sqrt (length₂ s) := mul_pos
      (zero_lt_one.trans d.allowed.2.2.2.2.2.2.1) (Real.sqrt_pos.mpr (by linarith))
    simp [hz, IdleLaw.mass] at hE
    linarith
  have h := stationaryCavity_traceLaw g hgrid hm hr hρ hδ
    (stationaryList_scaledFrequency_ge g.slots hR hL hlo hx hxlo)
  exact traceLaw_mono g h (cavityTraceBudget_le g hρ hδ hN₀ hrate hL₃ hC₀ hE
    (stationaryList_card_le g.slots hR (by linarith) hcard hhi m))

end QG.Scalar.Microscopic
