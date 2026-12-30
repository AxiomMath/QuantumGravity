import QG.Boson.Pulse.Profiles
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A scalar-configuration pulse with nonzero second difference of the primitive. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Boson
open ScalarModel Pulse

private def scaledPolarization (a : Space3 → ℝ) (k : Space3) (i j : Axis) : ℝ :=
  a k * polarization k i j

private theorem pairing_scaled (a : Space3 → ℝ) (x y z : Space3) :
    tensorPairing (scaledPolarization a) x y z = a x * tensorPairing polarization x y z := by
  unfold tensorPairing
  simp only [Finset.mul_sum, scaledPolarization, mul_assoc]

private theorem mixed_nonpos (c : Constants) (cut : ShearCut) (a b s : Space3 → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hs : ∀ k, 0 ≤ s k)
    (hq : ∀ x y, a x ≠ 0 → s y ≠ 0 → 0 < tensorPairing polarization x y y)
    (p : Space3 × Space3) : mixed c cut (scaledPolarization a) b s p ≤ 0 := by
  let k := triple p
  have hpair (hx : a p.1 ≠ 0) (hy : s p.2 ≠ 0 ∨ s (-p.1 - p.2) ≠ 0) :
      tensorPairing polarization p.1 p.2 (-p.1 - p.2) ≤ 0 := by
    rcases hy with hy | hy
    · rw [pairing_closed]
      exact neg_nonpos.mpr (hq p.1 p.2 hx hy).le
    · rw [pairing_symmetric p.1 p.2 (-p.1 - p.2)]
      have hclosed := pairing_closed p.1 (-p.1 - p.2)
      rw [show -p.1 - (-p.1 - p.2) = p.2 by abel] at hclosed
      rw [hclosed]
      exact neg_nonpos.mpr (hq p.1 (-p.1 - p.2) hx hy).le
  by_cases hx : a p.1 = 0
  · simp [mixed, pairing_scaled, hx]
  by_cases hy : s p.2 ≠ 0 ∨ s (-p.1 - p.2) ≠ 0
  · have hp : tensorPairing (scaledPolarization a) (k 0) (k 1) (k 2) ≤ 0 := by
      rw [pairing_scaled]
      exact mul_nonpos_of_nonneg_of_nonpos (ha p.1) (hpair hx hy)
    have hw : 0 ≤ cut.weight k * coupling c :=
      mul_nonneg (weight_bounds cut k).1 (coupling_pos c).le
    have hcross : 0 ≤ b (k 1) * s (k 2) + s (k 1) * b (k 2) :=
      add_nonneg (mul_nonneg (hb _) (hs _)) (mul_nonneg (hs _) (hb _))
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hp) hcross)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · push Not at hy
    simp [mixed, hy.1, hy.2]

private theorem mixed_neg_near (c : Constants) (cut : ShearCut) (hn : 300 ≤ cut.first)
    (a b s : Space3 → ℝ) (ca : Continuous a) (cb : Continuous b) (cs : Continuous s)
    (hb : ∀ k, 0 ≤ b k) (hs : ∀ k, 0 ≤ s k)
    (ha₀ : 0 < a (pulseCenter cut).1) (hs₀ : 0 < s (pulseCenter cut).2)
    (hb₀ : 0 < b (triple (pulseCenter cut) 2))
    (hq₀ : 0 < tensorPairing polarization (pulseCenter cut).1
      (pulseCenter cut).2 (pulseCenter cut).2) :
    ∀ᶠ p in 𝓝 (pulseCenter cut), mixed c cut (scaledPolarization a) b s p < 0 := by
  have hT (i j : Axis) : Continuous (fun k => scaledPolarization a k i j) :=
    ca.mul (continuous_polarization i j)
  have hthird : Continuous (fun p : Space3 × Space3 => triple p 2) :=
    continuous_fst.neg.sub continuous_snd
  have hc : Continuous (fun p : Space3 × Space3 =>
      tensorPairing (scaledPolarization a) p.1 p.2 (triple p 2)) := by
    unfold tensorPairing
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hT i j).comp continuous_fst).mul
        (((continuous_coord i).comp continuous_snd).mul ((continuous_coord j).comp hthird))
  have ht : ∀ᶠ p in 𝓝 (pulseCenter cut),
      tensorPairing (scaledPolarization a) p.1 p.2 (triple p 2) < 0 := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    rw [pairing_scaled, triple_two, pairing_closed]
    exact mul_neg_of_pos_of_neg ha₀ (neg_neg_of_pos hq₀)
  have hbs : ∀ᶠ p in 𝓝 (pulseCenter cut), 0 < b (triple p 2) :=
    continuousAt_const.eventually_lt (cb.comp hthird).continuousAt hb₀
  have hss : ∀ᶠ p in 𝓝 (pulseCenter cut), 0 < s p.2 :=
    continuousAt_const.eventually_lt (cs.comp continuous_snd).continuousAt hs₀
  filter_upwards [plateau_near cut hn, ht, hbs, hss] with p hw hp hbp hsp
  let k := triple p
  have hcross : 0 < b (k 1) * s (k 2) + s (k 1) * b (k 2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hb _) (hs _)) (mul_pos hsp hbp)
  have hprod : 0 < ∏ j, ‖k j‖ := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hw.2 j)
  have hsum : 0 < ∑ j, ‖k j‖ :=
    Finset.sum_pos (fun j _ => norm_pos_iff.mpr (hw.2 j)) Finset.univ_nonempty
  change cut.weight k * coupling c * tensorPairing (scaledPolarization a) (k 0) (k 1) (k 2) *
    (b (k 1) * s (k 2) + s (k 1) * b (k 2)) / (∏ j, ‖k j‖) / (∑ j, ‖k j‖) < 0
  rw [hw.1, one_mul]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (coupling_pos c) hp) hcross) hprod) hsum

private theorem integral_neg_of_eventually {F : Space3 × Space3 → ℝ} (h : Integrable F)
    (hle : ∀ p, F p ≤ 0) {p₀ : Space3 × Space3} (hpos : ∀ᶠ p in 𝓝 p₀, F p < 0) :
    (∫ p, F p) < 0 := by
  have hs : Function.support (fun p => -F p) ∈ 𝓝 p₀ :=
    hpos.mono fun p hp => Function.mem_support.mpr (neg_pos.mpr hp).ne'
  have hi : 0 < ∫ p, -F p :=
    (integral_pos_iff_support_of_nonneg (fun p => neg_nonneg.mpr (hle p)) h.neg).2
      (Measure.measure_pos_of_mem_nhds volume hs)
  rwa [integral_neg, neg_pos] at hi

/-- A real one-particle section has a nonzero even second difference along a
pure scalar configuration shift. -/
theorem scalar_configuration_pulse (c : Constants) (cut : ShearCut) (hn : 300 ≤ cut.first)
    (hi : ∀ (z : Label) (f : Amp), Amplitude f →
      Integrable (cutDensity c cut (white c.hbar f + commutingShift z))) :
    ∃ (q : Test) (f : Amp), RealSection f ∧
      let d := commutingShift (((0, q), 0) : Label)
      let u := white c.hbar f
      primitive c cut (d + u) + primitive c cut (d - u) - 2 * primitive c cut d ≠ 0 := by
  let r := pulseRadius cut
  let p₀ := pulseCenter cut
  let x := p₀.1
  let y := p₀.2
  let z := triple p₀ 2
  have hr : 0 < r := pulseRadius_pos cut
  obtain ⟨ε, hε, hq⟩ := positive_polarization_near hr
  obtain ⟨q, hqShift⟩ := scalarShift_pulse z hε
  let f := pulseAmplitude x y ε hε
  let a := whiteBump c x ε hε
  let s := whiteBump c y ε hε
  let b := shiftProfile z ε hε
  let T := scaledPolarization a
  let label : Label := ((0, q), 0)
  have hf : RealSection f := pulseAmplitude_real x y hε
  have hz : commutingShift label = realAmp 0 b := hqShift
  have hw : white c.hbar f = realAmp T s := white_pulseAmplitude c x y hε
  have hp : Integrable (cutDensity c cut (realAmp 0 b + realAmp T s)) := by
    simpa only [hz, hw, add_comm] using hi label f hf.1
  have hm : Integrable (cutDensity c cut (realAmp 0 b - realAmp T s)) := by
    have hneg : white c.hbar (-f) = -white c.hbar f := by
      funext k j
      simp [white]
    simpa only [hz, hneg, hw, sub_eq_add_neg, add_comm] using hi label (-f) (amplitude_neg hf.1)
  have h0 : Integrable (cutDensity c cut (realAmp 0 b)) := by
    have hzero : Amplitude (0 : Amp) := by
      simpa using amplitude_smul 0 hf.1
    have hw0 : white c.hbar (0 : Amp) = 0 := by
      funext k j
      simp [white]
    simpa only [hz, hw0, zero_add] using hi label 0 hzero
  obtain ⟨hintegrable, hprimitive⟩ := primitive_mixed c cut T b s hp hm h0
  have ha (k : Space3) : 0 ≤ a k := whiteBump_nonneg c x hε k
  have hb (k : Space3) : 0 ≤ b k := shiftProfile_nonneg z hε k
  have hs (k : Space3) : 0 ≤ s k := whiteBump_nonneg c y hε k
  have hall : ∀ j, triple p₀ j ≠ 0 := (plateau_near cut hn).self_of_nhds.2
  have hxc : x ≠ 0 := hall 0
  have hyc : y ≠ 0 := hall 1
  have hzc : z ≠ 0 := hall 2
  have hquad (k l : Space3) (hk : a k ≠ 0) (hl : s l ≠ 0) :
      0 < tensorPairing polarization k l l :=
    hq k l (whiteBump_ne_zero hk) (whiteBump_ne_zero hl)
  have h₀ : 0 < tensorPairing polarization x y y := hquad x y
    (whiteBump_center_pos c hxc hε).ne' (whiteBump_center_pos c hyc hε).ne'
  have hnonpos := mixed_nonpos c cut a b s ha hb hs hquad
  have hstrict := mixed_neg_near c cut hn a b s
    (whiteBump_continuous c x hε) (shiftProfile_continuous z hε) (whiteBump_continuous c y hε)
    hb hs (whiteBump_center_pos c hxc hε) (whiteBump_center_pos c hyc hε)
    (shiftProfile_center_pos hzc hε) h₀
  refine ⟨q, f, hf, ?_⟩
  change primitive c cut (commutingShift label + white c.hbar f) +
    primitive c cut (commutingShift label - white c.hbar f) -
    2 * primitive c cut (commutingShift label) ≠ 0
  rw [hz, hw, hprimitive]
  exact (integral_neg_of_eventually hintegrable hnonpos hstrict).ne

end QG.Boson
