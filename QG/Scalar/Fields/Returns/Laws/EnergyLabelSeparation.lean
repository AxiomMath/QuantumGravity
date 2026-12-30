import QG.Boson.LabelDensity.Bumps
import QG.Boson.LegActions
import QG.Scalar.Geometry.Normalization.Vacuum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Schwartz energy labels separate the full order-zero physical space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels Boson.TensorTests QG.Scalar.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem projected_bump_energyLabel (c : Constants) (a : Component) (b : Space3 → ℂ)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b) :
    ∃ z : Label, energyData c z = fun k => b k • screenCoordinate a k := by
  let w (k : Space3) : ℝ := (Real.sqrt (c.hbar * ‖k‖))⁻¹
  let s (k : Space3) : ℂ := (w k : ℂ) * b k
  have hscont : ContDiff ℝ ∞ s := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with k hk
      simp [s, hk]
    · have hpos := mul_pos c.quantum (norm_pos_iff.mpr hk)
      have hroot : ContDiffAt ℝ ∞ (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖)) k :=
        (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt hpos.ne'
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k
        (hroot.inv (Real.sqrt_pos.mpr hpos).ne')).mul hs.contDiffAt
  have hscomp : HasCompactSupport s := hc.mul_left
  have hsz : 0 ∉ tsupport s := fun h => hz (tsupport_mul_subset_right h)
  obtain ⟨z, he⟩ := projected_bump_label c.quantum a s hscont hscomp hsz
  refine ⟨z, ?_⟩
  funext k i
  simp only [energyData, toEnergy, weightedAmp, he, Pi.smul_apply, smul_eq_mul, Complex.real_smul, s]
  by_cases hk : k = 0
  · subst k
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hpos := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  simp only [w, Complex.ofReal_inv]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
    one_mul]

private theorem pair_projected {u : Amp} (hu : Amplitude u) (a : Component) (b : Space3 → ℂ) :
    pairAmp (fun k => b k • screenCoordinate a k) u =
      ∫ k, conj (b k) * u k a := by
  apply integral_congr_ae
  filter_upwards [hu.2, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hs hk
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
  rw [screenCoordinate_pair hk hs]

/-- Orthogonality to all Schwartz energy labels forces a screened order-zero amplitude to vanish. -/
theorem energyLabels_separate_X0 (c : Constants) {u : Amp} (hu : Amplitude u)
    (h : ∀ z : Label, (pairAmp u (energyData c z)).re = 0) :
    u =ᵐ[volume] 0 := by
  have ha (a : Component) : ∀ᵐ k : Space3 ∂volume, u k a = 0 := by
    let U : Set Space3 := {0}ᶜ
    have hop : IsOpen U := isClosed_singleton.isOpen_compl
    have hl : LocallyIntegrableOn (fun k => u k a) U volume :=
      ((hu.1 a).locallyIntegrable (by norm_num)).locallyIntegrableOn U
    have hz := hop.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl (fun d hd hdc hsup => by
      let b (k : Space3) : ℂ := d k
      let ib (k : Space3) : ℂ := Complex.I * b k
      have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp hd
      have hbc : HasCompactSupport b := hdc.comp_left (map_zero Complex.ofRealCLM)
      have hb0 : 0 ∉ tsupport b := by
        intro hzero
        have he : Function.support b = Function.support d := by ext k; simp [b]
        apply (show (0 : Space3) ∉ U by simp [U])
        apply hsup
        simpa only [tsupport, he] using hzero
      have hib0 : 0 ∉ tsupport ib := fun h => hb0 (tsupport_mul_subset_right h)
      obtain ⟨z, hz⟩ := projected_bump_energyLabel c a b hb hbc hb0
      obtain ⟨w, hw⟩ := projected_bump_energyLabel c a ib (contDiff_const.mul hb)
        hbc.mul_left hib0
      have hr (y : Label) : (pairAmp (energyData c y) u).re = 0 := by
        rw [← pair_conj, Complex.conj_re, h y]
      have hreal := hr z
      rw [hz, pair_projected hu] at hreal
      have himag := hr w
      have he : (fun k => ib k • screenCoordinate a k) =
          Complex.I • (fun k => b k • screenCoordinate a k) := by
        funext k j
        simp [ib, mul_assoc]
      rw [hw, he, pair_smul_left, pair_projected hu, Complex.conj_I] at himag
      have hI : (∫ k, conj (b k) * u k a) = 0 := by
        apply Complex.ext
        · simpa using hreal
        · simpa using himag
      simpa only [b, Complex.conj_ofReal, Complex.real_smul] using hI)
    filter_upwards [hz, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk0
    exact hk (by simpa only [U, mem_compl_iff, mem_singleton_iff] using hk0)
  filter_upwards [ae_all_iff.mpr ha] with k hk using funext hk

end QG.Scalar.Fields
