import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalEnergy

/-! Energy tails along the two installed local colours. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem energy_tail_mono (E : Spectrum completedHilbert) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hSub : I ⊆ J) (u : completedHilbert.E) :
    ‖u - E.P J u‖ ≤ ‖u - E.P I u‖ := by
  have hRest {A : Set ℝ} (hA : MeasurableSet A) : u - E.P A u = E.P Aᶜ u :=
    (eq_sub_of_add_eq' (outer_projection_compl E hA u)).symm
  have hFix : E.P Jᶜ (E.P Iᶜ u) = E.P Jᶜ u := by
    change (E.P Jᶜ * E.P Iᶜ) u = _
    rw [← E.inter _ _ hJ.compl hI.compl, inter_eq_left.mpr (compl_subset_compl.mpr hSub)]
  rw [hRest hJ, hRest hI, ← hFix]
  exact (fromSpectral E).contract hJ.compl _

private theorem local_pair_exp_rate {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → Real.exp (-d/4000) ≤ (L^8)⁻¹ := by
  have hExp : Tendsto (fun L : ℝ => L^8 * Real.exp (-(b*L)/4000)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((8 : ℕ) : ℝ) (b/4000)
      (by positivity)).congr fun L => ?_
    rw [Real.rpow_natCast, show -(b/4000)*L = -(b*L)/4000 by ring]
  filter_upwards [eventually_ge_atTop (1 : ℝ), hExp.eventually_le_const zero_lt_one] with L hL hE
  intro d hd
  calc
    _ ≤ Real.exp (-(b*L)/4000) := Real.exp_le_exp.mpr (by linarith only [hd])
    _ ≤ _ := by
      rw [← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans_le hL) 8), mul_comm]
      exact hE

/-- The second colour starts after the literal signed first factor. The
partial orbit of either colour fits the third band at every allowed time. -/
theorem newton_local_energy_pair {c : Constants} (D : Bool → NewtonLocalGroup c)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d →
      let E : Spectrum completedHilbert := (base c).F.energy
      ∀ u : completedHilbert.E, ‖u‖ ≤ 1 →
      ‖u - E.P (newtonColourBand d (1/4)) u‖ ≤ (L^8)⁻¹ →
      ∀ i : Bool, let x := if i then (D false).flow (-1/c.hbar) u else u
        ‖x - E.P (newtonColourBand d 1) x‖ ≤ 3 * (L^8)⁻¹ ∧
        ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
          let y := (D i).flow t x
          ‖y - E.P (newtonColourBand d 3) y‖ ≤ 5 * (L^8)⁻¹ := by
  obtain ⟨a₀,h₀⟩ := eventually_atTop.mp (D false).growth
  obtain ⟨a₁,h₁⟩ := eventually_atTop.mp (D true).growth
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (a₀/b),
    eventually_ge_atTop (a₁/b), local_pair_exp_rate hb] with L hL hL₀ hL₁ hExp
  intro d hd E u hu hTail i x
  have hLpos := zero_lt_one.trans_le hL
  have hdpos := (mul_pos hb hLpos).trans_le hd
  have hThresh (a : ℝ) (ha : a/b ≤ L) : a ≤ d := by
    simpa only [mul_comm L b] using ((div_le_iff₀ hb).mp ha).trans
      (show L*b ≤ d by simpa only [mul_comm L b] using hd)
  have grow (i : Bool) {t : ℝ} (ht : |t| ≤ c.hbar⁻¹) :
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let W := E.bounded (newtonColourWeight d σ)
        ∀ v : completedHilbert.E,
          ‖W ((D i).flow t v)‖ ≤ Real.exp (d/2000) * ‖W v‖ := by
    cases i
    · exact h₀ d (hThresh a₀ hL₀) ht
    · exact h₁ d (hThresh a₁ hL₁) ht
  have hBand {q r : ℝ} (h : q ≤ r) : newtonColourBand d q ⊆ newtonColourBand d r := by
    have hMul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d/1000)
    exact Icc_subset_Icc (sub_le_sub_left hMul d) (add_le_add le_rfl hMul)
  have hRate {v : completedHilbert.E} (hv : ‖v‖ ≤ 1) :
      2 * Real.exp (-d/4000) * ‖v‖ ≤ 2 * (L^8)⁻¹ :=
    (mul_le_of_le_one_right (by positivity) hv).trans
      (mul_le_mul_of_nonneg_left (hExp hd) (by norm_num))
  have hxNorm : ‖x‖ ≤ 1 := by
    cases i
    · exact hu
    · change ‖(D false).flow (-1/c.hbar) u‖ ≤ 1
      rwa [((D false).flow (-1/c.hbar)).norm_map]
  have hx : ‖x - E.P (newtonColourBand d 1) x‖ ≤ 3 * (L^8)⁻¹ := by
    cases i
    · change ‖u - E.P (newtonColourBand d 1) u‖ ≤ _
      refine (energy_tail_mono E measurableSet_Icc measurableSet_Icc
        (hBand (by norm_num : (1/4 : ℝ) ≤ 1)) u).trans (hTail.trans ?_)
      have hInv : 0 ≤ (L^8)⁻¹ := by positivity
      linarith only [hInv]
    · have hTime : |(-1 : ℝ)/c.hbar| ≤ c.hbar⁻¹ := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div]
      have hFirst := newton_local_energy_first c hdpos ((D false).flow (-1/c.hbar))
        (grow false hTime) u
      exact hFirst.trans ((add_le_add hTail (hRate hu)).trans_eq (by ring))
  refine ⟨hx, ?_⟩
  intro t ht y
  have hSecond := newton_local_energy c hdpos ((D i).flow t) (grow i ht)
    (k := 1) (by norm_num) (by norm_num) x
  rw [one_add_one_eq_two] at hSecond
  have hRate' : 2 * Real.exp (-d/2000) * ‖x‖ ≤ 2 * (L^8)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (norm_nonneg x)).trans (hRate hxNorm)
    exact Real.exp_le_exp.mpr (by linarith only [hdpos])
  refine (energy_tail_mono E measurableSet_Icc measurableSet_Icc
    (hBand (by norm_num : (2 : ℝ) ≤ 3)) y).trans ?_
  exact hSecond.trans ((add_le_add hx hRate').trans_eq (by ring))

end QG.Scalar.Laboratory
