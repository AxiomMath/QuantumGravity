import QG.Scalar.Fields.Newton.Profiles.NewtonPhysicalCut

/-! Free-energy tails for the projected and inactive branches of the
physical exterior on a displaced column. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- On a fixed stage, a uniform label bound controls each centred energy moment.
The same moment controls both the exterior of the upper cut and the
mass-profile action above the band. -/
theorem short_jet_energy_cut {c : Constants} {H : Hilbert} (S : Sectors H)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j q : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (q + 1)) f) ≤ j+1 →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∀ {r : ℝ}, 0 < r → ∀ {v z : H.E},
        Graph ((S.fock c.hbar).energy.power q) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        let E := (S.fock c.hbar).energy
        (L * e ≤ 2 * (c.mass*a) * r →
          ‖u - E.P (Iic (c.mass*(4*a*r))) u‖ ≤ M * (L⁻¹^q * ‖z‖)) ∧
        (2 * (c.mass*a) * r ≤ L * e →
          ‖E.bounded (fun t => (movingOrderedWaitTaylorMassProfile c a (t / r) : ℂ)) u‖ ≤
            M * (L⁻¹^q * ‖z‖)) := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S q
  let K : ℝ := max 1 (2/a)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let D := K * ((b/8)^q)⁻¹ * (1 + C * (j+1 : ℝ))^q
  let M := max 1 D
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M, hM, ?_⟩
  intro L hL f hf hfW hEnergy hWeight e he r hr v z hz u E
  have hLpos := zero_lt_one.trans_le hL
  let δ := L * (b/8)
  let g (s : ℝ) := ((s - L * e : ℝ) : ℂ)^q
  have hδ : 0 < δ := mul_pos hLpos (by positivity)
  have hInv : 0 ≤ (δ^q)⁻¹ := by positivity
  have hCentre : L*b ≤ L*e := mul_le_mul_of_nonneg_left he hLpos.le
  have hg : Measurable g := ((measurable_id.sub_const _).complex_ofReal.pow_const q)
  obtain ⟨y, hy, hyN⟩ := hMoment hL hf hfW hz
  rw [free_center_energy c f hEnergy] at hy
  change Graph (E.mult g) u y at hy
  have hyBound : ‖y‖ ≤ (1 + C * (j+1 : ℝ))^q * ‖z‖ := by
    refine hyN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ q) (norm_nonneg _))
    · exact add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _))
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hWeight hC)
  have hBound (p : ℝ → ℂ) (hp : IsBoundedBorel p) (hHeight : ∀ s, ‖p s‖ ≤ K)
      (hGap : ∀ s, p s ≠ 0 → δ ≤ |s - L*e|) : ‖E.bounded p u‖ ≤ M * (L⁻¹^q * ‖z‖) := by
    have hDom (s : ℝ) : ‖p s‖ ≤ (K * (δ^q)⁻¹) * ‖g s‖ := by
      by_cases hs : p s = 0
      · rw [hs, norm_zero]
        exact mul_nonneg (mul_nonneg hK hInv) (norm_nonneg _)
      · have hPower : δ^q ≤ ‖g s‖ := by
          simpa only [g, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
            pow_le_pow_left₀ hδ.le (hGap s hs) q
        calc
          _ ≤ K := hHeight s
          _ = (K * (δ^q)⁻¹) * δ^q := by
            rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hPower (mul_nonneg hK hInv)
    obtain ⟨w, hw, hwN⟩ := graphOfDomination hp.1 hg hy (mul_nonneg hK hInv)
      (Eventually.of_forall hDom)
    rw [graphUnique hw (graphBounded E hp u)] at hwN
    calc
      _ ≤ (K * (δ^q)⁻¹) * ‖y‖ := hwN
      _ ≤ (K * (δ^q)⁻¹) * ((1 + C * (j+1 : ℝ))^q * ‖z‖) :=
        mul_le_mul_of_nonneg_left hyBound (mul_nonneg hK hInv)
      _ = D * (L⁻¹^q * ‖z‖) := by simp only [δ, mul_pow, mul_inv_rev, inv_pow, D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)
  constructor
  · intro hNear
    let B := Iic (c.mass*(4*a*r))
    have hB : MeasurableSet B := measurableSet_Iic
    have hCut : 2*(L*e) ≤ c.mass*(4*a*r) := by nlinarith only [hNear]
    have hHeight (s : ℝ) : ‖(1 - ind B) s‖ ≤ K := by
      by_cases hs : s ∈ B
      · rw [show (1 - ind B) s = 0 by simp [ind, hs], norm_zero]
        exact hK
      · rw [show (1 - ind B) s = 1 by simp [ind, hs], norm_one]
        exact le_max_left _ _
    have hGap (s : ℝ) (hs : (1 - ind B) s ≠ 0) : δ ≤ |s - L*e| := by
      have hOut : c.mass*(4*a*r) < s := lt_of_not_ge fun hs' => hs (by simp [ind, show s ∈ B from hs'])
      have hRight : δ ≤ s - L*e := by
        dsimp only [δ]
        linarith only [hOut, hCut, hCentre, mul_nonneg hLpos.le hb.le]
      exact hRight.trans (le_abs_self _)
    have hTail := hBound (1 - ind B) (bbSub bbOne (indBB hB)) hHeight hGap
    rw [boundedSub E bbOne (indBB hB), boundedOne, boundedInd E hB] at hTail
    exact hTail
  · intro hFar
    let p (s : ℝ) : ℂ := movingOrderedWaitTaylorMassProfile c a (s/r)
    have hHeight (s : ℝ) : ‖p s‖ ≤ K := by
      simp only [p, Complex.norm_real, Real.norm_eq_abs]
      exact (movingOrderedWaitTaylorMassProfile_bound c ha _).trans (le_max_right _ _)
    have hp : IsBoundedBorel p :=
      ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
        (measurable_id.div_const r)).complex_ofReal, K, hHeight⟩
    refine hBound p hp hHeight fun s hs => ?_
    have hProfile : movingOrderedWaitTaylorMassProfile c a (s/r) ≠ 0 := by
      intro h
      exact hs (by simp only [p, h, Complex.ofReal_zero])
    have hBefore : s < (7/4) * (c.mass*a) * r :=
      (div_lt_iff₀ hr).mp (movingOrderedWaitTaylorMassProfile_support c ha hProfile).2
    have hLeft : δ ≤ -(s - L*e) := by dsimp only [δ]; nlinarith only [hBefore, hFar, hCentre]
    exact hLeft.trans (neg_le_abs _)

end QG.Scalar.Fields
