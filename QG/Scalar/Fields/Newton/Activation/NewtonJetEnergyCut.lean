import QG.Scalar.Fields.Newton.Profiles.NewtonPhysicalCut

/-! Free-energy tails for the projected and inactive branches of the
physical exterior on a displaced column. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private free_center_energy from QG.Scalar.Fields.Newton.Profiles.NewtonNearShell
open private bbSub boundedSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- Near the physical energy band, the upper cut discards a small tail.
Above the band the mass multiplier itself has a small action. Both use
the same sixteenth centred moment, uniformly in the dyadic radius. -/
theorem newton_jet_energy_cut {c : Constants} {H : Hilbert} (S : Sectors H)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∀ {r : ℝ}, 0 < r → ∀ {v z : H.E},
        Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        let E := (S.fock c.hbar).energy
        (L * e ≤ 2 * (c.mass*a) * r →
          ‖u - E.P (Iic (c.mass*(4*a*r))) u‖ ≤ (L^10)⁻¹ * ‖z‖) ∧
        (2 * (c.mass*a) * r ≤ L * e →
          ‖E.bounded (fun t => (movingOrderedWaitTaylorMassProfile c a (t / r) : ℂ)) u‖ ≤
            (L^10)⁻¹ * ‖z‖) := by
  obtain ⟨C, hC, hMoment⟩ := newton_free_moment (c := c) S 16
  let K : ℝ := max 1 (2/a)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hb₈ : 0 < b/8 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), carrier_rate (κ := 1) hb₈ zero_le_one hC hK]
    with L hL hRate
  intro f hf hfW hEnergy hWeight e he r hr v z hz u E
  have hLpos := zero_lt_one.trans_le hL
  let δ := L * (b/8)
  let g (s : ℝ) := ((s - L * e : ℝ) : ℂ)^16
  have hδ : 0 < δ := mul_pos hLpos hb₈
  have hInv : 0 ≤ (δ^16)⁻¹ := by positivity
  have hCentre : L*b ≤ L*e := mul_le_mul_of_nonneg_left he hLpos.le
  have hg : Measurable g := ((measurable_id.sub_const _).complex_ofReal.pow_const 16)
  obtain ⟨y, hy, hyN⟩ := hMoment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  rw [free_center_energy c f hEnergy] at hy
  change Graph (E.mult g) u y at hy
  have hBudget := hRate (normAmp (weightAmp (labelWeight 17) f)) (Real.sqrt_nonneg _)
    hWeight ‖z‖ (norm_nonneg z)
  have hBound (p : ℝ → ℂ) (hp : IsBoundedBorel p) (hHeight : ∀ s, ‖p s‖ ≤ K)
      (hGap : ∀ s, p s ≠ 0 → δ ≤ |s - L*e|) : ‖E.bounded p u‖ ≤ (L^10)⁻¹ * ‖z‖ := by
    have hDom (s : ℝ) : ‖p s‖ ≤ (K * (δ^16)⁻¹) * ‖g s‖ := by
      by_cases hs : p s = 0
      · rw [hs, norm_zero]
        exact mul_nonneg (mul_nonneg hK hInv) (norm_nonneg _)
      · have hPower : δ^16 ≤ ‖g s‖ := by
          simpa only [g, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
            pow_le_pow_left₀ hδ.le (hGap s hs) 16
        calc
          _ ≤ K := hHeight s
          _ = (K * (δ^16)⁻¹) * δ^16 := by
            rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hPower (mul_nonneg hK hInv)
    obtain ⟨w, hw, hwN⟩ := graphOfDomination hp.1 hg hy (mul_nonneg hK hInv)
      (Eventually.of_forall hDom)
    rw [graphUnique hw (graphBounded E hp u)] at hwN
    exact hwN.trans ((mul_le_mul_of_nonneg_left hyN (mul_nonneg hK hInv)).trans
      (by simpa only [δ, mul_assoc] using hBudget))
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
