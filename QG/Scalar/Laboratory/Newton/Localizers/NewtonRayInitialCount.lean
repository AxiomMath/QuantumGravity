import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayJointMoment
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

/-! A quadratic particle ceiling at the displaced opening. The joint
centering is done before dilation, which preserves every count event. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields QG.Spectral
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem ray_number_tail {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (r : ℝ) (v : H.E) :
    ‖v - (S.fock h).number.P (Iic r) v‖ ≤ ‖(S.jointEnergy h 1).P (Ioi r) v‖ := by
  let N := (S.fock h).number
  let E := S.jointEnergy h 1
  have hRest : v - N.P (Iic r) v = N.P (Ioi r) v := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl N measurableSet_Iic v).symm
  have hUpper : N.P (Ioi r) (E.P (Ioi r) v) = N.P (Ioi r) v := by
    apply S.ext
    intro n
    filter_upwards [(S.fock h).count (Ioi r) measurableSet_Ioi n (E.P (Ioi r) v),
      (S.fock h).count (Ioi r) measurableSet_Ioi n v,
      (shellEnergy h 1).spectral_event S (Ioi r) measurableSet_Ioi n v] with k hu hv he
    change S.wave n (N.P (Ioi r) (E.P (Ioi r) v)) k =
      (if (n:ℝ) ∈ Ioi r then S.wave n (E.P (Ioi r) v) k else 0) at hu
    change S.wave n (N.P (Ioi r) v) k =
      (if (n:ℝ) ∈ Ioi r then S.wave n v k else 0) at hv
    rw [hu, hv]
    by_cases hn : (n:ℝ) ∈ Ioi r
    · have he₀ : 0 ≤ (freeTotal h k).1 := by
        rw [freeTotal_time]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg hh.le (norm_nonneg _)
      have hs : (shellEnergy h 1).value n k ∈ Ioi r := by
        rw [shellEnergy_value, mul_one]
        exact lt_of_lt_of_le hn (le_add_of_nonneg_left he₀)
      rw [ite_eq_left hn, ite_eq_left hn]
      exact he.trans (ite_eq_left hs)
    · rw [ite_eq_right hn, ite_eq_right hn]
  rw [hRest, ← hUpper]
  exact (fromSpectral N).toEvents.contract measurableSet_Ioi _

/-- The constant A can be fixed uniformly on any bounded collection
of coherent joint means. No restriction on individual occupations is
needed in the incoming joint graph. -/
theorem newton_ray_initial_count_scaled {c : Constants} {H : Hilbert} (S : Sectors H)
    {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 18) f) ≤ D * L^(1/4 : ℝ) →
      ∀ {A : ℝ}, (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      ∀ {v : H.E}, (S.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).number.P (Iic (A*L^2)) u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨C,hC,moment⟩ := newton_ray_joint_moment (c := c) S 16
  filter_upwards [eventually_ge_atTop (1:ℝ),
    carrier_rate (κ := 2) (N := 1) zero_lt_one zero_le_two
      (mul_nonneg hC (zero_le_one.trans hD)) zero_le_one] with L hL rate
  intro f hf hfW h18 A hA v hv u
  obtain ⟨z,hz,hzN⟩ := hv
  obtain ⟨y,hy,hyN⟩ := moment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re
  let g (t : ℝ) := ((t/L - L*a : ℝ) : ℂ)^16
  let w := S.displacement (L • f) v
  let E := S.jointEnergy c.hbar 1
  let N := (S.fock c.hbar).number
  let r := A*L^2
  have hL₀ := zero_lt_one.trans_le hL
  have hInv : 0 ≤ (L^16)⁻¹ := by positivity
  have hg : Measurable g := ((measurable_id.div_const L).sub_const _).complex_ofReal.pow_const 16
  have hDom (t : ℝ) : ‖ind (Ioi r) t‖ ≤ (L^16)⁻¹ * ‖g t‖ := by
    by_cases ht : t ∈ Ioi r
    · have hGap : L ≤ t/L - L*a := by
        rw [le_sub_iff_add_le, le_div_iff₀ hL₀]
        calc
          _ = (a+1)*L^2 := by ring
          _ ≤ r := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
          _ ≤ t := (show r < t from ht).le
      simp only [show ind (Ioi r) t = 1 by simp [ind, ht], norm_one,
        g, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (inv_mul_cancel₀ (pow_ne_zero 16 hL₀.ne')).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le (hGap.trans (le_abs_self _)) 16) hInv)
    · rw [show ind (Ioi r) t = 0 by simp [ind, ht], norm_zero]
      exact mul_nonneg hInv (norm_nonneg _)
  have hI := indBB (show MeasurableSet (Ioi r) from measurableSet_Ioi)
  obtain ⟨q,hq,hqN⟩ := graphOfDomination hI.1 hg hy hInv (ae_of_all _ hDom)
  rw [graphUnique hq (graphBounded E hI w), boundedInd E measurableSet_Ioi] at hqN
  have hPrice := rate (L^(1/4:ℝ)) (by positivity) le_rfl ‖z‖ (norm_nonneg _)
  rw [one_mul, mul_one, mul_assoc C] at hPrice
  have hMoment : ‖y‖ ≤ (2 + C * (D * L^(1/4:ℝ)))^16 * ‖z‖ := by
    refine hyN.trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (add_nonneg zero_le_two (mul_nonneg hC (Real.sqrt_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h18 hC)) _) (norm_nonneg _)
  have hCut : N.P (Iic r) u = S.scaling L (N.P (Iic r) w) :=
    QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hL₀ measurableSet_Iic w
  change ‖S.scaling L w - N.P (Iic r) u‖ ≤ _
  rw [hCut, ← map_sub, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖E.P (Ioi r) w‖ := ray_number_tail S c.quantum r w
    _ ≤ (L^16)⁻¹ * ‖y‖ := hqN
    _ ≤ (L^10)⁻¹ * ‖z‖ := (mul_le_mul_of_nonneg_left hMoment hInv).trans hPrice
    _ ≤ (L^10)⁻¹ * L^2 := by
      refine mul_le_mul_of_nonneg_left (hzN.trans ?_) (by positivity)
      rw [← Real.rpow_natCast L 2]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^8)⁻¹ := by field_simp

/-- The constant A can be fixed uniformly on any bounded collection
of coherent joint means. No restriction on individual occupations is
needed in the incoming joint graph. -/
theorem newton_ray_initial_count {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 18) f) ≤ L^(1/4 : ℝ) →
      ∀ {A : ℝ}, (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      ∀ {v : H.E}, (S.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).number.P (Iic (A*L^2)) u‖ ≤ (L^8)⁻¹ := by
  simpa only [one_mul] using newton_ray_initial_count_scaled (c := c) S (D := 1) le_rfl

end QG.Scalar.Laboratory
