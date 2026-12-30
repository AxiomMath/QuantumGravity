import QG.Scalar.Measurements.Survey.Estimation.StationForceInsertion
import QG.Scalar.Measurements.Survey.Estimation.StationForcePower
import QG.Scalar.Measurements.Survey.Estimation.StationForceGrazingCut
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm

/-! A finite occupation cap approximates the driving generator on the ideal vacuum path. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Canonical.PilotSettings
open QG.Scalar.Scattering
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 850000

open private forceShiftAbs from QG.Scalar.Measurements.Survey.Estimation.StationForceInsertion

theorem stationForceResidual (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (V : Unitary x.H x.H) (g : AxisIndex ι → Amp) (f : Amp), Amplitude f →
    (∀ j, Amplitude (g j)) → stationSynthesisBound g A →
    (∀ j (t : ℝ) v, w.W (t • axis T j) (V v) = V (x.F.D (t • g j) v)) →
    ∀ (u : ι → Bool → ℝ) (r : Amp), Amplitude r →
    let b := ∑ j, u j.1 j.2 • g j
    normAmp b ≤ A → ∀ (P B : Op x.H) (K d : ℝ), normAmp f ≤ d →
    2*A^2*d^2 < K-2 →
    (∀ n a, P (T.V n a) = if (∑ i, (n i:ℝ)) ≤ K then T.V n a else 0) →
    IsSelfAdjoint B → linearCut T u K P B →
    ∀ z, Graph (w.freeΦ r).operator (F.displacement f F.vac) z →
      ‖z - pullOp V B (F.displacement f F.vac)‖ ≤ C *
        ((1+d)*normAmp (r-b) + (1+d+‖B‖) *
        ((Fintype.card (AxisIndex ι):ℝ)*(1+d)/(K-2-2*A^2*d^2))^k) := by
  obtain ⟨I, hI, insertColumn⟩ := stationForceInsertion A hA
  obtain ⟨C₀, hC₀, power₀⟩ := stationForcePower 0 k A hA
  obtain ⟨C₁, hC₁, power₁⟩ := stationForcePower 1 k A hA
  let R := (1+2*A)^k
  let H := (C₁*I+2*C₀)*R
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let C := I+H
  refine ⟨C, add_nonneg hI hH, ?_⟩
  intro c x w ι _ T F hF V g f hf hg hSynth hV u r hr b hb P B K d hd hgap hP hB hcut z hz
  let m (j : AxisIndex ι) := 2 * (pairAmp f (g j)).im
  let μ := (1/2:ℝ) * ∑ j, (m j)^2
  let S := ∑ j, (1+|m j|)
  let L := (Fintype.card (AxisIndex ι):ℝ)*(1+d)
  let δ := K-2-2*A^2*d^2
  have hf₀ : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hd₀ := hf₀.trans hd
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 < δ := sub_pos.mpr hgap
  have hmSq : (∑ j, (stationReturnedCoeff g f j)^2) = ∑ j, (m j)^2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, stationReturnedCoeff, Bool.false_eq_true, ite_false, ite_true, m]
    rw [← pair_conj f (g (i,true)), ← pair_conj f (g (i,false)),
      Complex.conj_im, Complex.conj_im]
    ring
  have hμ : μ ≤ 2*A^2*d^2 := by
    have h := stationReturnedCoeff_bound hSynth hg hA hf
    rw [hmSq] at h
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hSq
    calc
      μ ≤ (1/2:ℝ) * (2*A*normAmp f)^2 := mul_le_mul_of_nonneg_left hSq (by norm_num)
      _ ≤ (1/2:ℝ) * (2*A*d)^2 := by
        gcongr
      _ = _ := by ring
  have hμK : μ < K-2 := hμ.trans_lt hgap
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hSL : S ≤ (1+2*A)*L := by
    calc
      S ≤ ∑ _ : AxisIndex ι, (1+2*A)*(1+d) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |m j| ≤ 2*A*d := calc
          _ ≤ 2*normAmp f*normAmp (g j) := forceShiftAbs hf (hg j)
          _ ≤ 2*d*A := mul_le_mul
            (mul_le_mul_of_nonneg_left hd (by norm_num)) (hSynth.axis j)
            (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
        nlinarith
      _ = _ := by
        simp only [L, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hPow : S^k ≤ R*L^k := by
    dsimp only [R]
    rw [← mul_pow]
    exact pow_le_pow_left₀ hS hSL _
  obtain ⟨y, hy, hyNorm, hyErr, hyWeak⟩ := insertColumn T F hF V g f hf hg hV u r hr hb z hz
  let v := V (F.displacement f F.vac)
  let w' := V (F.displacement f y)
  obtain ⟨v₁, hv₁, hvNorm⟩ := power₀ T F hF V g f hf hg hSynth.axis hV F.vac
    (orderedLow_vac F)
  obtain ⟨w₁, hw₁, hwNorm⟩ := power₁ T F hF V g f hf hg hSynth.axis hV y hy
  have hTail := stationForceGrazingCut T u P B hP hB hcut hμK k v w' v₁ w₁ hyWeak hv₁ hw₁
  have hVBound : ‖v₁‖ ≤ C₀ * (R*L^k) := by
    change ‖v₁‖ ≤ C₀ * S^k * ‖F.vac‖ at hvNorm
    rw [F.vac_norm, mul_one] at hvNorm
    exact hvNorm.trans (mul_le_mul_of_nonneg_left hPow hC₀)
  have hWBound : ‖w₁‖ ≤ C₁ * (R*L^k) * (I*(1+d)) := by
    change ‖w₁‖ ≤ C₁ * S^k * ‖y‖ at hwNorm
    have hyD : ‖y‖ ≤ I*(1+d) := hyNorm.trans (by gcongr)
    exact hwNorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hPow hC₁) hyD
      (norm_nonneg _) (by positivity))
  have hCutBound : ‖w' - B v‖ ≤ H*(1+d+‖B‖)*(L/δ)^k := by
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hδ _)).2
    calc
      ‖w' - B v‖ * δ^k ≤ (K-2-μ)^k * ‖w' - B v‖ := by
        rw [mul_comm ‖w' - B v‖]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hδ.le (by dsimp only [δ]; linarith) _) (norm_nonneg _)
      _ ≤ ‖w₁‖ + 2*‖B‖*‖v₁‖ := hTail
      _ ≤ C₁*(R*L^k)*(I*(1+d)) + 2*‖B‖*(C₀*(R*L^k)) :=
        add_le_add hWBound (mul_le_mul_of_nonneg_left hVBound (by positivity))
      _ = (C₁*I*(1+d)+2*C₀*‖B‖)*(R*L^k) := by ring
      _ ≤ (C₁*I+2*C₀)*(1+d+‖B‖)*(R*L^k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (mul_nonneg hC₁ hI))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = H*(1+d+‖B‖)*L^k := by dsimp only [H]; ring
  have hPull : ‖F.displacement f y - pullOp V B (F.displacement f F.vac)‖ =
      ‖w' - B v‖ := by
    change ‖F.displacement f y - V.symm (B v)‖ = _
    rw [← V.norm_map (_ - _), map_sub, V.apply_symm_apply]
  calc
    _ ≤ ‖z - F.displacement f y‖ + ‖F.displacement f y - pullOp V B (F.displacement f F.vac)‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle z (F.displacement f y) (pullOp V B (F.displacement f F.vac)))
    _ ≤ I*((1+d)*normAmp (r-b)) + H*((1+d+‖B‖)*(L/δ)^k) := by
      simp only [hPull, ← mul_assoc]
      refine add_le_add (hyErr.trans ?_) hCutBound
      have hDiff : 0 ≤ normAmp (r-b) := Real.sqrt_nonneg _
      gcongr
    _ ≤ C*((1+d)*normAmp (r-b) + (1+d+‖B‖)*(L/δ)^k) := by
      have hDiff : 0 ≤ normAmp (r-b) := Real.sqrt_nonneg _
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hI) (by positivity))

end QG.Scalar.Measurements.Stations
