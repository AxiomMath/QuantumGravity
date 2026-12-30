import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountInstalled
import QG.Scalar.Fields.Transfers.ReachedWaitWithGraphLoss

/-! From product energy-count weights to the laboratory joint graph. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral Scattering
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

variable {H : Hilbert}

private def trialProductWeight (p m : ℕ) (a : RegistrationShell) : ℂ :=
  powerSymbol p a.1.1 * powerSymbol m a.1.2

private def trialLaboratoryWeight (L : ℝ) (r : ℕ) (a : RegistrationShell) : ℂ :=
  powerSymbol r (L*a.1.1 + a.1.2)

private theorem trialProductWeight_measurable (p m : ℕ) :
    Measurable (trialProductWeight p m) :=
  ((powerMeas p).comp (by fun_prop)).mul ((powerMeas m).comp (by fun_prop))

private theorem trialLaboratoryWeight_measurable (L : ℝ) (r : ℕ) :
    Measurable (trialLaboratoryWeight L r) := (powerMeas r).comp (by fun_prop)

private theorem trialProductWeight_norm (p m : ℕ) (a : RegistrationShell) :
    ‖trialProductWeight p m a‖ = (1+a.1.1)^p*(1+a.1.2)^m := by
  have he := a.2.1
  have hn := a.2.2
  rw [trialProductWeight, norm_mul]
  simp only [powerSymbol, Real.rpow_natCast, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+a.1.1)^p),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+a.1.2)^m)]

private theorem trialLaboratoryWeight_norm {L : ℝ} (hL : 0 ≤ L) (r : ℕ) (a : RegistrationShell) :
    ‖trialLaboratoryWeight L r a‖ = (1+L*a.1.1+a.1.2)^r := by
  have he := a.2.1
  have hn := a.2.2
  simp only [trialLaboratoryWeight, powerSymbol, Real.rpow_natCast, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity), add_assoc]

private theorem trialLaboratory_graph (S : Sectors H) {h L : ℝ} (hh : 0 ≤ h)
    (r : ℕ) (v z : H.E) :
    Graph ((S.jointEnergy (L*h) 1).power r) v z ↔
      Graph (((registrationShell h hh).spectral S).mult (trialLaboratoryWeight L r)) v z := by
  have hEnergy {n : ℕ} (k : Shell n) : (freeTotal (L*h) k).1 = L*(freeTotal h k).1 := by
    simp only [freeTotal_time,mul_assoc,Finset.mul_sum]
  change Graph (((shellEnergy (L*h) 1).spectral S).mult (powerSymbol r)) v z ↔ _
  rw [(shellEnergy (L*h) 1).spectral_graph S (powerMeas r) v z,
    (registrationShell h hh).spectral_graph S (trialLaboratoryWeight_measurable L r) v z]
  simp only [trialLaboratoryWeight,registrationShell,shellEnergy_value,hEnergy,mul_one]

private theorem trialProduct_graph (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (p m : ℕ) (v z : H.E) :
    Graph (((registrationShell h hh.le).spectral S).mult (trialProductWeight p m)) v z ↔
      v = (graphInverse (S.fock h).energy p * graphInverse (S.fock h).number m) z := by
  let E := (S.fock h).energy
  let N := (S.fock h).number
  let u := graphInverse N m z
  let w := graphInverse E p u
  have hN : Graph (N.power m) u z :=
    (graphInverse_iff (wickVertexDyadic_number_nonnegative S h) m u z).mpr rfl
  have hE : Graph (E.power p) w u :=
    (graphInverse_iff (S.energyScale hh).nonnegative p w u).mpr rfl
  let R := registrationShell h hh.le
  have hw : Graph ((R.spectral S).mult (trialProductWeight p m)) w z := by
    apply (R.spectral_graph S (trialProductWeight_measurable p m) w z).mpr
    intro n
    filter_upwards [(S.energy_graph (powerMeas p) w u).mp hE n,
      (S.number_graph (powerMeas m) u z).mp hN n] with k he hn
    simp only [trialProductWeight,R,registrationShell]
    rw [hn,he,smul_smul,mul_comm]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · apply S.ext
    intro n
    filter_upwards [(R.spectral_graph S (trialProductWeight_measurable p m) v z).mp hv n,
      (R.spectral_graph S (trialProductWeight_measurable p m) w z).mp hw n] with k hvk hwk
    have hne : trialProductWeight p m (R.value n k) ≠ 0 := by
      have hp := (R.value n k).2.1
      have hm := (R.value n k).2.2
      exact norm_ne_zero_iff.mp (by rw [trialProductWeight_norm]; positivity)
    exact (smul_right_injective _ hne) (hvk.symm.trans hwk)
  · rw [hv]
    exact hw

/-- Three extra joint powers per output order suffice for the laboratory
graph. The output is read at product order (m,m), which uses input
product order (3m,m). The change of weights costs L to the power m. -/
theorem trial_wait_laboratory_graph_loss (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) (U : Unitary H H) (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hWait : ∀ z, ∃ y,
      U ((graphInverse (S.fock h).energy (3*m) * graphInverse (S.fock h).number m) z) =
        (graphInverse (S.fock h).energy m * graphInverse (S.fock h).number m) y ∧
      ‖y‖ ≤ K * ‖z‖)
    {v z : H.E} (hv : Graph ((S.jointEnergy (L*h) 1).power ((4*m : ℕ) : ℝ)) v z) :
    (S.jointEnergy (L*h) 1).graphBound m (U v) ((L^m*K)*‖z‖) := by
  let f := trialLaboratoryWeight L (4*m)
  let g := trialProductWeight (3*m) m
  let j := trialLaboratoryWeight L m
  let k := trialProductWeight m m
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hd (a : RegistrationShell) : ‖g a‖ ≤ 1 * ‖f a‖ := by
    rcases a with ⟨⟨e,n⟩,he,hn⟩
    change ‖trialProductWeight (3*m) m _‖ ≤ 1 * ‖trialLaboratoryWeight L (4*m) _‖
    rw [trialProductWeight_norm, trialLaboratoryWeight_norm hL₀, one_mul]
    change (1+e)^(3*m)*(1+n)^m ≤ (1+L*e+n)^(4*m)
    have hle := mul_le_mul_of_nonneg_right hL he
    have h₁ : 1+e ≤ 1+L*e+n := by linarith only [hle,hn]
    have h₂ : 1+n ≤ 1+L*e+n := by linarith only [mul_nonneg hL₀ he]
    rw [show 4*m = 3*m+m by omega, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
      (by positivity) (by positivity)
  have hs (a : RegistrationShell) : ‖j a‖ ≤ L^m * ‖k a‖ := by
    rcases a with ⟨⟨e,n⟩,he,hn⟩
    change ‖trialLaboratoryWeight L m _‖ ≤ L^m * ‖trialProductWeight m m _‖
    rw [trialLaboratoryWeight_norm hL₀, trialProductWeight_norm]
    change (1+L*e+n)^m ≤ L^m*((1+e)^m*(1+n)^m)
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) hn, mul_nonneg hL₀ (mul_nonneg he hn)]
  obtain ⟨w,hw,hwN⟩ := graphOfDomination (trialProductWeight_measurable (3*m) m)
    (trialLaboratoryWeight_measurable L (4*m)) ((trialLaboratory_graph S hh.le (4*m) v z).mp hv)
    zero_le_one (ae_of_all _ hd)
  obtain ⟨y,hy,hyN⟩ := hWait w
  rw [← (trialProduct_graph S hh (3*m) m v w).mp hw] at hy
  obtain ⟨b,hb,hbN⟩ := graphOfDomination (trialLaboratoryWeight_measurable L m)
    (trialProductWeight_measurable m m) ((trialProduct_graph S hh m m (U v) y).mpr hy)
    (pow_nonneg hL₀ _) (ae_of_all _ hs)
  refine ⟨b,(trialLaboratory_graph S hh.le m (U v) b).mpr hb,hbN.trans ?_⟩
  rw [mul_assoc]
  have hwn : ‖w‖ ≤ ‖z‖ := hwN.trans_eq (one_mul _)
  exact mul_le_mul_of_nonneg_left (hyN.trans (mul_le_mul_of_nonneg_left hwn hK)) (pow_nonneg hL₀ _)

/-- Apply the graph loss only to the high-energy input. The exact
low-energy equality gives the inverse-power gain on the wait difference. -/
theorem trial_signed_wait_difference (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) {X : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds (S.fock h).energy A a ζ) (hX : X.operator = D.operator)
    (m k : ℕ) (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hWait : ∀ z, ∃ y,
      (movingOrderedFreeGroup X).U t
        ((graphInverse (S.fock h).energy (3*m) * graphInverse (S.fock h).number m) z) =
        (graphInverse (S.fock h).energy m * graphInverse (S.fock h).number m) y ∧
      ‖y‖ ≤ K * ‖z‖)
    {v z : H.E} (hv : Graph ((S.jointEnergy (L*h) 1).power ((4*m+k : ℕ) : ℝ)) v z) :
    let J := S.jointEnergy (L*h) 1
    let V := (movingOrderedFreeGroup (S.fock h).energy).U t
    let U := (movingOrderedFreeGroup X).U t
    J.graphBound m (U v-V v) ((L^m*K+1)*(((1+L*(a/2))^k)⁻¹*‖z‖)) ∧
      J.graphBound m (U v) ((1+(L^m*K+1)*((1+L*(a/2))^k)⁻¹)*‖z‖) := by
  have hLe : 0 < L := zero_lt_one.trans_le hL
  have hm : m+3*m = 4*m := by omega
  refine rareReturn_incident_wait_difference_graph_loss S hh hLe D hX m (3*m) k t
    (mul_nonneg (pow_nonneg hLe.le _) hK) (fun u w hw => ?_) (by simpa only [hm] using hv)
  exact trial_wait_laboratory_graph_loss S hh hL _ m hK hWait (by simpa only [hm] using hw)

end QG.Scalar.Fields
