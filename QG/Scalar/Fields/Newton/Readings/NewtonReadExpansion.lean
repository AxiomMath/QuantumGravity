import QG.Scalar.Fields.Newton.Activation.NewtonJetLinear
import QG.Scalar.Fields.Newton.Readings.NewtonReadBounds
import QG.Scalar.Fields.Newton.Readings.NewtonReadForm
import QG.Scalar.Fields.Newton.Readings.NewtonReadJoint
import QG.Scalar.Fields.Newton.Activation.NewtonSignedJet

/-! Signed, ordered expansion for the actual joint readings on a near
Einstein dyad. The price precedes the dyad and the displacement. -/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {d : ℕ}

private theorem read_first_real {H : Hilbert} {J : Spectrum H} (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (A : Fin d → Module.End ℂ (movingEnergyCore J))
    (hA : ∀ j v, (⟪movingCorePower J 640 v, (A j v).val⟫_ℂ).im = 0)
    (v : movingEnergyCore J) :
    (⟪movingCorePower J 640 v, (newtonReadLayer g x A 1 v).val⟫_ℂ).im = 0 := by
  simp only [newton_read_layer_one, LinearMap.sum_apply, Submodule.coe_sum, inner_sum,
    Complex.im_sum, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hA, mul_zero, zero_mul,
    add_zero, Finset.sum_const_zero]

/-- All smooth diagonal measurements of finitely many additive coordinates.
The physical row is tested on its own joint spectral values. No off-spectrum
bound on the scalar function is required. -/
theorem newton_read_expansion (c : Constants) [Nonempty (Fin d)]
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    {K R B : ℝ} (hK : 0 < K) (hR : 0 ≤ R) (hB : 0 ≤ B) (A₀ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 1 ≤ L → 0 < r → 0 ≤ κ → L / r * κ ≤ K →
      ∀ (w : Fin d → Space3 → ℝ), (∀ j, Measurable (w j)) →
        (∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 322) f) ≤ A₀ →
        ‖fun j => newtonReading f L r (w j)‖ ≤ R →
      ∀ Y : Op completedHilbert, ‖Y‖ ≤ B →
        (∀ n (k : Shell n), |g (newtonReadings r w k)| ≤ B) →
        (∀ n (v : completedHilbert.E), ∀ᵐ k ∂volume,
          completedSectors.wave n (Y v) k =
            (g (newtonReadings r w k) : ℂ) • completedSectors.wave n v k) →
        NewtonSignedJet completedSectors c L f Y
          (fun z => g (fun j => newtonReading z L r (w j))) C := by
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨P, hP, coord⟩ := newton_read_joint c hK A₀
  obtain ⟨M, hM, bounds⟩ := newton_read_bounds hJ hg hR hB hP
  obtain ⟨F, hF, hessian⟩ := newton_read_hessian_form S c 320
  let C := max M (max ((d : ℝ) * M * P) ((d : ℝ)^2 * M * F * P^2))
  have hMC : M ≤ C := le_max_left _ _
  refine ⟨C, hM.trans hMC, ?_⟩
  intro L r κ hL hr hκ hScale w hw hW f hf hwf hSize hx Y hY bound wave
  have hL₀ := zero_lt_one.trans_le hL
  let V := (S.displacement (L • f)).trans (S.scaling L)
  let x (j : Fin d) := newtonReading f L r (w j)
  let u (j : Fin d) := Complex.I • weightAmp (newtonPulledWeight L r (w j)) f
  have each (j : Fin d) := coord hL₀ hr hκ hScale (hw j) (hW j) hf hwf hSize
  have hu (j : Fin d) : Amplitude (u j) := amplitude_smul _ (each j).1
  have huW (j : Fin d) (k : ℕ) := (each j).2.1 k
  have huN (j : Fin d) := (each j).2.2.1
  choose X A U stone graph real prices action using fun j => (each j).2.2.2
  obtain ⟨jet, apply⟩ := bounds x hx
  obtain ⟨Z, hZ⟩ := apply hL S V Y (fun _ k => newtonReadings r w k) A U hY bound
    prices action wave
  let D := newtonReadDirection g x u
  let T := newtonReadLayer g x U 1
  let Q := newtonReadLayer g x A 1 + newtonReadLayer g x U 2
  have hP₀ := zero_le_one.trans hP
  have hM₀ := zero_le_one.trans hM
  refine ⟨D, T, Q, Z, hZ.mono hMC, ?_, ?_⟩
  · refine ⟨newton_read_direction_amplitude g x u hu, ?_, ?_,
      newton_read_line S g x u U X stone graph hu, ?_⟩
    · intro k
      let N (j : Fin d) := normAmp (weightAmp (labelWeight k) (u j))
      have hn (j : Fin d) : 0 ≤ N j := Real.sqrt_nonneg _
      exact (newton_read_direction_weighted g x u k (Finset.sum_nonneg (fun j _ => hn j))
        hM₀ (jet 1 (by decide)) (fun j => huW j k)
        (fun j => Finset.single_le_sum (f := N) (fun i _ => hn i) (Finset.mem_univ j))).1
    · exact (newton_read_direction_weighted g x u 321 hP₀ hM₀ (jet 1 (by decide))
        (fun j => huW j 321) huN).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro h hh hhW
      refine newton_read_direction_derivative g hg hf hh L r w (fun j => (each j).1) ?_
      intro j
      obtain ⟨hm, hd, _⟩ := newton_pulled_weight (c := c) hL₀ hr (hw j) (hW j)
      exact (moving_amplitude_energy_domination hm (by positivity) hd hh
        (selectedReceiver_freeLabel hh (hhW 1))).1
  · intro v
    have hy : Graph (J.power (320 : ℕ)) v.val (movingCorePower J 320 v) :=
      movingCorePower_graph J 320 v
    have hz : Graph (J.power (((320 : ℕ) : ℝ) + (320 : ℕ))) v.val (movingCorePower J 640 v) := by
      simpa only [← Nat.cast_add] using movingCorePower_graph J (320+320) v
    have h := hessian g x hg hP₀ hM₀ (jet 2 (by decide)) u hu huW huN X stone U graph v hy hz
    simp only [Q, LinearMap.add_apply, Submodule.coe_add, inner_add_right, Complex.add_im,
      read_first_real g x A real, zero_add]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))

end QG.Scalar.Fields
