import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionScale

/-! The clipped commutator of the translated colour prefix on the pulse region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false

variable {H : Hilbert} {N : ℕ} {c : Constants}

set_option maxHeartbeats 1600000 in
/-- The translated quadratic is symmetric and its clipped commutator has
coefficient one at every sufficiently large dilation, for both colours and
uniformly over the prefix length and the clipping height. -/
theorem idealColourFinite_moving_prefix_power_quadratic_commutator
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) {B₀ : ℕ → Op H}
    (hB₀ : PulseContacts P R ρ w S B₀) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n))
    (q p : ℕ) (hq : 1 ≤ q) {δ F : ℝ} (hδ : 0 < δ) (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ (i : Fin 2) (M : ℕ)
      (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E),
      (∀ v : (idealColourEnergyPower S c).domain,
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (v : H.E)) atTop (𝓝 (U v))) →
      ∀ {b : ℝ}, |b| ≤ L^(-δ) → ∀ {X : Amp} (hX : Amplitude X)
      (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
      (∀ k ∉ pulseRegion L p, X k = 0) → normAmp X ≤ F*L*|b| →
      let Q := idealColourQuadratic S c U hX hXW
      (∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ) ∧
      ∀ {d : ℝ}, 0 ≤ d →
        let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
        ∀ (hWDom : ∀ v : (idealColourEnergyPower S c).domain, W (v : H.E) ∈
            (idealColourEnergyPower S c).domain)
          (v : (idealColourEnergyPower S c).domain),
        ‖W (Q v) - Q ⟨W (v : H.E), hWDom v⟩‖ ≤ (L⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖ := by
  obtain ⟨T, K, hK, hT, hBand⟩ := pulse_contact_bands P R hρ hρ₀ hρ₁ w S hB₀ V hV
  obtain ⟨K', hK', hComm⟩ := pulse_banded_clipped_commutator q hq
    (pulseShellWidth w) (pulseShellWidth_one w)
  let G (L : ℝ) := (K'*K*F) * (pulsePrefixPrice L p * pulseWidth L^((p+1)*q))
  have hG : subpower atTop id G 0 := radialSubpower_mul (radialSubpower_const _)
    (radialSubpower_mul (pulsePrefixPrice_subpower p) (pulseWidth_pow ((p+1)*q)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), pulseWidth_eventually p,
    hG δ hδ] with L hL hSize hSmall
  intro i M U hU b hb X hX hXW hSupp hNorm Q
  let J := wickVertexDyadic_colourBlockPrefix w.d i M
  let Qn (n : ℕ) := idealColourQuadratic S c (T n) hX hXW
  have hQ : Q = ∑ n ∈ J, Qn n := by
    dsimp only [Q, J, Qn]
    rw [← idealColourShell_sum_eq_prefix w S V T hT i M U hU, idealColourQuadratic_sum]
  have hBn (n : ℕ) : PulseQuadraticBand S c (Qn n) (idealColourCutRadius w n)
      (pulseShellWidth w) (K * pulseShellCost w n X) :=
    (hBand n).2.2.2 hX hXW
  constructor
  · intro u v
    rw [hQ, LinearMap.sum_apply, LinearMap.sum_apply, inner_sum, sum_inner]
    exact Finset.sum_congr rfl fun n _ => (hBn n).symmetric u v
  intro d hd W hWDom v
  let vw : (idealColourEnergyPower S c).domain := ⟨W (v : H.E), hWDom v⟩
  let J' := J.filter fun n => (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty
  let A (n : ℕ) := wickVertexDyadicStageLength (w.J n)^122 * (idealColourCutRadius w n)⁻¹
  let H₀ := pulseWidth L ^ ((p+1)*q)
  let B := (L⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPW : 1 ≤ pulseWidth L := pulseWidth_one hL
  have hH₀ : 1 ≤ H₀ := one_le_pow₀ hPW
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hx : 0 ≤ normAmp X := Real.sqrt_nonneg _
  have hA (n : ℕ) : 0 ≤ A n := by
    dsimp only [A]
    positivity [idealColourCut_radius_one w n, (idealColourCut_stage w n).1]
  have hJI : J' ⊆ pulseIndices w L p i := by
    intro n hn
    obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
    have h := (pulseRegion_shell w hL hSize he).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2, he⟩
    exact Nat.lt_iff_add_one_le.mpr (Nat.le_floor (by simpa using h))
  have hShell (n : ℕ) : ‖W (Qn n v) - Qn n vw‖ ≤ K'*(K*pulseShellCost w n X) *
      (((idealColourCutRadius w n)⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := by
    let h := hBn n
    obtain ⟨_, hCom⟩ := hComm (Qn n) h.graph h.radius
      (div_lt_div_of_pos_right (sub_lt_self _ zero_lt_one) h.radius) h.nonneg
      h.symmetric h.transfer h.cap (pow_nonneg hd q) v
    exact hCom
  have hDead : ∀ n ∈ J, n ∉ J' → ‖W (Qn n v) - Qn n vw‖ = 0 := by
    intro n hn hn'
    have he : ¬ (idealColourLocalRegion w n ∩ pulseRegion L p).Nonempty :=
      fun he => hn' (Finset.mem_filter.mpr ⟨hn,he⟩)
    exact le_antisymm ((hShell n).trans_eq (by
      simp [pulseShellCost, pulseRegion_unused hSupp he, normAmp_zero])) (norm_nonneg _)
  have hLive (n : ℕ) (hn : n ∈ J') :
      ‖W (Qn n v) - Qn n vw‖ ≤ (K'*K) * A n * normAmp X * (H₀*B) := by
    have he := (Finset.mem_filter.mp hn).2
    have hr : 0 < idealColourCutRadius w n := zero_lt_one.trans_le (idealColourCut_radius_one w n)
    have hRad := (pulseRegion_shell w hL hSize he).2.2.2.1
    have hPow : ((idealColourCutRadius w n)⁻¹)^q ≤ H₀ * (L⁻¹)^q := by
      have hInv : (idealColourCutRadius w n)⁻¹ ≤ pulseWidth L^(p+1)*L⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hL₀, mul_comm, ← div_eq_mul_inv]
        exact hRad
      simpa only [mul_pow, ← pow_mul, H₀] using pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hInv q
    have hWeight : ((idealColourCutRadius w n)⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖ ≤ H₀*B := by
      dsimp only [B]
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hPow (norm_nonneg _))
        (le_mul_of_one_le_left (norm_nonneg _) hH₀)
    calc
      _ ≤ K'*(K*pulseShellCost w n X) *
          (((idealColourCutRadius w n)⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := hShell n
      _ ≤ K'*(K*(A n * normAmp X)) * (H₀*B) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pulseLocal_norm w n hX) (hA n)) hK) hK'
        · exact hWeight
        · positivity
        · exact mul_nonneg hK' (mul_nonneg hK (mul_nonneg (hA n) hx))
      _ = _ := by ring
  have hRate : (∑ n ∈ J', A n) ≤ pulsePrefixPrice L p / L := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hJI (fun n _ _ => hA n)).trans
      (pulseIndices_rate w hL hSize i)
  have hG₀ : 0 ≤ G L := mul_nonneg (mul_nonneg (mul_nonneg hK' hK) hF)
    (mul_nonneg (zero_le_one.trans (pulsePrefixPrice_one hL p)) (zero_le_one.trans hH₀))
  change ‖W (Q v) - Q vw‖ ≤ B
  rw [hQ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ J, ‖W (Qn n v) - Qn n vw‖ := norm_sum_le _ _
    _ = ∑ n ∈ J', ‖W (Qn n v) - Qn n vw‖ :=
      (Finset.sum_subset (Finset.filter_subset _ _) hDead).symm
    _ ≤ ∑ n ∈ J', (K'*K) * A n * normAmp X * (H₀*B) := Finset.sum_le_sum hLive
    _ = (K'*K) * (∑ n ∈ J', A n) * normAmp X * (H₀*B) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (K'*K) * (pulsePrefixPrice L p / L) * (F*L*|b|) * (H₀*B) := by
      have hPrice : 0 ≤ pulsePrefixPrice L p / L :=
        div_nonneg (zero_le_one.trans (pulsePrefixPrice_one hL p)) hL₀.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hRate (mul_nonneg hK' hK)) hNorm hx
          (mul_nonneg (mul_nonneg hK' hK) hPrice))
        (mul_nonneg (zero_le_one.trans hH₀) hB)
    _ = (G L * |b|)*B := by
      calc
        _ = (K'*K*F) * ((pulsePrefixPrice L p / L) * L) * |b| * (H₀*B) := by ring
        _ = _ := by
          rw [div_mul_cancel₀ _ hL₀.ne']
          dsimp only [G, H₀]
          ring
    _ ≤ B := by
      have hSmall' : G L ≤ L^δ := by simpa only [id_eq, zero_add, abs_of_nonneg hG₀] using hSmall
      have hb' : G L * |b| ≤ 1 := calc
        _ ≤ L^δ * L^(-δ) := mul_le_mul hSmall' hb (abs_nonneg _) (by positivity)
        _ = 1 := by rw [← Real.rpow_add hL₀, add_neg_cancel, Real.rpow_zero]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb' hB

end QG.Scalar.Dynamics.Radiation
