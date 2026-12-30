import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColour
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveTail

/-! Signed fractional active-energy propagation for the literal splitting rotation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private closingColour_exp_inverse_power from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourGraphs
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private colour_active_add_exterior colour_activeEnergy_value_nonneg
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem colour_band_vacuum_of_wave (S : Sectors H) {B : Set Space3} (hB : MeasurableSet B)
    (v : H.E) (hv : ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, k j ∈ B) → S.wave n v k = 0) :
    ((relativeEntry_countBandNumber B hB).spectral S).P (Iio 1) v = v := by
  let J := relativeEntry_countBandNumber B hB
  apply S.ext
  intro n
  filter_upwards [J.spectral_event S (Iio 1) measurableSet_Iio n v, hv n] with k hk hz
  rw [hk]
  by_cases ht : J.value n k ∈ Iio 1
  · rw [ite_eq_left ht]
  · rw [ite_eq_right ht]
    symm
    apply hz
    by_contra! hn
    have hJ : J.value n k = 0 := by simp [J, relativeEntry_countBandNumber, hn]
    exact ht (by rw [hJ]; norm_num)

set_option maxHeartbeats 1000000 in
/-- Fractional propagation on a whole-block union of a literal signed
colour. The one-leg and energy thresholds concern the chosen union.
The constants are uniform in the band and all exterior legs. -/
theorem sharp_signed_inner_colour_active_shell_of_limits {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) {A : ℝ}
    (U : Fin 2 → ℕ → ℕ → Op H) (W : Fin 2 → ℕ → ℝ → Unitary H H)
    (V : Fin 2 → ℝ → Unitary H H) :
    let r (j : ℕ) := (2 : ℝ)^(w.d+j)
    let ℓ (j : ℕ) := wickVertexDyadicStageLength (w.J j)
    let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
    (∀ i j n x y, ⟪x, U i j n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (w.I n) S (w.cap n) (w.F n) (D j) x y) →
    (∀ i M (t : ℝ) (v : H.E),
      let T (j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M,
        wickVertexDyadic_projectedShell S c.hbar (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
      Tendsto (fun j => NormedSpace.exp (((t : ℂ)*Complex.I) • T j) v) atTop (𝓝 (W i M t v))) →
    (∀ i (v : H.E), TendstoUniformly (fun M t => W i M (-t/c.hbar) v) (fun t => V i t v) atTop) →
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∃ B ≥ (1 : ℝ), ∀ N : ℕ, ∃ K > (0 : ℝ), ∀ᶠ d : ℝ in atTop,
        ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
        ∀ (Bₐ : Set ℝ) (hBₐ : MeasurableSet Bₐ),
          (∀ j : ℕ, Nat.sqrt (w.d+j) % 2 = i.val →
            wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
              {k | ‖k‖ ∈ Bₐ} ∨
            Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
              {k | ‖k‖ ∈ Bₐ}) →
        ∀ {l u : ℝ}, d^(9/10 : ℝ) ≤ l → l ≤ u → ∀ v : H.E,
          (∀ m, ∀ᵐ k ∂volume, (∃ j : Fin m, ‖k j‖ ∈ Bₐ ∧ A*d^(-14/100 : ℝ) < ‖k j‖) → S.wave m v k = 0) →
          let E := impulseActiveEnergy S c.hbar (hBₐ.preimage continuous_norm.measurable)
          E.P (Icc l u) v = v →
          ‖E.P (Iio (l/B)) (V i t v)‖ ≤ K/d^N * ‖v‖ ∧
            ‖E.P (Ioi (B*u)) (V i t v)‖ ≤ K/d^N * ‖v‖ := by
  intro r ℓ D hU hW hV
  have hInv (i : Fin 2) := splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i)
  obtain ⟨M,hM,hPrice⟩ := rareReturn_closing_colour_uniform_price w hd hcap
  obtain ⟨Q,hQ,hTail⟩ := colour_active_tail (H := H) C R hρ hρ₀ hρ₁ w
  let q := Real.exp (-(1/c.hbar*(Q*M)))
  let B := 4/q
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [c.quantum]))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB₁ : 1 ≤ B := (le_div_iff₀ hq).mpr (by linarith)
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  let a := 1/(4*w.C₁*B)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨hInv, B, hB₁, fun N => ?_⟩
  obtain ⟨K, hK, hDecay⟩ := closingColour_exp_inverse_power ha N
  refine ⟨K, hK, ?_⟩
  have hChoose := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    rareReturn_closing_colour_choose_blocks
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/200)).eventually_ge_atTop A
  filter_upwards [eventually_ge_atTop (1 : ℝ), hChoose, hGrow] with d hd₁ hdK hdA
  intro i t ht Bₐ hBₐ hSplit l u hl hlu v hvLeg E hv
  have hd₀ : 0 < d := zero_lt_one.trans_le hd₁
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,_,hku⟩ := hdK
  let k := if i = 0 then K₀ else K₁
  have hParity : k % 2 = i.val := by
    fin_cases i
    · simpa [k] using hK₀
    · simpa [k] using hK₁
  have hKle : k ≤ K₀ := by dsimp only [k]; split <;> omega
  have hScale : (2 : ℝ)^(k*k) ≤ d^(1/8 : ℝ) := by
    refine ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.mul_le_mul hKle hKle)).trans hku).trans_eq ?_
    rw [← Real.rpow_mul hd₀.le]
    norm_num
  let h := 6/(2 : ℝ)^(k*k)
  let θ := (2 : ℝ)^(k*k)/(4*w.C₁)
  let Bad := Bₐ ∩ Ioi h
  have hBad : MeasurableSet Bad := hBₐ.inter measurableSet_Ioi
  let J := relativeEntry_countBandNumber {p : Space3 | ‖p‖ ∈ Bad}
    (hBad.preimage continuous_norm.measurable)
  let P := (J.spectral S).P (Iio 1)
  have hP : IsStarProjection P := by
    refine ⟨?_, (J.spectral S).symm _ measurableSet_Iio⟩
    change (J.spectral S).P _ * (J.spectral S).P _ = _
    rw [← (J.spectral S).inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hCapLe : A*d^(-14/100 : ℝ) ≤ h := by
    calc
      _ ≤ d^(3/200 : ℝ)*d^(-14/100 : ℝ) :=
        mul_le_mul_of_nonneg_right hdA (Real.rpow_nonneg hd₀.le _)
      _ = d^(-1/8 : ℝ) := by rw [← Real.rpow_add hd₀]; norm_num
      _ = 1/d^(1/8 : ℝ) := by
        rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg hd₀.le]
        exact (one_div _).symm
      _ ≤ 6/d^(1/8 : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hScale
  have hvP : P v = v :=
    colour_band_vacuum_of_wave S (hBad.preimage continuous_norm.measurable) v fun m =>
      (hvLeg m).mono fun p hp ⟨j,hj⟩ => hp ⟨j,hj.1,hCapLe.trans_lt hj.2⟩
  let ann (j : ℕ) := wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j))
  let removed (j : ℕ) := Nat.sqrt (w.d+j) < k ∧ ann j ⊆ {p | ‖p‖ ∈ Bₐ}
  have hGap := rareReturn_closing_colour_radial_gap w hd i k hParity
  have hHard (j : ℕ) (hj : Nat.sqrt (w.d+j) % 2 = i.val) (hr : removed j) :
      ann j ⊆ {p | ‖p‖ ∈ Bad} :=
    fun _ hp => ⟨hr.2 hp, hGap.1 j hj hr.1 hp⟩
  have hSoft (j : ℕ) (hj : Nat.sqrt (w.d+j) % 2 = i.val) (hr : ¬ removed j) :
      Disjoint (ann j) {p | ‖p‖ ∈ Bad} := by
    rcases hSplit j hj with ha | ha
    · exact (hGap.2 j hj (le_of_not_gt fun hlt => hr ⟨hlt,ha⟩)).mono_right (fun _ hp => hp.2)
    · exact ha.mono_right (fun _ hp => hp.1)
  have hLate (j : ℕ) (_hj : Nat.sqrt (w.d+j) % 2 = i.val) (hr : ¬ removed j)
      (ha : ann j ⊆ {p | ‖p‖ ∈ Bₐ}) : k ≤ Nat.sqrt (w.d+j) :=
    le_of_not_gt fun hlt => hr ⟨hlt,ha⟩
  have hPres := (colour_band_vacuum_window C R ρ w S i removed
      hBad (U i) (W i) (V i) hHard hSoft (hU i) (hW i) (hV i)).1
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hStep : 2*θ*(2*w.C₁/(2 : ℝ)^(k*k)) ≤ 1 := by
    dsimp only [θ]
    have hPos : 0 < (2 : ℝ)^(k*k) := by positivity
    apply le_of_eq
    field_simp
    norm_num
  have hUpper (t' : ℝ) (ht' : t' = 1 ∨ t' = -1) (x y : ℝ) (z : H.E)
      (hzP : P z = z) (hz : E.P (Iic x) z = z) :
      ‖E.P (Ioi y) (V i t' z)‖ ≤ Real.exp (θ*(x-q*y))*‖z‖ := by
    have hh := hTail S i k hBₐ hBad removed (U i) (W i) (V i)
      hSplit hHard hSoft hLate (hU i) (hW i) (hV i) hM.le (fun j _ _ => hPrice j)
      (b := y) hθ hStep t' z hzP hz
    have habs : |t'/c.hbar| = 1/c.hbar := by
      rcases ht' with rfl | rfl <;>
        simp only [neg_div, abs_neg, abs_of_nonneg (by positivity [c.quantum] : 0 ≤ (1 : ℝ)/c.hbar)]
    rw [habs] at hh
    exact hh.trans_eq (by dsimp only [q]; ring_nf)
  have hComm (e : ℝ) (z : H.E) : E.P (Iio e) (P z) = P (E.P (Iio e) z) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S
      (impulseActiveObservable c.hbar (hBₐ.preimage continuous_norm.measurable)) J measurableSet_Iio measurableSet_Iio) z
  have hl₀ : 0 < l := (Real.rpow_pos_of_pos hd₀ _).trans_le hl
  have hOpp : (V i t).symm = V i (-t) := by
    rcases ht with rfl | rfl
    · exact hInv i
    · rw [← hInv i, LinearIsometryEquiv.symm_symm, neg_neg]
  have hNeg : -t = 1 ∨ -t = -1 := by rcases ht with rfl | rfl <;> norm_num
  have hBounds := sharp_colour_fractional_of_upper E P hP (V i t) (hPres t) hComm
    hθ hq hq₁ (hUpper t ht) (by rw [hOpp]; exact hUpper (-t) hNeg) hl₀ hlu hvP hv
  have hExp : Real.exp (-(θ*(l/B))) ≤ K/d^N := by
    have hBase : 1/(4*w.C₁) ≤ θ := by
      dsimp only [θ]
      exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
    have hPow : d^(1/16 : ℝ) ≤ l :=
      (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num)).trans hl
    have hMul : a*d^(1/16 : ℝ) ≤ θ*(l/B) := by
      calc
        _ = (1/(4*w.C₁)) * (d^(1/16 : ℝ)/B) := by dsimp only [a]; ring
        _ ≤ _ := mul_le_mul hBase (div_le_div_of_nonneg_right hPow hB.le) (by positivity) hθ
    calc
      _ ≤ Real.exp (-a*d^(1/16 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hMul])
      _ ≤ d^2 * Real.exp (-a*d^(1/16 : ℝ)) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ hd₁)
      _ ≤ _ := hDecay hd₀
  exact ⟨hBounds.1.trans (mul_le_mul_of_nonneg_right hExp (norm_nonneg _)),
    hBounds.2.trans (mul_le_mul_of_nonneg_right hExp (norm_nonneg _))⟩

theorem sharp_signed_inner_colour_active_shell {n : ℕ} (C : WickVertexCubeFamily n)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows n c) (hd : 25 ≤ w.d)
    (hcap : ∀ j, w.cap j ≤ 2*⌊((2 : ℝ)^(w.d+j))^2*(w.J j)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    {A : ℝ} (_hA : 0 ≤ A) :
    ∃ V : Fin 2 → ℝ → Unitary H H, Z = (V 0 1).trans (V 1 1) ∧
      (∀ i, (V i 1).symm = V i (-1)) ∧
      ∃ B ≥ (1 : ℝ), ∀ N : ℕ, ∃ K > (0 : ℝ), ∀ᶠ d : ℝ in atTop,
        ∀ (i : Fin 2) (t : ℝ), t = 1 ∨ t = -1 →
        ∀ (Bₐ : Set ℝ) (hBₐ : MeasurableSet Bₐ),
          (∀ j : ℕ, Nat.sqrt (w.d+j) % 2 = i.val →
            wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)) ⊆
              {k | ‖k‖ ∈ Bₐ} ∨
            Disjoint (wickVertexDyadic_annulus ((2 : ℝ)^(w.d+j)) (wickVertexDyadicStageLength (w.J j)))
              {k | ‖k‖ ∈ Bₐ}) →
        ∀ {l u : ℝ}, d^(9/10 : ℝ) ≤ l → l ≤ u → ∀ v : H.E,
          (∀ m, ∀ᵐ k ∂volume, (∃ j : Fin m, ‖k j‖ ∈ Bₐ ∧ A*d^(-14/100 : ℝ) < ‖k j‖) → S.wave m v k = 0) →
          let E := impulseActiveEnergy S c.hbar (hBₐ.preimage continuous_norm.measurable)
          E.P (Icc l u) v = v →
          ‖E.P (Iio (l/B)) (V i t v)‖ ≤ K/d^N * ‖v‖ ∧
            ‖E.P (Ioi (B*u)) (V i t v)‖ ≤ K/d^N * ‖v‖ := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  exact ⟨V, rfl, sharp_signed_inner_colour_active_shell_of_limits C R hρ hρ₀ hρ₁ w hd hcap
    S (A := A) U W V hU hW hV⟩

/-- A total-energy interval and an exterior upper bound induce the
corresponding active-energy interval on the same column. -/
theorem colour_active_shell_of_total (S : Sectors H) {ħ l u b : ℝ} (hħ : 0 ≤ ħ)
    {A : Set Space3} (hA : MeasurableSet A) (v : H.E)
    (hTotal : (S.fock ħ).energy.P (Icc l u) v = v)
    (hExterior : (impulseActiveEnergy S ħ hA.compl).P (Iic b) v = v) :
    (impulseActiveEnergy S ħ hA).P (Icc (l-b) u) v = v := by
  let E := impulseActiveObservable ħ hA
  let O := impulseActiveObservable ħ hA.compl
  apply S.ext
  intro m
  have hT := (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Icc l u)
    (measurable_fst measurableSet_Icc) m v
  change ∀ᵐ k ∂volume, S.wave m ((S.fock ħ).energy.P (Icc l u) v) k = _ at hT
  have hO := O.spectral_event S (Iic b) measurableSet_Iic m v
  change (O.spectral S).P (Iic b) v = v at hExterior
  rw [hTotal] at hT
  rw [hExterior] at hO
  filter_upwards [E.spectral_event S (Icc (l-b) u) measurableSet_Icc m v, hT, hO]
    with k hE hTk hOk
  change S.wave m ((E.spectral S).P (Icc (l-b) u) v) k = S.wave m v k
  rw [hE]
  by_cases ht : (freeTotal ħ k).1 ∈ Icc l u
  · by_cases ho : O.value m k ∈ Iic b
    · have hAdd : E.value m k + O.value m k = (freeTotal ħ k).1 :=
        colour_active_add_exterior ħ hA m k
      have hNonneg : 0 ≤ O.value m k := colour_activeEnergy_value_nonneg hħ hA.compl m k
      have hMem : E.value m k ∈ Icc (l-b) u :=
        ⟨by linarith [ht.1, show O.value m k ≤ b from ho], by linarith [ht.2]⟩
      rw [ite_eq_left hMem]
    · rw [ite_eq_right ho] at hOk
      simp [hOk]
  · have ht' : (ShellObservable.charge ħ).value m k ∉ Prod.fst ⁻¹' Icc l u := ht
    rw [ite_eq_right ht'] at hTk
    simp [hTk]

end QG.Scalar.Dynamics.Radiation
