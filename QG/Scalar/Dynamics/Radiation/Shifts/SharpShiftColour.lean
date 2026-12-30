import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftTail
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourScales
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourGraphs

/-! Two-sided fractional propagation through one literal signed colour. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private outgoing_leg_cap from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private closingColour_exp_inverse_power from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourGraphs
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem colour_window_inter {X : Type} [MeasurableSpace X] (E : Spectral H X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : B ⊆ A) (v : H.E) :
    E.P A (E.P B v) = E.P B v := by
  change (E.P A * E.P B) v = _
  rw [← E.inter A B hA hB, inter_eq_right.mpr h]

/-- Apply the upper tail for the opposite orientation to a proposed low
output, first projected to the same invariant soft window. -/
theorem sharp_colour_fractional_of_upper (E : Spectrum H) (P : Op H)
    (hP : IsStarProjection P) (U : Unitary H H)
    (hPU : ∀ v, P (U v) = U (P v))
    (hLowComm : ∀ a v, E.P (Iio a) (P v) = P (E.P (Iio a) v))
    {θ q : ℝ} (hθ : 0 ≤ θ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hUpper : ∀ a b v, P v = v → E.P (Iic a) v = v →
      ‖E.P (Ioi b) (U v)‖ ≤ Real.exp (θ*(a-q*b))*‖v‖)
    (hAdjUpper : ∀ a b v, P v = v → E.P (Iic a) v = v →
      ‖E.P (Ioi b) (U.symm v)‖ ≤ Real.exp (θ*(a-q*b))*‖v‖)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) {v : H.E}
    (hvP : P v = v) (hv : E.P (Icc l u) v = v) :
    let C := 4/q
    ‖E.P (Iio (l/C)) (U v)‖ ≤ Real.exp (-(θ*(l/C)))*‖v‖ ∧
      ‖E.P (Ioi (C*u)) (U v)‖ ≤ Real.exp (-(θ*(l/C)))*‖v‖ := by
  intro C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := (le_div_iff₀ hq).mpr (by linarith)
  have hProd : q*C = 4 := by dsimp only [C]; field_simp
  have hRate : q*(l/2) = 2*(l/C) := by dsimp only [C]; field_simp; ring
  have hH : E.P (Ioi (l/2)) v = v := by
    rw [← hv, colour_window_inter E measurableSet_Ioi measurableSet_Icc
      (fun e he => lt_of_lt_of_le (show l/2 < l by linarith) he.1)]
  have hU : E.P (Iic u) v = v := by
    rw [← hv, colour_window_inter E measurableSet_Iic measurableSet_Icc (fun _ he => he.2)]
  let L := E.P (Iio (l/C))
  let Q := E.P (Ioi (l/2))
  let T := Q.comp ((unitaryOp U.symm).comp (P.comp L))
  let ε := Real.exp (-(θ*(l/C)))
  have hT : ‖T‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _)
    intro w
    let z := P (L w)
    have hzP : P z = z := DFunLike.congr_fun hP.isIdempotentElem.eq (L w)
    have hzL : E.P (Iic (l/C)) z = z := by
      have hz : L z = z := by
        change L (P (L w)) = P (L w)
        rw [hLowComm, colour_window_inter E measurableSet_Iio measurableSet_Iio Subset.rfl]
      rw [← hz, colour_window_inter E measurableSet_Iic measurableSet_Iio Iio_subset_Iic_self]
    have hzN : ‖z‖ ≤ ‖w‖ := by
      exact ((P.le_of_opNorm_le hP.norm_le (L w)).trans_eq (one_mul _)).trans
        ((fromSpectral E).toEvents.contract measurableSet_Iio w)
    have ht := hAdjUpper (l/C) (l/2) z hzP hzL
    rw [hRate, show θ*(l/C-2*(l/C)) = -(θ*(l/C)) by ring] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hzN (Real.exp_nonneg _))
  have hAdj : T.adjoint = L.comp (P.comp ((unitaryOp U).comp Q)) := by
    simp only [T, ContinuousLinearMap.adjoint_comp, (E.symm _ measurableSet_Ioi).adjoint_eq,
      (E.symm _ measurableSet_Iio).adjoint_eq, hP.isSelfAdjoint.adjoint_eq,
      show (unitaryOp U.symm).adjoint = unitaryOp U from U.symm.adjoint_eq_symm,
      ContinuousLinearMap.comp_assoc, L, Q]
  have hAdjV : T.adjoint v = L (U v) := by
    rw [hAdj]
    change L (P (U (Q v))) = L (U v)
    rw [show Q v = v from hH, hPU, hvP]
  refine ⟨?_, ?_⟩
  · rw [← hAdjV]
    exact (T.adjoint.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _))
  · refine (hUpper u (C*u) v hvP hU).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← mul_assoc q C u, hProd]
    apply Real.exp_le_exp.mpr
    have hh : l/C ≤ l := (div_le_iff₀ hC).mpr (le_mul_of_one_le_right hl.le hC₁)
    have h := mul_le_mul_of_nonneg_left (show u-4*u ≤ -(l/C) by linarith) hθ
    linarith only [h]

/-- Separate upper and lower escape bounds, for both signed time-one
operators from the literal rotation. The ratio is fixed before the tail
order, filling parameter, and both energy endpoints. The one-leg ceiling
is in momentum units, allowing any fixed conversion factor. -/
theorem sharp_signed_inner_colour_shell {n : ℕ} (C : WickVertexCubeFamily n)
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
        ∀ {l u : ℝ}, d^(9/10 : ℝ) ≤ l → l ≤ u → ∀ v : H.E,
          (∀ m, ∀ᵐ k ∂volume, (∃ j : Fin m, A*d^(-14/100 : ℝ) < ‖k j‖) → S.wave m v k = 0) →
          let E := (S.fock c.hbar).energy
          E.P (Icc l u) v = v →
          ‖E.P (Iio (l/B)) (V i t v)‖ ≤ K/d^N * ‖v‖ ∧
            ‖E.P (Ioi (B*u)) (V i t v)‖ ≤ K/d^N * ‖v‖ := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  have hInv (i : Fin 2) := splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i)
  obtain ⟨M,hM,hPrice⟩ := rareReturn_closing_colour_uniform_price w hd hcap
  obtain ⟨Q,hQ,hTail⟩ := rareReturn_closing_colour_soft_tail (H := H) C R hρ hρ₀ hρ₁ w
  let q := Real.exp (-(1/c.hbar*(Q*M)))
  let B := 4/q
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [c.quantum]))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB₁ : 1 ≤ B := (le_div_iff₀ hq).mpr (by linarith)
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  let a := 1/(4*w.C₁*B)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨V, rfl, hInv, B, hB₁, fun N => ?_⟩
  obtain ⟨K, hK, hDecay⟩ := closingColour_exp_inverse_power ha N
  refine ⟨K, hK, ?_⟩
  have hChoose := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually
    rareReturn_closing_colour_choose_blocks
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/200)).eventually_ge_atTop A
  filter_upwards [eventually_ge_atTop (1 : ℝ), hChoose, hGrow] with d hd₁ hdK hdA
  intro i t ht l u hl hlu v hvLeg E hv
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
  let J := relativeEntry_countBandNumber {p : Space3 | ‖p‖ ∈ Ioi h}
    (measurableSet_Ioi.preimage continuous_norm.measurable)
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
  have hvP : P v = v := (outgoing_leg_cap S h v).mpr fun m =>
    (hvLeg m).mono fun p hp ⟨j,hj⟩ => hp ⟨j,hCapLe.trans_lt hj⟩
  have hGap := rareReturn_closing_colour_radial_gap w hd i k hParity
  have hPres := (rareReturn_closing_colour_soft_window C R ρ w S i k
      (B := Ioi h) measurableSet_Ioi (U i) (W i) (V i)
      hGap.1 hGap.2 (hU i) (hW i) (hV i)).1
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
    have hh := hTail S i k (B := Ioi h) measurableSet_Ioi (U i) (W i) (V i)
      hGap.1 hGap.2 (hU i) (hW i) (hV i) hM.le (fun j _ _ => hPrice j)
      (b := y) hθ hStep t' z hzP hz
    have habs : |t'/c.hbar| = 1/c.hbar := by
      rcases ht' with rfl | rfl <;>
        simp only [neg_div, abs_neg, abs_of_nonneg (by positivity [c.quantum] : 0 ≤ (1 : ℝ)/c.hbar)]
    rw [habs] at hh
    exact hh.trans_eq (by dsimp only [q]; ring_nf)
  have hComm (e : ℝ) (z : H.E) : E.P (Iio e) (P z) = P (E.P (Iio e) z) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      J (measurable_fst measurableSet_Iio) measurableSet_Iio) z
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

end QG.Scalar.Dynamics.Radiation
