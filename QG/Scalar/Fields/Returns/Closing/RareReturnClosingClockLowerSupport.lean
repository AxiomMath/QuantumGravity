import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourScales
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourIncident
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftWindow
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice

/-! Exact one-leg support on the low-incident contribution after both colours. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Scattering QG.Spectral
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice

private theorem closing_lower_choose_blocks {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᶠ L : ℝ in atTop, ∃ K₀ K₁ : ℕ, K₀ % 2 = 0 ∧ K₁ % 2 = 1 ∧ K₁ ≤ K₀ ∧
      L^(1-3*ε) ≤ (2 : ℝ)^(K₁*K₁) ∧ (2 : ℝ)^(K₀*K₀) ≤ L^(1-ε) := by
  have hGrow : Tendsto (fun L : ℝ => L^(1-ε)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hε₁)
  obtain ⟨m, hm⟩ := exists_nat_ge (3/ε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrow.eventually_ge_atTop ((2 : ℝ)^(m*m)),
    hGrow.eventually_ge_atTop ((2 : ℝ)^64)] with L hL hLarge hLarge₈
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    (Real.one_le_rpow hL (sub_nonneg.mpr hε₁.le)) (by norm_num : (1 : ℝ) < 2)
  have hN {a : ℕ} (ha : (2 : ℝ)^a ≤ L^(1-ε)) : a ≤ n := by
    by_contra! h
    exact (hn'.trans_le (pow_le_pow_right₀ (by norm_num) (show n+1 ≤ a by omega))).not_ge ha
  let k := Nat.sqrt n
  let K₀ := k - k % 2
  let K₁ := K₀ - 1
  have hk : m ≤ k := Nat.le_sqrt'.mpr (by simpa only [pow_two] using hN hLarge)
  have hk₈ : 8 ≤ k := Nat.le_sqrt'.mpr (by simpa using hN hLarge₈)
  have hEven : K₀ % 2 = 0 := by dsimp only [K₀]; omega
  have hOdd : K₁ % 2 = 1 := by dsimp only [K₀,K₁] at *; omega
  have hK : k ≤ K₁+2 := by dsimp only [K₀,K₁] at *; omega
  have hUp : K₀*K₀ ≤ n := (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
    (by simpa only [k,pow_two] using Nat.sqrt_le' n)
  refine ⟨K₀,K₁,hEven,hOdd,Nat.sub_le _ _, ?_,
    (pow_le_pow_right₀ (by norm_num) hUp).trans hn⟩
  have hkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK' : (k : ℝ) ≤ (K₁ : ℝ)+2 := by exact_mod_cast hK
  have hεk : 3 ≤ ε*(k : ℝ) := by
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp (hm.trans hkR)
  have hLin : (1-ε)*((k : ℝ)+1) ≤ (K₁ : ℝ) := by nlinarith only [hεk, hK', hε.le]
  have hnR : (n : ℝ)+1 ≤ ((k : ℝ)+1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n))
  have hExp : ((n : ℝ)+1)*(1-ε)^2 ≤ (K₁ : ℝ)*(K₁ : ℝ) := by
    calc
      _ ≤ ((k : ℝ)+1)^2*(1-ε)^2 := mul_le_mul_of_nonneg_right hnR (sq_nonneg _)
      _ = ((1-ε)*((k : ℝ)+1))^2 := by ring
      _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_left₀ (by positivity [sub_pos.mpr hε₁]) hLin _
  calc
    _ ≤ (L^(1-ε))^((1-ε)^(2 : ℕ)) := by
      rw [← Real.rpow_mul hL₀.le]
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith only [mul_nonneg (sq_nonneg ε) (show 0 ≤ 3-ε by linarith)]
    _ ≤ ((2 : ℝ)^(n+1))^((1-ε)^(2 : ℕ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hn'.le (sq_nonneg _)
    _ ≤ _ := by
      calc
        _ = ((2 : ℝ)^((n : ℝ)+1))^((1-ε)^(2 : ℕ)) := by
          rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        _ = (2 : ℝ)^(((n : ℝ)+1)*(1-ε)^(2 : ℕ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
        _ ≤ _ := by
          conv_rhs => rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by exact_mod_cast hExp)

private theorem closing_lower_incident_upper {δ M ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 2*(1+M)*rareReturn_annularLog δ L/L ≤ 6/L^(1-ε) := by
  have hOne (L : ℝ) : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
  have hLog : subpower atTop id (rareReturn_annularLog δ) 0 := by
    simpa only [one_mul,max_eq_right (hOne _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hGrow : Tendsto (fun L : ℝ => L^(ε/2)) atTop atTop := tendsto_rpow_atTop (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLog (ε/2) (half_pos hε),
    hGrow.eventually_ge_atTop (2*(1+M))] with L hL hLog hM
  simp only [id_eq, zero_add, abs_of_nonneg (zero_le_one.trans (hOne _))] at hLog
  have he : L^ε/L = (L^(1-ε))⁻¹ := by
    conv_lhs => arg 2; rw [← Real.rpow_one L]
    rw [← Real.rpow_sub hL, ← Real.rpow_neg hL.le]
    congr 1
    ring
  calc
    _ ≤ (L^(ε/2)*L^(ε/2))/L := div_le_div_of_nonneg_right
      (mul_le_mul hM hLog (zero_le_one.trans (hOne _)) (Real.rpow_nonneg hL.le _)) hL.le
    _ = 1/L^(1-ε) := by rw [← Real.rpow_add hL, add_halves, he, one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hL.le _)

variable {c : Constants} {H : Hilbert}
local instance closingLowerRat : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

/-- The literal two-colour rotation preserves a soft one-leg ceiling
of size (L^{-1+eta}) on the low incident contribution. This is an
exact wave-support assertion after any subsequent laboratory energy cap. -/
theorem rareReturn_closing_colour_lower_one_leg {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M η : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
      (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) →
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ b σ d b₀ : ℝ,
      let E := (S.fock c.hbar).energy
      let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
      let v := E.P (Iic d) ((S.fock c.hbar).free σ r)
      ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, L^(-1+η) < ‖k j‖) →
        S.wave n (E.P (Iic b₀) (Z v)) k = 0 := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  let ε := η/4
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε < 1 := by dsimp only [ε]; linarith
  have hGrow : Tendsto (fun L : ℝ => L^ε) atTop atTop := tendsto_rpow_atTop hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), closing_lower_choose_blocks hε hε₁,
    closing_lower_incident_upper (M := M) hδ hε, hGrow.eventually_ge_atTop 6]
    with L hL hChoose hIncident hSix
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,hLower,hUpper⟩ := hChoose
  intro B g hg hBand opening hOpening b σ d b₀ E r v n
  let h (K : ℕ) := 6/(2 : ℝ)^(K*K)
  let band (K : ℕ) := {k : Space3 | ‖k‖ ∈ Ioi (h K)}
  have hMeas (K : ℕ) : MeasurableSet (band K) := measurableSet_Ioi.preimage continuous_norm.measurable
  let N (K : ℕ) := relativeEntry_countBandNumber (band K) (hMeas K)
  let P (K : ℕ) := ((N K).spectral S).P (Iio 1)
  have hVacu : P K₀ v = v := (rareReturn_closing_colour_incident_vacuum A S B hδ hM hL
    hg hBand hOpening (hIncident.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hUpper)) b σ d).1
  have hSub : band K₁ ⊆ band K₀ := by
    have hr : h K₀ ≤ h K₁ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest))
    exact fun _ hk => hr.trans_lt hk
  have hGap₀ := rareReturn_closing_colour_radial_gap w hd 0 K₀ hK₀
  have hGap₁ := rareReturn_closing_colour_radial_gap w hd 1 K₁ hK₁
  have hPres₀ := (rareReturn_closing_colour_soft_window C R ρ w S 0 K₀ measurableSet_Ioi
    (U 0) (W 0) (V 0) hGap₀.1 hGap₀.2 (hU 0) (hW 0) (hV 0)).1 1 v
  have hPres₁ := (rareReturn_closing_colour_soft_window C R ρ w S 1 K₁ measurableSet_Ioi
    (U 1) (W 1) (V 1) hGap₁.1 hGap₁.2 (hU 1) (hW 1) (hV 1)).1 1 (V 0 1 v)
  have hFix₀ : P K₀ (V 0 1 v) = V 0 1 v := hPres₀.trans (congrArg (V 0 1) hVacu)
  have hAbsorb : P K₁ (P K₀ (V 0 1 v)) = P K₀ (V 0 1 v) :=
    DFunLike.congr_fun (wickVertexDyadic_annularVacuum_absorb S (hMeas K₁) (hMeas K₀) hSub).1 (V 0 1 v)
  rw [hFix₀] at hAbsorb
  let u := V 1 1 (V 0 1 v)
  have hu : P K₁ u = u := hPres₁.trans (congrArg (V 1 1) hAbsorb)
  let z := E.P (Iic b₀) u
  have hz : P K₁ z = z := by
    change ((N K₁).spectral S).P (Iio 1) (E.P (Iic b₀) u) = z
    rw [← boundedInd _ measurableSet_Iio, ← boundedInd E measurableSet_Iic]
    rw [wickVertexDyadic_energyShell_commute S c.hbar (N K₁) (indBB measurableSet_Iio)
      (indBB measurableSet_Iic), boundedInd _ measurableSet_Iio]
    change E.bounded (ind (Iic b₀)) (P K₁ u) = z
    rw [hu, boundedInd E measurableSet_Iic]
  have hCeiling : h K₁ ≤ L^(-1+η) := by
    calc
      _ ≤ L^ε / (2 : ℝ)^(K₁*K₁) :=
        div_le_div_of_nonneg_right hSix (by positivity)
      _ ≤ L^ε / L^(1-3*ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le _) (Real.rpow_pos_of_pos hL _) hLower
      _ = _ := by rw [← Real.rpow_sub hL]; congr 1; dsimp only [ε]; ring
  change ∀ᵐ k ∂volume, (∃ j : Fin n, L^(-1+η) < ‖k j‖) → S.wave n z k = 0
  filter_upwards [(N K₁).spectral_event S (Iio 1) measurableSet_Iio n z] with k hk ⟨j,hj⟩
  have hjBand : k j ∈ band K₁ := hCeiling.trans_lt hj
  have hCount : 1 ≤ (N K₁).value n k := by
    change 1 ≤ ∑ i : Fin n, if k i ∈ band K₁ then (1 : ℝ) else 0
    have hSum := Finset.single_le_sum
      (f := fun i : Fin n => if k i ∈ band K₁ then (1 : ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
    simpa only [ite_eq_left hjBand] using hSum
  rw [show ((N K₁).spectral S).P (Iio 1) z = z from hz,
    ite_eq_right (show (N K₁).value n k ∉ Iio (1 : ℝ) from not_lt.mpr hCount)] at hk
  exact hk

/-- Below the outer floor, the cap erases the installed outer factor.
The incident projection lies in the prefix identity interval. On
that contribution the literal dressed remainder thus has soft legs
and lies in the strict lower radial interval. -/
theorem rareReturn_closing_dressed_lower_one_leg {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (S : Sectors H) (Z P O : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M η : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hη : 0 < η) (hη₁ : η < 1)
    {d dMax b₀ edge : ℝ} (hdMax : d ≤ dMax) (hb₀ : b₀ < edge)
    (hPrefix : ∀ v, (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v)
    (hOuter : ∀ v, (S.fock c.hbar).energy.P (Iic b₀) v = v → O v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
      (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) →
      let g := L • dilate L f
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ b T σ : ℝ,
      let E := (S.fock c.hbar).energy
      let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
      let v := E.P (Iic d) ((S.fock c.hbar).free (L*T*σ) r)
      let z := E.P (Iic b₀) (O (Z (P v)))
      E.P (Iio edge) z = z ∧
        ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, L^(-1+η) < ‖k i‖) → S.wave n z k = 0 := by
  let E := (S.fock c.hbar).energy
  have hCapOuter (u : H.E) : E.P (Iic b₀) (O u) = E.P (Iic b₀) u := by
    let J := E.P (Iic b₀)
    have hJ : J.adjoint = J := (E.symm _ measurableSet_Iic).adjoint_eq
    have hFix (q : H.E) : J (J q) = J q := by
      change (J * J) q = J q
      rw [show J = E.P (Iic b₀) from rfl, ← E.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_self]
    apply ext_inner_left ℂ
    intro q
    rw [← J.adjoint_inner_left, hJ, ← J.adjoint_inner_left, hJ]
    have hInner := O.inner_map_map (J q) u
    rw [hOuter (J q) (hFix q)] at hInner
    exact hInner
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    rareReturn_closing_colour_lower_one_leg C R w hd S Z hZ A hδ hM hη hη₁]
    with L hL hSoft
  intro B f hf hBand g opening hOpening b T σ E' r v z
  obtain ⟨hg, hgBand, _⟩ := scaled_annular_label hL hf hBand (le_refl (normAmp f))
  have hPrefixFix : E.P (Iic dMax) v = v :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E hdMax).1 ((S.fock c.hbar).free (L*T*σ) r)
  have hz : z = E.P (Iic b₀) (Z v) := by
    change E.P (Iic b₀) (O (Z (P v))) = _
    rw [hPrefix v hPrefixFix, hCapOuter]
  constructor
  · change E.P (Iio edge) z = z
    rw [hz]
    change (E.P (Iio edge) * E.P (Iic b₀)) (Z v) = _
    have hSub : Iic b₀ ⊆ Iio edge := fun _ ht => mem_Iio.mpr ((mem_Iic.mp ht).trans_lt hb₀)
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub]
  · rw [hz]
    exact hSoft B hg hgBand hOpening b (L*T*σ) d b₀

end QG.Scalar.Fields
