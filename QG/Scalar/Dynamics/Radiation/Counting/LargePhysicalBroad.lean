import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalGradient

/-! Raw charge of the broad reference column at the common fitted centre. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open private amp_of_labelWeight_one rms_raw_coordinate_graph
  from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

variable {c : Constants} {x : Realized c}

private theorem broad_charge_price {L b B K M Z : ℝ}
    (hL : 1 ≤ L) (hb : |b| ≤ 1) (hB : 0 ≤ B) (hBK : B ≤ K) (hK : 1 ≤ K)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) :
    (B * M * b^2 + L⁻¹) * Z ≤ K * (M+1) * Z := by
  have hb₂ : b^2 ≤ 1 := by nlinarith [sq_abs b,abs_nonneg b]
  apply mul_le_mul_of_nonneg_right _ hZ
  calc
    _ ≤ K*M+K := add_le_add
      ((mul_le_of_le_one_right (mul_nonneg hB hM) hb₂).trans
        (mul_le_mul_of_nonneg_right hBK hM))
      ((inv_le_one_of_one_le₀ hL).trans hK)
    _ = _ := by ring

/-- The first comoving graph and the physical expansion through the first
vertical field price each centred component of the broad reference. -/
theorem broadReference_installed_raw_charge (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ K ≥ (1 : ℝ), ∀ {L b : ℝ}, 1 ≤ L → |b| ≤ 1 → b ≠ 0 →
      ∀ (y grad : Amp) (fitted : ℝ), SmoothEnergy y →
      ∀ (u : x.H.E) {M Z H : ℝ},
      let g := toAmp c ((b ^ 2)⁻¹ • y)
      let p (i : Index) := fun k => at4 (quantum c k) i
      let s := L * b ^ 2
      let C : Four := L • (fitted, flux y)
      let U := (S.displacement (s • g)).trans (S.scaling L)
      let I := F.radial
      let J := (U.trans I).trans x.energyMap.symm
      let v := J.symm u
      let E := (S.fock c.hbar).energy
      X 3 ((b ^ 2)⁻¹ • grad) → xNorm 3 ((b ^ 2)⁻¹ • grad) ≤ M →
      Amplitude g →
      (∀ i, Amplitude (weightAmp (labelWeight 1) (weightAmp (p i) g)) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (p i) g)) ≤ M) →
      E.graphBound 1 v Z →
      ∀ (Araw : OneDateLadder S (toEnergy c grad)),
      (∀ {q : x.H.E}, Graph Araw.Y.operator v q → ∃ err,
        Graph x.F.energy.operator (I (U v)) (I (U (C.1 • v + q + err))) ∧ ‖err‖ ≤ H) →
      CenteredChargeBound x C u (K * (M+1) * Z + H) := by
  obtain ⟨B₀,hB₀,hField⟩ := free_vertical_gradient_graph_price S c 0
  obtain ⟨B₁,hB₁,hSpace⟩ := fittedEndpoint_spatial_installed_price F S hF 0
  let K := max 1 (max B₀ B₁)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : B₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : B₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro L b hL hb hb₀ y grad fitted hy u M Z H g p s C U I J v E hGrad hGradN hg hLabel hV Araw hCompare
  obtain ⟨z,hz,hzN⟩ := hV
  have hZ : 0 ≤ Z := (norm_nonneg z).trans hzN
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hLabel 0).2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < s := mul_pos hLp (sq_pos_of_ne_zero hb₀)
  have hu : SmoothEnergy ((b ^ 2)⁻¹ • y) := fun m => QG.Scalar.Geometry.x_smul _ (hy m)
  have hgq (i : Index) : Amplitude (weightAmp (p i) g) := amp_of_labelWeight_one (hLabel i).1
  have hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) := hgq 0
  have hgq₁ (i : Index) : Amplitude (weightAmp (p i) (weightAmp (labelWeight 1) g)) := by
    convert (hLabel i).1 using 1
    funext k
    exact smul_comm (↑(p i k) : ℂ) (↑(labelWeight 1 k) : ℂ) (g k)
  have hOut : J v = u := J.apply_symm_apply u
  have hz₁ : Graph (E.power ((0+1 : ℕ) : ℝ)) v z := by
    simpa only [Nat.zero_add,Nat.cast_one] using hz
  let label := (b ^ 2)⁻¹ • toEnergy c grad
  obtain ⟨hGrad₂,hGradN₂⟩ := QG.Scalar.Geometry.lower_X (n := 0+2) (by omega) hGrad
  have hLabel₀ : Amplitude label := (normalized_time_gradient_removal c 0 b hGrad₂).1
  let A : OneDateLadder S label := (oneDateLadder_exists S hLabel₀).some
  obtain ⟨f,zf,hf,hzf,hzfN⟩ := hField b hGrad₂ A hz₁
  have hzf' : f = zf := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hzf)
  have hfN : ‖f‖ ≤ B₀ * M * Z := by
    rw [hzf']
    exact hzfN.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hGradN₂.trans hGradN) hB₀.le) hzN
      (norm_nonneg _) (mul_nonneg hB₀.le hM))
  have hScale : b ^ 2 • label = toEnergy c grad := smul_inv_smul₀ (pow_ne_zero 2 hb₀) _
  have hVertical : Stone Araw.Y (fun t : ℝ => S.displacement (t • (b ^ 2 • (Complex.I • label)))) := by
    simpa only [smul_comm (b ^ 2) Complex.I, hScale] using Araw.vertical
  have hFirst := ordinary_graph_real_smul S (b ^ 2) A.vertical hVertical hf
  obtain ⟨err,hEnergy,hErrN⟩ := hCompare hFirst
  have hH : 0 ≤ H := (norm_nonneg err).trans hErrN
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · let a := C.1 • v + b ^ 2 • f + err
    have hPhys : Graph x.D.energy.operator (J v) (J a) := by
      have hOperator : x.F.energy.operator = x.F.energy.mult Recognition.freq := rfl
      apply (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mpr
      simpa only [hOperator, a, J, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply] using hEnergy
    rw [hOut] at hPhys
    refine ⟨J a,hPhys,?_⟩
    have hCancel : J a - at4 C 0 • u = J (b ^ 2 • f + err) := by
      rw [show at4 C 0 = C.1 from rfl, ← hOut, ← Complex.coe_smul, ← J.map_smul, ← map_sub]
      congr 1
      change C.1 • v + b ^ 2 • f + err - C.1 • v = b ^ 2 • f + err
      abel
    rw [hCancel,J.norm_map]
    calc
      _ ≤ b ^ 2 * (B₀ * M * Z) + H := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hErrN)
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left hfN (sq_nonneg _)
      _ ≤ (B₀ * M * b^2 + L⁻¹) * Z + H := by
        rw [add_mul, ← mul_assoc (b^2), mul_comm (b^2) (B₀*M)]
        exact add_le_add (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hLp.le) hZ)) le_rfl
      _ ≤ _ := add_le_add (broad_charge_price hL hb hB₀.le hK₀ hK hM hZ) le_rfl
  · let D := (oneDateLadder_exists S (hgq j.succ)).some
    obtain ⟨a,_,za,_,_,ha,_,hza,hzaN,_,_,_,_⟩ := hSpace j hLp hb₀ y fitted hu hg hgω
      (hgq j.succ) (hgq₁ j.succ) (hLabel j.succ).1 D hz₁
    have hza' : a = za := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hza)
    rw [← hza'] at hzaN
    have hRaw := rms_raw_coordinate_graph hb₀ C j.succ ha
    rw [hOut] at hRaw
    refine ⟨_,hRaw,?_⟩
    rw [add_sub_cancel_right, ← Complex.coe_smul, ← J.map_smul, J.norm_map, Complex.coe_smul,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have hInv : b ^ 2 * s⁻¹ = L⁻¹ := by dsimp only [s]; field_simp
    calc
      _ ≤ b ^ 2 * ((B₁ * M + s⁻¹) * Z) := by
        apply mul_le_mul_of_nonneg_left (hzaN.trans ?_) (sq_nonneg _)
        exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (hLabel j.succ).2 hB₁.le)
          le_rfl) hzN (norm_nonneg _) (by positivity)
      _ = (B₁ * M * b^2 + L⁻¹) * Z := by rw [← mul_assoc,mul_add,hInv]; ring
      _ ≤ _ := (broad_charge_price hL hb hB₁.le hK₁ hK hM hZ).trans
        (le_add_of_nonneg_right hH)

/-- The free-endpoint alternative pays the same raw bound, using the
installed free diagonal in addition to the first vertical field. -/
theorem broadReference_free_endpoint_raw_charge (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ K ≥ (1 : ℝ), ∀ {L b : ℝ}, 1 ≤ L → |b| ≤ 1 → b ≠ 0 →
      ∀ (y : Amp), SmoothEnergy y → ∀ (u : x.H.E) {M Z H : ℝ}, 0 ≤ H →
      let g := toAmp c ((b ^ 2)⁻¹ • y)
      let p (i : Index) := fun k => at4 (quantum c k) i
      let s := L * b ^ 2
      let U := (S.displacement (s • g)).trans (S.scaling L)
      let I := F.radial
      let J := (U.trans I).trans x.energyMap.symm
      let v := J.symm u
      let E := (S.fock c.hbar).energy
      Amplitude g →
      (∀ i, Amplitude (weightAmp (labelWeight 1) (weightAmp (p i) g)) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (p i) g)) ≤ M) →
      E.graphBound 1 v Z →
      (∀ {e : x.H.E}, Graph x.F.energy.operator (U v) (U e) → ∃ err,
        Graph x.F.energy.operator (I (U v)) (I (U (e + err))) ∧ ‖err‖ ≤ H) →
      CenteredChargeBound x (L • ((normAmp y)^2, flux y)) u (K * (M+1) * Z + H) := by
  obtain ⟨B,hB,hFree⟩ := lowDyad_installed_raw_charge F S hF
  let K := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  have hBK : B ≤ K := le_max_right _ _
  refine ⟨K,hK,?_⟩
  intro L b hL hb hb₀ y hy u M Z H hH g p s U I J v E hg hLabel hV hCompare
  have hZ : 0 ≤ Z := (norm_nonneg hV.choose).trans hV.choose_spec.2
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hLabel 0).2
  exact (hFree (zero_lt_one.trans_le hL) hb₀ y hy u hH hg hLabel hV
    (fun h => hCompare h)).mono (add_le_add (broad_charge_price hL hb hB.le hBK hK hM hZ) le_rfl)

end QG.Scalar.Dynamics.Radiation
