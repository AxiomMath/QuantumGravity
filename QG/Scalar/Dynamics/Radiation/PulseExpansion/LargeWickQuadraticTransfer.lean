import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransferGraph
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact

/-! Symmetry and the exact additive energy cap for the extracted quadratic. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open private pulse_contact_truncation from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert} {c : Constants} {S : Sectors H}
variable {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E}
variable {X : Amp} (hX : Amplitude X)
variable (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))

private theorem idealColour_conjugated_matrix (t : ℝ)
    (w v : (idealColourEnergyPower S c).domain) :
    ⟪(w : H.E), idealColourConjugated S c T hX hW t v⟫_ℂ =
      ⟪(idealColour_displacedKet S c hX hW w t : H.E),
        T (idealColour_displacedKet S c hX hW v t)⟫_ℂ := by
  let U := S.displacement (t • X)
  change ⟪(w : H.E), U.symm (T (idealColour_displacedKet S c hX hW v t))⟫_ℂ = _
  rw [← U.inner_map_map (w : H.E), U.apply_symm_apply]
  rfl

/-- Symmetry on the full laboratory graph passes to the extracted quadratic. -/
theorem idealColourQuadratic_symmetric
    (hSym : ∀ w v : (idealColourEnergyPower S c).domain,
      ⟪T w, (v : H.E)⟫_ℂ = ⟪(w : H.E), T v⟫_ℂ)
    (w v : (idealColourEnergyPower S c).domain) :
    ⟪idealColourQuadratic S c T hX hW w, (v : H.E)⟫_ℂ =
      ⟪(w : H.E), idealColourQuadratic S c T hX hW v⟫_ℂ := by
  let F := idealColourConjugated S c T hX hW
  have hF (t : ℝ) : ⟪F t w, (v : H.E)⟫_ℂ = ⟪(w : H.E), F t v⟫_ℂ := by
    let U := S.displacement (t • X)
    let W := idealColour_displacedKet S c hX hW w t
    let V := idealColour_displacedKet S c hX hW v t
    rw [idealColour_conjugated_matrix hX hW t w v]
    change ⟪U.symm (T W), (v : H.E)⟫_ℂ = ⟪(W : H.E), T V⟫_ℂ
    rw [← U.inner_map_map (U.symm (T W)), U.apply_symm_apply]
    exact hSym W V
  rw [idealColourQuadratic_apply, idealColourQuadratic_apply]
  change ⟪(12 : ℝ)⁻¹ • ((8 : ℝ) • (F 1 w - F (-1) w) - (F 2 w - F (-2) w)), (v : H.E)⟫_ℂ =
    ⟪(w : H.E), (12 : ℝ)⁻¹ • ((8 : ℝ) • (F 1 v - F (-1) v) - (F 2 v - F (-2) v))⟫_ℂ
  simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_sub_left, inner_sub_right, hF]

private theorem idealColour_conjugated_matrix_derivative
    (hT : IdealColourGraphBound S c T)
    (hSym : ∀ w v : (idealColourEnergyPower S c).domain,
      ⟪T w, (v : H.E)⟫_ℂ = ⟪(w : H.E), T v⟫_ℂ)
    (hHigh : Amplitude (weightAmp (softConcentrationWeight c 508) X)) {D : ℝ} {w v : (idealColourEnergyPower S c).domain}
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E)) {yw yv : H.E}
    (hwD : HasDerivAt (fun t : ℝ => S.displacement (t • X) (w : H.E)) yw 0)
    (hvD : HasDerivAt (fun t : ℝ => S.displacement (t • X) (v : H.E)) yv 0) :
    HasDerivAt (fun t => ⟪(w : H.E), idealColourConjugated S c T hX hW t v⟫_ℂ)
      (⟪yw, T v⟫_ℂ + ⟪T w, yv⟫_ℂ) 0 := by
  let W := idealColour_displacedKet S c hX hW w
  let V := idealColour_displacedKet S c hX hW v
  let f (t : ℝ) := ⟪(W t : H.E), T (V t)⟫_ℂ
  have hW₀ : W 0 = w := idealColour_displacedKet_zero hX hW w
  have hV₀ : V 0 = v := idealColour_displacedKet_zero hX hW v
  have hLeft : Tendsto (fun t : ℝ => t⁻¹ • ((W t : H.E) - w)) (𝓝[≠] 0) (𝓝 yw) := by
    simpa only [W, idealColour_displacedKet, zero_add, zero_smul, S.displacement_zero] using
      hwD.tendsto_slope_zero
  have hCont : Tendsto (fun t => T (V t)) (𝓝[≠] 0) (𝓝 (T v)) :=
    (idealColour_displacedKet_tendsto hT hX hHigh hW v hv).mono_left nhdsWithin_le_nhds
  have hL := hLeft.inner (𝕜 := ℂ) hCont
  have hR := ((hasDerivAt_const (0 : ℝ) (T w)).inner ℂ hvD).tendsto_slope_zero
  have hSum : Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[≠] 0)
      (𝓝 (⟪yw, T v⟫_ℂ + ⟪T w, yv⟫_ℂ)) := by
    simp only [inner_zero_left, add_zero, zero_add, zero_smul, S.displacement_zero] at hR
    apply (hL.add hR).congr
    intro t
    change ⟪t⁻¹ • ((W t : H.E) - w), T (V t)⟫_ℂ +
        t⁻¹ • (⟪T w, (V t : H.E)⟫_ℂ - ⟪T w, (v : H.E)⟫_ℂ) = _
    rw [show f 0 = ⟪(w : H.E), T v⟫_ℂ by simp only [f, hW₀, hV₀]]
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, inner_sub_left,
      hSym w (V t), hSym w v]
    simp only [← Complex.coe_smul, smul_eq_mul]
    rw [← mul_add]
    congr 1
    dsimp [f]
    abel
  rw [show (fun t => ⟪(w : H.E), idealColourConjugated S c T hX hW t v⟫_ℂ) = f from
    funext (idealColour_conjugated_matrix hX hW · w v), hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add] using hSum

private theorem idealColour_quadratic_matrix_of_derivative
    {R : Op H} (hT : IdealColourGraphBound S c T) (hSymbol : IdealColourCoherentSymbol S T R)
    {w v : (idealColourEnergyPower S c).domain} {m : ℂ}
    (hDer : HasDerivAt (fun t => ⟪(w : H.E), idealColourConjugated S c T hX hW t v⟫_ℂ) m 0) :
    ⟪(w : H.E), idealColourQuadratic S c T hX hW v⟫_ℂ = m := by
  let F := idealColourConjugated S c T hX hW
  let f (t : ℝ) := ⟪(w : H.E), F t v⟫_ℂ
  have hd (r : ℝ) : HasDerivAt (fun t : ℝ => f (r*t)) (r • m) 0 := by
    have he : HasDerivAt (fun t : ℝ => r*t) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have hg : HasDerivAt f m (r * 0) := by simpa only [mul_zero] using hDer
    exact hg.scomp (0 : ℝ) he
  have hOdd := (((hd 1).sub (hd (-1))).const_smul (8 : ℝ)).sub ((hd 2).sub (hd (-2)))
  have hScale : (8 : ℝ) • ((1 : ℝ) • m - (-1 : ℝ) • m) -
      ((2 : ℝ) • m - (-2 : ℝ) • m) = (12 : ℝ) • m := by
    simp only [← Complex.coe_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  simp only [hScale, one_mul, neg_mul] at hOdd
  let q := ⟪(w : H.E), idealColourQuadratic S c T hX hW v⟫_ℂ
  have hLin : HasDerivAt (fun t : ℝ => (12*t) • q) ((12 : ℝ) • q) 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul 12).smul_const q
  have hEq (t : ℝ) : (12*t) • q =
      (8 : ℝ) • (f t - f (-t)) - (f (2*t) - f (-(2*t))) := by
    have he := congrArg (fun z : H.E => ⟪(w : H.E), z⟫_ℂ)
      (idealColourQuadratic_odd_difference S c T hX hW hT hSymbol t v)
    simpa only [f, F, q, ← Complex.coe_smul, inner_smul_right, inner_sub_right, smul_eq_mul] using he
  have hOdd' : HasDerivAt (fun t : ℝ => (12*t) • q) ((12 : ℝ) • m) 0 := by
    rw [funext hEq]
    exact hOdd
  have hZero : (12 : ℝ) • (q-m) = 0 := by
    rw [smul_sub, hLin.unique hOdd', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_left (by norm_num))

private theorem high_low_matrix_zero (E : Spectrum H) {D : ℝ} {w v : H.E}
    (hw : E.P (Ioi D) w = w) (hv : E.P (Iic D) v = v) :
    ⟪w, v⟫_ℂ = 0 := by
  let P := E.P (Ioi D)
  let Q := E.P (Iic D)
  have hAdj : P.adjoint = P := (E.symm _ measurableSet_Ioi).adjoint_eq
  have hMove := P.adjoint_inner_left (Q v) w
  rw [hAdj] at hMove
  calc
    _ = ⟪P w, Q v⟫_ℂ := by rw [hw, hv]
    _ = ⟪w, (P * Q) v⟫_ℂ := hMove
    _ = 0 := by
      change ⟪w, (E.P (Ioi D) * E.P (Iic D)) v⟫_ℂ = 0
      rw [← E.inter _ _ measurableSet_Ioi measurableSet_Iic, ← compl_Iic, compl_inter_self,
        (lawZero E MeasurableSet.empty v).mp measure_empty, inner_zero_right]

/-- The extracted quadratic adds the transfer of the original column and the
one-mode energy cap of the annular displacement label. -/
theorem idealColourQuadratic_energy_transfer
    {R : Op H} (hT : IdealColourGraphBound S c T) (hSymbol : IdealColourCoherentSymbol S T R)
    (hSym : ∀ w v : (idealColourEnergyPower S c).domain,
      ⟪T w, (v : H.E)⟫_ℂ = ⟪(w : H.E), T v⟫_ℂ)
    {a : ℝ} (hTransfer : ∀ (D : ℝ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (D+a)) (T v) = T v)
    {r R₀ : ℝ} (hr : 0 < r) (hSupp : ∀ k, X k ≠ 0 → ‖k‖ ∈ Icc r R₀)
    {b : ℝ} (hBand : ∀ᵐ k ∂volume, X k ≠ 0 → c.hbar * ‖k‖ ≤ b)
    {D : ℝ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E)) :
    (S.fock c.hbar).energy.P (Iic (D+a+b)) (idealColourQuadratic S c T hX hW v) =
      idealColourQuadratic S c T hX hW v := by
  let E := (S.fock c.hbar).energy
  let Q := idealColourQuadratic S c T hX hW
  let P := E.P (Ioi (D+a+b))
  obtain ⟨hWeight, hWeights⟩ := idealColour_radial_interval_weights c hX hr hSupp
  obtain ⟨Y, hY⟩ := stone_exists _ (ordinary_line S hX) (ordinary_continuous S hX)
  obtain ⟨yv, hyv, hyvCap, hvDer⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand hv
  obtain ⟨yt, hyt, hytCap, _⟩ :=
    ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand (hTransfer D v hv)
  obtain ⟨zv, hzv, _⟩ := idealColour_capped_graph S c hyvCap (by norm_num : (0 : ℝ) ≤ 253)
  let V : (idealColourEnergyPower S c).domain := ⟨yv, hzv.1⟩
  have hTV := hTransfer (D+b) V hyvCap
  have hYsym := symmetricOfSelfAdjoint (show IsSelfAdjoint Y.operator from Y.real id measurable_id)
  have hPairZero (M : ℝ) (w : (idealColourEnergyPower S c).domain)
      (hw : E.P (Iic M) (w : H.E) = (w : H.E)) (hwHigh : P (w : H.E) = (w : H.E)) :
      ⟪(w : H.E), Q v⟫_ℂ = 0 := by
    obtain ⟨yw, hyw, _, hwDer⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand hw
    have hDer := idealColour_conjugated_matrix_derivative hX hW hT hSym (hWeights 508) hv hwDer hvDer
    have hLeft : ⟪yw, T v⟫_ℂ = 0 := by
      rw [symmetricPair hYsym hyw hyt]
      exact high_low_matrix_zero E hwHigh hytCap
    have hRight : ⟪T w, yv⟫_ℂ = 0 := by
      change ⟪T w, (V : H.E)⟫_ℂ = 0
      rw [hSym w V]
      rw [show D + b + a = D + a + b by ring] at hTV
      exact high_low_matrix_zero E hwHigh hTV
    rw [inner_smul_left, inner_smul_right, hLeft, hRight, mul_zero, mul_zero, add_zero] at hDer
    exact idealColour_quadratic_matrix_of_derivative hX hW hT hSymbol hDer
  have hHigh : P (Q v) = 0 := by
    apply ext_inner_left ℂ
    intro w
    have hAdj : P.adjoint = P := (E.symm _ measurableSet_Ioi).adjoint_eq
    have hMove := P.adjoint_inner_left (Q v) w
    rw [hAdj] at hMove
    rw [inner_zero_right, ← hMove]
    let W (n : ℕ) := E.P (Iic (n : ℝ)) (P w)
    have hCap (n : ℕ) : E.P (Iic (n : ℝ)) (W n) = W n := by
      change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) (P w) = W n
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hCapHigh (n : ℕ) : P (W n) = W n := by
      have hComm : Commute P (E.P (Iic (n : ℝ))) := by
        change E.P (Ioi (D+a+b)) * E.P (Iic (n : ℝ)) = E.P (Iic (n : ℝ)) * E.P (Ioi (D+a+b))
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Ioi,
          ← E.inter _ _ measurableSet_Ioi measurableSet_Iic, inter_comm]
      have hIdem : P (P w) = P w := by
        change (E.P (Ioi (D+a+b)) * E.P (Ioi (D+a+b))) w = P w
        rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
      change (P * E.P (Iic (n : ℝ))) (P w) = W n
      rw [hComm.eq, mul_apply_eq_comp, hIdem]
    have hZero (n : ℕ) : ⟪W n, Q v⟫_ℂ = 0 := by
      obtain ⟨_, hz, _⟩ := idealColour_capped_graph S c (hCap n) (by norm_num : (0 : ℝ) ≤ 253)
      exact hPairZero n ⟨W n, hz.1⟩ (hCap n) (hCapHigh n)
    have hLim : Tendsto W atTop (𝓝 (P w)) :=
      pulse_contact_truncation E (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop (P w)
    exact tendsto_nhds_unique (hLim.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n => (hZero n).symm)
  have hCompl := outer_projection_compl E (measurableSet_Iic (a := D+a+b)) (Q v)
  rw [compl_Iic] at hCompl
  simpa only [← show P = E.P (Ioi (D+a+b)) from rfl, hHigh, add_zero] using hCompl

end QG.Scalar.Dynamics.Radiation
