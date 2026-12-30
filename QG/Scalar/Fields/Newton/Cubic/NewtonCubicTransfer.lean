import QG.Scalar.Scattering.DatedPackets.DatedColourPrice
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransferLocal
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickTransfer
import QG.Scalar.Integration.Calibration.CalibrationCountPower

/-! The number transfer of the reference cubic and of its extracted quadratic. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open private orderedCount_wave_same orderedCount_wave_other from
  QG.Scalar.Scattering.Products.OrderedPower
open private ordinary_graph_normal from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickTransfer
open private idealColour_conjugated_matrix_derivative idealColour_quadratic_matrix_of_derivative
  high_low_matrix_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticTransfer
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private pulse_contact_truncation from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact

set_option autoImplicit false

variable {H : Hilbert} {h : ℝ} {c : Constants}

private theorem count_fixed_iff (S : Sectors H) (m : ℕ) (v : H.E) :
    (S.fock h).number.P (Iic (m : ℝ)) v = v ↔
      ∀ n : ℕ, m < n → S.wave n v =ᵐ[volume] 0 := by
  have hCount (n : ℕ) : ∀ᵐ k ∂volume, S.wave n ((S.fock h).number.P (Iic (m : ℝ)) v) k =
      if n ≤ m then S.wave n v k else 0 := by
    simpa only [Sectors.fock, mem_Iic, Nat.cast_le] using
      (S.fock h).count (Iic (m : ℝ)) measurableSet_Iic n v
  constructor
  · intro hv n hn
    change ∀ᵐ k ∂volume, S.wave n v k = (0 : Spins n → ℂ)
    simpa only [hv, ite_eq_right (not_le_of_gt hn)] using hCount n
  · intro hv
    apply S.ext
    intro n
    change ∀ᵐ k ∂volume, S.wave n ((S.fock h).number.P (Iic (m : ℝ)) v) k = S.wave n v k
    by_cases hn : n ≤ m
    · simpa only [ite_eq_left hn] using hCount n
    · filter_upwards [hCount n, hv n (lt_of_not_ge hn)] with k hk hz
      change S.wave n v k = (0 : Spins n → ℂ) at hz
      simpa only [ite_eq_right hn, hz] using hk

private theorem orderedLow_iff_count_fixed (S : Sectors H) (m : ℕ) (v : H.E) :
    v ∈ orderedLow S m ↔ (S.fock h).number.P (Iic (m : ℝ)) v = v := by
  rw [count_fixed_iff S]
  constructor
  · intro hv n hn
    exact (orderedCount_wave_same S n v).symm.trans
      (hv n hn ▸ QG.Scalar.Fields.wave_zero S n)
  · intro hv n hn
    apply S.ext
    intro j
    by_cases hj : j = n
    · subst j
      exact (orderedCount_wave_same S n v).trans
        ((hv n hn).trans (QG.Scalar.Fields.wave_zero S n).symm)
    · exact (orderedCount_wave_other S hj v).trans (QG.Scalar.Fields.wave_zero S j).symm

/-- The uncompressed reference limit raises the ordinary occupation cap by
one. The same reference rows and limit occur in the cubic compression. -/
theorem newton_cubic_reference_count {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) (ρ : ℝ → ℝ) (w : SplittingWindows N c) (S : Sectors H)
    (V : ℕ → ℕ → Op H)
    (hV : ∀ k i : ℕ, let D := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C R ρ w S D i
        (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i) (V k i))
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S i (V k i) (v : H.E)) atTop (𝓝 (T i v)))
    (i m : ℕ) (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E)) :
    (S.fock c.hbar).number.P (Iic ((m + 1 : ℕ) : ℝ)) (T i v) = T i v := by
  let P := (S.fock c.hbar).number.P (Iic ((m + 1 : ℕ) : ℝ))
  let F (k : ℕ) := idealColourCutShell w S i (V k i) (v : H.E)
  have hLow := (orderedLow_iff_count_fixed S m (v : H.E)).mpr hv
  have hFix (k : ℕ) : P (F k) = F k := by
    apply (orderedLow_iff_count_fixed S (m + 1) (F k)).mp
    exact datedColour_count C c R ρ (idealColourCutRadius w i)
      (wickVertexDyadicStageLength (w.J i)) (w.I i) S _ _ _ _ _ (V k i) (hV k i) hLow
  have hLim : Tendsto (fun k => P (F k)) atTop (𝓝 (P (T i v))) :=
    (P.continuous.tendsto (T i v)).comp (hT i v)
  exact tendsto_nhds_unique hLim ((hT i v).congr fun k => (hFix k).symm)

private theorem normal_count_pair_zero (S : Sectors H) {d e : ℕ} (hd : d ≤ e + 1)
    (K : Modes d × Modes e → ℂ) {m : ℕ} {v : H.E}
    (hv : (S.fock h).number.P (Iic (m : ℝ)) v = v) (w : H.E) :
    normal S K ((S.fock h).number.P (Ioi ((m + 1 : ℕ) : ℝ)) w) v = 0 := by
  let P := (S.fock h).number.P (Ioi ((m + 1 : ℕ) : ℝ))
  change normal S K (P w) v = 0
  unfold normal
  refine (tsum_congr fun n => ?_).trans (tsum_zero : (∑' _ : ℕ, (0 : ℂ)) = 0)
  rw [← integral_zero]
  apply integral_congr_ae
  by_cases hn : m < e + n
  · have hRight := (count_fixed_iff S m v).mp hv (e + n) hn
    have hr := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (ae_join (d := e) (n := n) hRight)
    filter_upwards [hr] with p hp
    simp [entry, raw, hp]
  · have hdn : ¬ m + 1 < d + n := by omega
    have hLeft : S.wave (d + n) (P w) =ᵐ[volume] 0 := by
      change ∀ᵐ k ∂volume, S.wave (d + n) (P w) k = (0 : Spins (d + n) → ℂ)
      have he := (S.fock h).count (Ioi ((m + 1 : ℕ) : ℝ)) measurableSet_Ioi (d + n) w
      simpa only [P, Sectors.fock, mem_Ioi, ← Nat.cast_add, Nat.cast_lt, ite_eq_right hdn] using he
    have hl := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (ae_join (d := d) (n := n) hLeft)
    filter_upwards [hl] with p hp
    simp [entry, raw, hp]

/-- The ordinary displacement generator adds at most one to the number cap
on the first energy graph. -/
theorem newton_ordinaryStone_count (S : Sectors H) (hh : 0 < h) {X : Amp}
    (hX : Amplitude X) (hW : Amplitude (weightAmp (labelWeight 1) X)) {Y : Spectrum H}
    (hY : Stone Y (fun t => S.displacement (t • X))) {m : ℕ} {v y : H.E}
    (hv : (S.fock h).number.P (Iic (m : ℝ)) v = v)
    (hDom : v ∈ ((S.fock h).energy.power 1).domain) (hy : Graph Y.operator v y) :
    (S.fock h).number.P (Iic ((m + 1 : ℕ) : ℝ)) y = y := by
  let E := (S.fock h).energy
  let N := (S.fock h).number
  let P := N.P (Ioi ((m + 1 : ℕ) : ℝ))
  let z := E.power 1 ⟨v, hDom⟩
  have hz : Graph (E.power 1) v z := ⟨hDom, rfl⟩
  have hInv := (graphInverse_iff (S.energyScale hh).nonnegative 1 v z).mp
    (by simpa only [Nat.cast_one] using hz)
  obtain ⟨T, hT, hNormal⟩ := ordinary_graph_normal S hh hX hW hY
  have hEq : T z = y := graphUnique (hInv.symm ▸ hT z) hy
  have hHigh : P y = 0 := by
    apply ext_inner_left ℂ
    intro w
    have hAdj : P.adjoint = P := N.symm _ measurableSet_Ioi
    have hMove := P.adjoint_inner_left y w
    rw [hAdj] at hMove
    rw [inner_zero_right, ← hMove, ← hEq, hNormal, ← hInv]
    rw [normal_count_pair_zero S (by decide : 1 ≤ 0 + 1) _ hv w,
      normal_count_pair_zero S (by decide : 0 ≤ 1 + 1) _ hv w]
    simp
  have hCompl := outer_projection_compl N (measurableSet_Iic (a := ((m + 1 : ℕ) : ℝ))) y
  rw [compl_Iic] at hCompl
  simpa only [← show P = N.P (Ioi ((m + 1 : ℕ) : ℝ)) from rfl, hHigh, add_zero] using hCompl

/-- On an energy-capped input, an extracted quadratic combines one step of
number transfer from the column with one from the ordinary derivative. -/
theorem newton_cubic_quadratic_count (S : Sectors H) (c : Constants)
    {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {R : Op H}
    (hT : IdealColourGraphBound S c T) (hSymbol : IdealColourCoherentSymbol S T R)
    (hSym : ∀ w v : (idealColourEnergyPower S c).domain,
      ⟪T w, (v : H.E)⟫_ℂ = ⟪(w : H.E), T v⟫_ℂ)
    (hCount : ∀ (m : ℕ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic ((m + 1 : ℕ) : ℝ)) (T v) = T v)
    {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (hHigh : Amplitude (weightAmp (softConcentrationWeight c 508) X))
    (hWeight : Amplitude (weightAmp (labelWeight 1) X))
    {b : ℝ} (hBand : ∀ᵐ k ∂volume, X k ≠ 0 → c.hbar * ‖k‖ ≤ b)
    {D D' : ℝ} {m : ℕ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E))
    (hTv : (S.fock c.hbar).energy.P (Iic D') (T v) = T v)
    (hvCount : (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E)) :
    (S.fock c.hbar).number.P (Iic ((m + 2 : ℕ) : ℝ))
        (idealColourQuadratic S c T hX hW v) = idealColourQuadratic S c T hX hW v := by
  let E := (S.fock c.hbar).energy
  let N := (S.fock c.hbar).number
  let Q := idealColourQuadratic S c T hX hW
  let P := N.P (Ioi ((m + 2 : ℕ) : ℝ))
  obtain ⟨Y, hY⟩ := stone_exists _ (ordinary_line S hX) (ordinary_continuous S hX)
  obtain ⟨yv, hyv, hyvCap, hvDer⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand hv
  obtain ⟨yt, hyt, _, _⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand hTv
  obtain ⟨_, hvDom, _⟩ := idealColour_capped_graph S c hv (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨_, hTvDom, _⟩ := idealColour_capped_graph S c hTv (by norm_num : (0 : ℝ) ≤ 1)
  have hyvCount := newton_ordinaryStone_count S c.quantum hX hWeight hY hvCount hvDom.1 hyv
  have hytCount := newton_ordinaryStone_count S c.quantum hX hWeight hY (hCount m v hvCount) hTvDom.1 hyt
  obtain ⟨_, hzv, _⟩ := idealColour_capped_graph S c hyvCap (by norm_num : (0 : ℝ) ≤ 253)
  let V : (idealColourEnergyPower S c).domain := ⟨yv, hzv.1⟩
  have hTV := hCount (m + 1) V hyvCount
  have hYsym := symmetricOfSelfAdjoint (Y.real id measurable_id)
  have hPairZero (M : ℝ) (w : (idealColourEnergyPower S c).domain)
      (hw : E.P (Iic M) (w : H.E) = (w : H.E)) (hwHigh : P (w : H.E) = (w : H.E)) :
      ⟪(w : H.E), Q v⟫_ℂ = 0 := by
    obtain ⟨yw, hyw, _, hwDer⟩ := ordinaryStone_energy_transfer_of_weight S c.quantum hX hWeight hY hBand hw
    have hDer := idealColour_conjugated_matrix_derivative hX hW hT hSym hHigh hv hwDer hvDer
    have hLeft : ⟪yw, T v⟫_ℂ = 0 := by
      rw [symmetricPair hYsym hyw hyt]
      exact high_low_matrix_zero N hwHigh hytCount
    have hRight : ⟪T w, yv⟫_ℂ = 0 := by
      change ⟪T w, (V : H.E)⟫_ℂ = 0
      rw [hSym w V]
      exact high_low_matrix_zero N hwHigh hTV
    rw [inner_smul_left, inner_smul_right, hLeft, hRight, mul_zero, mul_zero, add_zero] at hDer
    exact idealColour_quadratic_matrix_of_derivative hX hW hT hSymbol hDer
  have hOutside : P (Q v) = 0 := by
    apply ext_inner_left ℂ
    intro w
    have hAdj : P.adjoint = P := N.symm _ measurableSet_Ioi
    have hMove := P.adjoint_inner_left (Q v) w
    rw [hAdj] at hMove
    rw [inner_zero_right, ← hMove]
    let W (n : ℕ) := E.P (Iic (n : ℝ)) (P w)
    have hCap (n : ℕ) : E.P (Iic (n : ℝ)) (W n) = W n := by
      change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) (P w) = W n
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hIdem : P (P w) = P w := by
      change (N.P (Ioi ((m + 2 : ℕ) : ℝ)) * N.P (Ioi ((m + 2 : ℕ) : ℝ))) w = P w
      rw [← N.inter _ _ measurableSet_Ioi measurableSet_Ioi, inter_self]
    have hCapHigh (n : ℕ) : P (W n) = W n := by
      have hComm : Commute P (E.P (Iic (n : ℝ))) :=
        QG.Scalar.Integration.fockNumber_event_commutes_energy (S.fock c.hbar) measurableSet_Ioi measurableSet_Iic
      change (P * E.P (Iic (n : ℝ))) (P w) = W n
      rw [hComm.eq, mul_apply_eq_comp, hIdem]
    have hZero (n : ℕ) : ⟪W n, Q v⟫_ℂ = 0 := by
      obtain ⟨_, hz, _⟩ := idealColour_capped_graph S c (hCap n) (by norm_num : (0 : ℝ) ≤ 253)
      exact hPairZero n ⟨W n, hz.1⟩ (hCap n) (hCapHigh n)
    have hLim : Tendsto W atTop (𝓝 (P w)) :=
      pulse_contact_truncation E (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop (P w)
    exact tendsto_nhds_unique (hLim.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n => (hZero n).symm)
  have hCompl := outer_projection_compl N (measurableSet_Iic (a := ((m + 2 : ℕ) : ℝ))) (Q v)
  rw [compl_Iic] at hCompl
  simpa only [← show P = N.P (Ioi ((m + 2 : ℕ) : ℝ)) from rfl, hOutside, add_zero] using hCompl

/-- A centre localized to the shell's physical annulus needs only the initial
amplitude condition to supply the displacement weights. -/
theorem newton_cubic_local_quadratic_count {N : ℕ} (S : Sectors H) (w : SplittingWindows N c)
    (i : ℕ) {T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {R : Op H}
    (hT : IdealColourGraphBound S c T) (hSymbol : IdealColourCoherentSymbol S T R)
    (hSym : ∀ u v : (idealColourEnergyPower S c).domain,
      ⟪T u, (v : H.E)⟫_ℂ = ⟪(u : H.E), T v⟫_ℂ)
    (hCount : ∀ (m : ℕ) (v : (idealColourEnergyPower S c).domain),
      (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E) →
      (S.fock c.hbar).number.P (Iic ((m + 1 : ℕ) : ℝ)) (T v) = T v)
    {X : Amp} (hX : Amplitude X) {D D' : ℝ} {m : ℕ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E))
    (hTv : (S.fock c.hbar).energy.P (Iic D') (T v) = T v)
    (hvCount : (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E)) :
    let hLocal := idealColourLocalCenter_amplitude w i hX
    let Q := idealColourQuadratic S c T hLocal.1 hLocal.2
    (S.fock c.hbar).number.P (Iic ((m + 2 : ℕ) : ℝ)) (Q v) = Q v := by
  intro hLocal Q
  let r := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hr : 0 < r := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w i).1
  have hSupp (k : Space3) (hk : idealColourLocalCenter w i X k ≠ 0) :
      ‖k‖ ∈ Icc (1 / (24 * r * ℓ)) (6 / r) := by
    by_contra h
    apply hk
    exact indicator_of_notMem (show k ∉ idealColourLocalRegion w i from h) _
  obtain ⟨hWeight, hWeights⟩ :=
    idealColour_radial_interval_weights c hLocal.1 (by positivity : 0 < 1 / (24 * r * ℓ)) hSupp
  refine newton_cubic_quadratic_count S c hT hSymbol hSym hCount hLocal.1 hLocal.2
    (hWeights 508) hWeight (b := c.hbar * (6 / r)) ?_ v hv hTv hvCount
  exact ae_of_all _ fun k hk => mul_le_mul_of_nonneg_left (hSupp k hk).2 c.quantum.le

/-- For the cubic compression reference limits, the local quadratic
raises the number cap by at most two on every energy-capped ket. -/
theorem newton_cubic_reference_quadratic_count {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k i : ℕ, let D := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C R ρ w S D i
        (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i) (V k i))
    (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ i (v : (idealColourEnergyPower S c).domain),
      Tendsto (fun k => idealColourCutShell w S i (V k i) (v : H.E)) atTop (𝓝 (T i v)))
    (i : ℕ) {A : Op H} (hGraph : IdealColourGraphBound S c (T i))
    (hSymbol : IdealColourCoherentSymbol S (T i) A)
    {X : Amp} (hX : Amplitude X) {D : ℝ} {m : ℕ} (v : (idealColourEnergyPower S c).domain)
    (hv : (S.fock c.hbar).energy.P (Iic D) (v : H.E) = (v : H.E))
    (hvCount : (S.fock c.hbar).number.P (Iic (m : ℝ)) (v : H.E) = (v : H.E)) :
    let hLocal := idealColourLocalCenter_amplitude w i hX
    let Q := idealColourQuadratic S c (T i) hLocal.1 hLocal.2
    (S.fock c.hbar).number.P (Iic ((m + 2 : ℕ) : ℝ)) (Q v) = Q v := by
  obtain ⟨hSym, hEnergy⟩ := pulse_contact_transfer C R hρ hρ₀ hρ₁ w S V hV i (T i) (hT i)
  exact newton_cubic_local_quadratic_count S w i hGraph hSymbol hSym
    (newton_cubic_reference_count C R ρ w S V hV T hT i) hX v hv (hEnergy D v hv) hvCount

end QG.Scalar.Fields
