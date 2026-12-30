import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadNumberDamp
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockNumberTransport

/-! Polynomially large displacements suppress every fixed inverse dilation power at low count. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Einstein
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

variable {H : Hilbert} {c : Constants}

private theorem number_of_joint_graph (S : Sectors H) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.jointEnergy c.hbar 1).power m) v z) :
    (S.fock c.hbar).number.graphBound m v ‖z‖ := by
  let A := registrationShell c.hbar c.quantum.le
  let j (q : RegistrationShell) := powerSymbol m (q.1.1+q.1.2)
  let g (q : RegistrationShell) := powerSymbol m q.1.2
  have hj : Measurable j := (powerMeas m).comp (by fun_prop)
  have hg : Measurable g := (powerMeas m).comp (by fun_prop)
  have hJ : Graph ((A.spectral S).mult j) v z := by
    apply (A.spectral_graph S hj v z).mpr
    intro k
    have hWave := ((shellEnergy c.hbar 1).spectral_graph S (powerMeas m) v z).mp hz k
    simpa only [A, j, registrationShell, shellEnergy_value, mul_one] using hWave
  obtain ⟨y, hy, hyN⟩ := graphOfDomination hg hj hJ zero_le_one (ae_of_all _ fun q => by
    have hq : 0 ≤ q.1.2 := q.2.2
    have hq' : 0 ≤ q.1.1 + q.1.2 := add_nonneg q.2.1 hq
    simp only [g, j, one_mul, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+q.1.2) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+(q.1.1+q.1.2)) _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [q.2.1]) (Nat.cast_nonneg m))
  exact ⟨y, (S.number_graph (powerMeas m) v y).mpr ((A.spectral_graph S hg v y).mp hy),
    by simpa only [one_mul] using hyN⟩

private theorem broad_number_graph (S : Sectors H) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {v : ℕ → H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) (m : ℕ) :
    ∀ᶠ n in atTop, (S.fock c.hbar).number.graphBound m (v n) (L n) := by
  obtain ⟨G, _, hG⟩ := hv m (1/2) (by norm_num)
  have hGrow := ((tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hL).eventually_ge_atTop G
  filter_upwards [hG,hGrow,hL.eventually_ge_atTop 1] with n hv hGrow hL
  obtain ⟨z,hz,hzN⟩ := hv
  obtain ⟨y,hy,hyN⟩ := number_of_joint_graph S m hz
  refine ⟨y,hy,hyN.trans (hzN.trans ?_)⟩
  calc
    _ ≤ L n ^ (1/2:ℝ) * L n ^ (1/2:ℝ) := mul_le_mul_of_nonneg_right hGrow (by positivity [zero_le_one.trans hL])
    _ = L n := by rw [← Real.rpow_add (zero_lt_one.trans_le hL)]; norm_num

private theorem broad_number_exponential {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {ξ : ℝ} (hξ : 0 < ξ) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ a : ℝ, L n ^ ξ ≤ a →
      2^(2*L n^ξ) * Real.exp (-(3/10)*a^2) ≤ L n^(-p) := by
  have ht := (tendsto_rpow_atTop hξ).comp hL
  have hDecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p/ξ) 1 zero_lt_one).comp ht
  filter_upwards [(tendsto_order.1 hDecay).2 1 zero_lt_one, ht.eventually_ge_atTop 10,
    hL.eventually_ge_atTop 1] with n hExp hTen hOne a ha
  let K := L n ^ ξ
  have hLn := zero_lt_one.trans_le hOne
  have hK : 0 < K := by dsimp only [K]; positivity
  have hPow : K^(p/ξ) = L n^p := by
    dsimp only [K]
    rw [← Real.rpow_mul hLn.le, show ξ*(p/ξ) = p by field_simp]
  have hExp' : K^(p/ξ) * Real.exp (-K) ≤ 1 := by
    simpa only [K, Function.comp_apply, neg_one_mul] using hExp.le
  have hLog : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hS : K^2 ≤ a^2 := pow_le_pow_left₀ hK.le ha 2
  change 10 ≤ K at hTen
  have hLin : 2*K ≤ (3/10 : ℝ)*K^2-K := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hTen)]
  change 2^(2*K) * Real.exp (-(3/10)*a^2) ≤ _
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  calc
    _ ≤ Real.exp (-K) := Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hLog (by positivity : 0 ≤ 2*K)])
    _ ≤ _ := by
      rw [Real.rpow_neg hLn.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLn _), ← hPow, mul_comm]
      exact hExp'

/-- The displaced column has a rapidly small projection onto count at most `L^ξ`
whenever its centre has norm at least `L^ξ`. -/
theorem broad_displaced_count_concentration (S : Sectors H) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {v : ℕ → H.E}
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) {a : ℕ → Amp}
    (ha : ∀ᶠ n in atTop, Amplitude (a n)) {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    ∀ᶠ n in atTop, L n^ξ ≤ normAmp (a n) →
      ‖(S.fock c.hbar).number.P (Iic (L n^ξ)) (S.displacement (a n) (v n))‖ ≤ L n^(-(k:ℝ)) := by
  let q := (k : ℝ)+2
  obtain ⟨m,hm⟩ := exists_nat_ge (q/ξ)
  have hm' : q ≤ ξ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hξ).mp hm
  filter_upwards [broad_number_graph S hL hv m, ha, broad_number_exponential hL hξ q,
    hL.eventually_ge_atTop 2] with n hv ha hDecay hL hSize
  have hOne : 1 ≤ L n := le_trans (by norm_num) hL
  have hPos := zero_lt_one.trans_le hOne
  have hK := Real.rpow_pos_of_pos hPos ξ
  have hPoly : (1+L n^ξ)^(-(m:ℝ)) ≤ L n^(-q) := calc
    _ ≤ (L n^ξ)^(-(m:ℝ)) := Real.rpow_le_rpow_of_nonpos hK (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg m))
    _ = L n^(ξ*(-(m:ℝ))) := (Real.rpow_mul hPos.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hOne (by linarith)
  refine (broad_displaced_count_bound (S.fock c.hbar) ha hK.le hv).trans ?_
  calc
    _ ≤ (L n^(-q) + L n^(-q))*L n :=
      mul_le_mul_of_nonneg_right (add_le_add hPoly (hDecay _ hSize)) hPos.le
    _ ≤ (L n * L n^(-q))*L n := by
      rw [← two_mul]; gcongr
    _ = _ := by
      rw [show L n * L n ^ (-q) * L n = L n ^ (1:ℝ)*L n^(-q)*L n^(1:ℝ) by simp,
        ← Real.rpow_add hPos, ← Real.rpow_add hPos]
      congr 1
      dsimp only [q]
      ring


private theorem inverse_count_contract (S : Sectors H) (m : ℕ) (u : H.E) :
    ‖closingInverseNumber S c.hbar m u‖ ≤ ‖u‖ := by
  have hb := closingInverseNumberSymbol_borel m
  have hPt (n : ℝ) : ‖closingInverseNumberSymbol m n‖ ≤ 1 := by
    rw [closingInverseNumberSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg n]))
  simpa only [closingInverseNumber, one_mul] using
    ((S.fock c.hbar).number.bounded (closingInverseNumberSymbol m)).le_of_opNorm_le
      (boundedNorm _ hb zero_le_one hPt) u

private theorem inverse_count_cut (S : Sectors H) (m : ℕ) {K : ℝ} (hK : 0 ≤ K) (u : H.E) :
    ‖closingInverseNumber S c.hbar m u‖ ≤
      ‖(S.fock c.hbar).number.P (Iic K) u‖ + (1+K)^(-(m:ℝ))*‖u‖ := by
  let N := (S.fock c.hbar).number
  let B := closingInverseNumber S c.hbar m
  have hSym : ‖B (N.P (Ioi K) u)‖ ≤ (1+K)^(-(m:ℝ))*‖u‖ := by
    let f := closingInverseNumberSymbol m
    have hf := closingInverseNumberSymbol_borel m
    change ‖N.bounded f (N.P (Ioi K) u)‖ ≤ _
    rw [← boundedInd N measurableSet_Ioi, boundedMul N hf (indBB measurableSet_Ioi)]
    refine (N.bounded (f * ind (Ioi K))).le_of_opNorm_le
      (boundedNorm _ (bbMul hf (indBB measurableSet_Ioi)) (by positivity) ?_) u
    intro n
    by_cases hn : n ∈ Ioi K
    · have hn' : K ≤ n := (show K < n from hn).le
      rw [Pi.mul_apply, ind, indicator_of_mem hn, Pi.one_apply, mul_one,
        closingInverseNumberSymbol, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ((1+|n|)^m)⁻¹), abs_of_nonneg (hK.trans hn'),
        Real.rpow_neg (by positivity : (0:ℝ) ≤ 1+K),Real.rpow_natCast]
      exact inv_anti₀ (pow_pos (by positivity : (0:ℝ) < 1+K) m)
        (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+K) (show 1+K ≤ 1+n by linarith only [hn']) m)
    · simp only [Pi.mul_apply, ind, indicator_of_notMem hn, mul_zero, norm_zero]
      positivity
  have hProj : N.P (Iic K) u + N.P (Ioi K) u = u := by
    have hF : ind (Iic K) + ind (Ioi K) = (1 : ℝ → ℂ) := by
      ext a
      by_cases ha : a ≤ K <;> simp [ind, ha, not_lt.mpr, lt_of_not_ge]
    rw [← boundedInd N measurableSet_Iic, ← boundedInd N measurableSet_Ioi,
      ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), hF, boundedOne]
  change ‖B u‖ ≤ _
  rw [show B u = B (N.P (Iic K) u) + B (N.P (Ioi K) u) by rw [← map_add, hProj]]
  exact (norm_add_le _ _).trans (add_le_add (inverse_count_contract S m _) hSym)

private theorem inverse_count_scaling (S : Sectors H) {l : ℝ} (hl : 0 < l) (m : ℕ) (u : H.E) :
    ‖closingInverseNumber S c.hbar m (S.scaling l u)‖ = ‖closingInverseNumber S c.hbar m u‖ := by
  let F := S.fock c.hbar
  have hT : Transported F.number F.number (S.scaling l) := by
    intro I hI u
    exact (QG.Scalar.Integration.fock_number_scaling F hl hI u).symm
  change ‖F.number.bounded (closingInverseNumberSymbol m) (S.scaling l u)‖ = _
  rw [← transportBounded hT (closingInverseNumberSymbol_borel m), LinearIsometryEquiv.norm_map]
  rfl

/-- At each desired inverse dilation rate, increasing the fixed inverse-count order
makes the inverse count small on the actual dilated column. -/
theorem broad_scaled_inverse_count (S : Sectors H) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {v : ℕ → H.E}
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) {a : ℕ → Amp}
    (ha : ∀ᶠ n in atTop, Amplitude (a n)) {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    ∃ m : ℕ, ∀ᶠ n in atTop, L n^ξ ≤ normAmp (a n) →
      ‖closingInverseNumber S c.hbar m (S.scaling (L n) (S.displacement (a n) (v n)))‖ ≤ L n^(-(k:ℝ)) := by
  let q := (k : ℝ)+2
  obtain ⟨m,hm⟩ := exists_nat_ge (q/ξ)
  have hm' : q ≤ ξ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hξ).mp hm
  refine ⟨m,?_⟩
  filter_upwards [broad_number_graph S hL hv 0, broad_displaced_count_concentration S hL hv ha hξ (k+1),
    hL.eventually_ge_atTop 2] with n hNorm hCount hL hSize
  have hOne : 1 ≤ L n := le_trans (by norm_num) hL
  have hPos := zero_lt_one.trans_le hOne
  have hK := Real.rpow_pos_of_pos hPos ξ
  obtain ⟨z,hz,hzN⟩ := hNorm
  rw [Nat.cast_zero,powerZero] at hz
  have hvN : ‖v n‖ ≤ L n := hz ▸ hzN
  rw [inverse_count_scaling S hPos]
  refine (inverse_count_cut S m hK.le _).trans ?_
  have hPoly : (1+L n^ξ)^(-(m:ℝ)) ≤ L n^(-q) := calc
    _ ≤ (L n^ξ)^(-(m:ℝ)) := Real.rpow_le_rpow_of_nonpos hK (by linarith)
      (neg_nonpos.mpr (Nat.cast_nonneg m))
    _ = L n^(ξ*(-(m:ℝ))) := (Real.rpow_mul hPos.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hOne (by linarith)
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ L n^(-((k+1 : ℕ):ℝ)) + L n^(-q) * L n :=
      add_le_add (hCount hSize) (mul_le_mul hPoly hvN (norm_nonneg _) (by positivity))
    _ = 2 * L n^(-((k+1 : ℕ):ℝ)) := by
      have he : L n^(-q)*L n = L n^(-((k+1 : ℕ):ℝ)) := by
        nth_rw 2 [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hPos]
        congr 1
        dsimp only [q]
        push_cast
        ring
      rw [he,two_mul]
    _ ≤ L n * L n^(-((k+1 : ℕ):ℝ)) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hPos]
      congr 1
      push_cast
      ring

end QG.Scalar.Dynamics.Radiation
