import QG.Scalar.Laboratory.Resets.PathResetCoreWait
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Integration.Emission.RegisteredSignedWait
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! Polynomial joint graph control of the uncentered signed path wait. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Recognition QG.Spectral
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration

private theorem shortPath_consecutive_weights {H : Hilbert} (S : Sectors H)
    {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 1 ≤ M) (hab : a ≤ M * b)
    (m : ℕ) {v z : H.E} (hz : Graph ((S.jointEnergy b 1).power m) v z) :
    (S.jointEnergy a 1).graphBound m v (M ^ m * ‖z‖) := by
  let A := registrationShell 1 zero_le_one
  let f (a : ℝ) (s : RegistrationShell) := powerSymbol m (a * s.1.1 + s.1.2)
  have hf (a : ℝ) : Measurable (f a) := (powerMeas m).comp (by fun_prop)
  have hE (d : ℝ) {n : ℕ} (k : Shell n) : (freeTotal d k).1 = d * (freeTotal 1 k).1 := by
    simp only [freeTotal_time, Finset.mul_sum, one_mul]
  have hg (d : ℝ) (y : H.E) :
      Graph ((A.spectral S).mult (f d)) v y ↔ Graph ((S.jointEnergy d 1).power m) v y := by
    have hValue (n : ℕ) (k : Shell n) :
        f d (A.value n k) = powerSymbol m ((shellEnergy d 1).value n k) := by
      change powerSymbol m (d * (freeTotal 1 k).1 + (n : ℝ)) = _
      rw [shellEnergy_value, mul_one, hE d k]
    change Graph ((A.spectral S).mult (f d)) v y ↔
      Graph (((shellEnergy d 1).spectral S).mult (powerSymbol m)) v y
    rw [A.spectral_graph S (hf d) v y, (shellEnergy d 1).spectral_graph S (powerMeas m) v y]
    simp only [hValue]
  have hSym : ∀ s : RegistrationShell, ‖f a s‖ ≤ M ^ m * ‖f b s‖ := by
    rintro ⟨⟨e,n⟩,he,hn⟩
    have hM₀ := zero_le_one.trans hM
    have h₁ : 0 ≤ 1 + (a * e + n) := by positivity
    have h₂ : 0 ≤ 1 + (b * e + n) := by positivity
    have hLe : 1 + (a * e + n) ≤ M * (1 + (b * e + n)) := by
      nlinarith [mul_le_mul_of_nonneg_right hab he, mul_le_mul_of_nonneg_right hM hn]
    simp only [f, powerSymbol, Complex.norm_real, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (pow_nonneg h₁ _), Real.norm_of_nonneg (pow_nonneg h₂ _), ← mul_pow]
    exact pow_le_pow_left₀ h₁ hLe m
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (hf a) (hf b) ((hg b z).mpr hz)
    (show 0 ≤ M ^ m by positivity) (ae_of_all _ hSym)
  exact ⟨y, (hg a y).mp hy, hyN⟩

private theorem shortPath_scaling_graph {H : Hilbert} (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power m) v z) :
    (S.jointEnergy h 1).graphBound m (S.scaling L v) ‖z‖ := by
  have hL₀ := zero_lt_one.trans_le hL
  have hScaled := (rareReturn_incident_joint_dilation S hL₀ m v z).mpr hz
  simpa only [one_pow, one_mul, LinearIsometryEquiv.norm_map] using
    shortPath_consecutive_weights S hh.le (mul_nonneg hL₀.le hh.le) (le_refl (1 : ℝ))
      (by simpa only [one_mul] using le_mul_of_one_le_left hh.le hL) m hScaled

private theorem shortPath_inverse_scaling_graph {H : Hilbert} (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 1 ≤ L) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power m) v z) :
    (S.jointEnergy h 1).graphBound m ((S.scaling L).symm v) (L ^ m * ‖z‖) := by
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨y, hy, hyN⟩ := shortPath_consecutive_weights S (mul_nonneg hL₀.le hh.le) hh.le hL le_rfl m hz
  have hGraph := (rareReturn_incident_joint_dilation S hL₀ m ((S.scaling L).symm v)
    ((S.scaling L).symm y)).mp (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hy)
  exact ⟨_, hGraph, by simpa only [LinearIsometryEquiv.norm_map] using hyN⟩

variable {c : Constants} {x : Realized c}

private theorem shortPath_load_chart (w : Field x) (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (l : Layout) (r : ℝ) (i : Path) {L : ℝ} (hL : 0 < L) :
    QG.Scalar.Laboratory.pathResetLoadChart S w l r L i =
      (S.displacement (amplitude c.hbar (L • jointLoad l r i))).trans ((S.scaling L).trans x.J) := by
  let z := L • jointLoad l r i
  have hz : commutingShift z = 0 := by
    funext k a
    have hcoe : (⇑(0 : Test)) = (0 : Space3 → ℝ) := by simp
    have hzero : transform (0 : Space3 → ℝ) k = 0 := by
      rw [← hcoe, ← Labels.transformSchwartz_apply, map_zero, zero_apply]
    rcases a with ij | u
    · simp [z, jointLoad, momentumPulse, commutingShift, sc, fourierSlice, hzero]
    · cases u
      simp [z, jointLoad, momentumPulse, commutingShift, sc, fourierSlice, hzero]
  ext v
  have hKick := sharpReturn_firstKick_eq_ordinary A S B hx w z hz hL L⁻¹ (S.scaling L v)
  rw [mul_inv_cancel₀ hL.ne', one_smul,
    ← S.scaling_displacement hL (amplitude_valid c.quantum z)] at hKick
  simpa only [QG.Scalar.Laboratory.pathResetLoadChart, LinearIsometryEquiv.trans_apply, load, Pi.zero_apply,
    show momentumPulse 0 = 0 by simp [momentumPulse], add_zero, z] using hKick

private theorem shortPath_load_displacement_power (S : Sectors x.H) (l : Layout) (r : ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ L → ∀ (i : Path) {v y : x.H.E},
      Graph ((S.jointEnergy c.hbar 1).power m) v y →
      (S.jointEnergy c.hbar 1).graphBound m
        (S.displacement (amplitude c.hbar (t • jointLoad l r i)) v) (C * L ^ (2 * m) * ‖y‖) := by
  classical
  obtain ⟨K, hK, hPrice⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum m
  let N (i : Path) := normAmp (weightAmp (labelWeight (m + 2)) (amplitude c.hbar (jointLoad l r i)))
  let M : ℝ := ∑ i, N i
  have hN (i : Path) : 0 ≤ N i := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hN i
  refine ⟨(K * (1 + M) ^ 2) ^ m, by positivity, ?_⟩
  intro L t hL ht i v y hy
  let g := amplitude c.hbar (t • jointLoad l r i)
  have hg := amplitude_valid c.quantum (t • jointLoad l r i)
  have hw := weighted_amplitude_valid (m + 2) c.quantum (t • jointLoad l r i)
  have hwi := weighted_amplitude_valid (m + 2) c.quantum (jointLoad l r i)
  have hW : weightAmp (labelWeight (m + 2)) g =
      (t : ℂ) • weightAmp (labelWeight (m + 2)) (amplitude c.hbar (jointLoad l r i)) := by
    dsimp only [g]
    rw [amplitude_smul_label]
    funext k a
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hNorm : normAmp (weightAmp (labelWeight (m + 2)) g) ≤ L * M := by
    rw [hW, ← ampLp_norm (amplitude_smul (t : ℂ) hwi), ampLp_smul _ hwi, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm hwi]
    exact mul_le_mul ht (Finset.single_le_sum (fun j _ => hN j) (Finset.mem_univ i))
      (hN i) (zero_le_one.trans hL)
  have hNb : 1 + normAmp (weightAmp (labelWeight (m + 2)) g) ≤ L * (1 + M) := by
    rw [mul_add, mul_one]
    exact add_le_add hL hNorm
  obtain ⟨z, hz, hzN⟩ := hPrice hg hw hy
  refine ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hNb₀ : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m + 2)) g) :=
    add_nonneg zero_le_one (Real.sqrt_nonneg _)
  calc
    _ ≤ (K * (L * (1 + M)) ^ 2) ^ m := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNb₀ hNb 2) hK.le) m
    _ = _ := by rw [mul_pow L, mul_left_comm K, mul_pow, ← pow_mul, mul_comm]

/-- Every fixed output order of the literal signed comoving wait is
bounded by a fixed higher incident order, with a polynomial cost in
laboratory dilation. The bound is uniform in all four paths and real dates. -/
theorem short_path_wait_polynomial_graph (w : Field x) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (l : Layout) (r : ℝ) (m : ℕ) :
    ∃ (q p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (i : Path) (σ : ℝ),
      let E := S.jointEnergy c.hbar 1
      let U := QG.Scalar.Laboratory.pathResetComovingWait S w l r L i σ
      ∀ v y, Graph (E.power q) v y → E.graphBound m (U v) (C * L ^ p * ‖y‖) := by
  let E := S.jointEnergy c.hbar 1
  have hE : E.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨s, K, _, hK, hWait⟩ := hOrders.jointWait S hF (Nat.cast_nonneg m)
  let q := ⌈s⌉₊
  have hsq : s ≤ (q : ℝ) := Nat.le_ceil s
  obtain ⟨C₁, hC₁, hIn⟩ := shortPath_load_displacement_power S l r q
  obtain ⟨C₂, hC₂, hOut⟩ := shortPath_load_displacement_power S l r m
  refine ⟨q, 2 * q + 3 * m, C₂ * K * C₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL i σ
  dsimp only
  intro v y hy
  have hL₀ := zero_lt_one.trans_le hL
  let g := amplitude c.hbar (L • jointLoad l r i)
  let t := σ / L
  let u := S.displacement g v
  let vWait := x.J.symm (x.wait t (x.J (S.scaling L u)))
  obtain ⟨y₁, hy₁, h₁⟩ := hIn hL (show |L| ≤ L by rw [abs_of_pos hL₀]) i hy
  obtain ⟨y₂, hy₂, h₂⟩ := shortPath_scaling_graph S c.quantum hL q hy₁
  obtain ⟨y₃, hy₃, h₃⟩ := powerMono hE hsq hy₂
  obtain ⟨y₄, hy₄, h₄⟩ := hWait t (S.scaling L u) y₃ hy₃
  obtain ⟨y₅, hy₅, h₅⟩ := shortPath_inverse_scaling_graph S c.quantum hL m hy₄
  obtain ⟨y₆, hy₆, h₆⟩ := hOut hL (show |-L| ≤ L by rw [abs_neg, abs_of_pos hL₀]) i hy₅
  have hInv : (S.displacement g).symm =
      S.displacement (amplitude c.hbar ((-L) • jointLoad l r i)) := by
    change (S.displacement (amplitude c.hbar (L • jointLoad l r i))).symm = _
    rw [S.displacement_symm (amplitude_valid c.quantum _)]
    simp only [amplitude_smul_label, neg_smul]
  have hLiteral : QG.Scalar.Laboratory.pathResetComovingWait S w l r L i σ v =
      S.displacement (amplitude c.hbar ((-L) • jointLoad l r i)) ((S.scaling L).symm vWait) := by
    simp only [QG.Scalar.Laboratory.pathResetComovingWait, shortPath_load_chart w S A B hx l r i hL₀,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans, ← hInv, vWait, t, u, g]
  rw [hLiteral]
  refine ⟨y₆, hy₆, h₆.trans ?_⟩
  have hLinear : ‖y₃‖ ≤ C₁ * L ^ (2 * q) * ‖y‖ := (h₃.trans h₂).trans h₁
  have hLab : ‖y₅‖ ≤ L ^ m * (K * (C₁ * L ^ (2 * q) * ‖y‖)) :=
    h₅.trans (mul_le_mul_of_nonneg_left
      (h₄.trans (mul_le_mul_of_nonneg_left hLinear hK.le)) (by positivity))
  calc
    _ ≤ C₂ * L ^ (2 * m) * (L ^ m * (K * (C₁ * L ^ (2 * q) * ‖y‖))) :=
      mul_le_mul_of_nonneg_left hLab (by positivity)
    _ = _ := by
      rw [pow_add, show 3 * m = 2 * m + m by omega, pow_add]
      ring

end QG.Scalar.Fields
