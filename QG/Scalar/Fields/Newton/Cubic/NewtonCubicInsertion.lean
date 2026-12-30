import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLift

/-! The original additive and linear profile insertions on the joint
moving core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private profile_additive_count profile_linear_count count_cut_mono from
  QG.Scalar.Fields.Newton.Profiles.NewtonProfileCount
open private joint_power_wave from QG.Boson.JointFlight

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

private theorem profile_insertion_free_bounds (S : Sectors H) (c : Constants)
    {L B t : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f)
    (hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (V : NewtonProfileInsertion S c L B t f) (p : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ j ≤ p,
      movingCoreBound V.additive j (j+2) C ∧ movingCoreBound V.linear j (j+2) C := by
  obtain ⟨C, hC, cols⟩ := newton_charge_columns S c p
  obtain ⟨A, X, R, hX, hA, hR, hPrice⟩ := cols hL B t hf hw
  have hSameA : A = V.additive := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact graphUnique (hA v) (V.additive_graph v)
  have hSameR : R = V.linear := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    apply smul_right_injective H.E Complex.I_ne_zero
    exact ((hX.2 _ _).mpr (hR v)).unique ((V.stone.2 _ _).mpr (V.linear_graph v))
  let D := C * normAmp (weightAmp (labelWeight (p+3)) f)
  refine ⟨max C D, (zero_le_one.trans hC).trans (le_max_left _ _), ?_⟩
  intro j hj
  rw [← hSameA, ← hSameR]
  exact ⟨movingCoreBound_mono (le_max_left C D) (hPrice j hj).1,
    movingCoreBound_mono (le_max_right C D) (hPrice j hj).2⟩

private theorem profile_joint_multiplier_im (S : Sectors H) (c : Constants) (L B t p : ℝ)
    {v x y : H.E} (hx : Graph ((S.jointEnergy c.hbar 1).power p) v x)
    (hy : Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v y) :
    (⟪x,y⟫_ℂ).im = 0 := by
  let A := newtonChargeComoving c L B t
  have hxWave := (joint_power_wave S c.hbar 1 p v x).mp hx
  have hyWave := (A.spectral_graph S freqMeas v y).mp hy
  apply (Complex.hasSum_im (S.inner x y)).unique
  apply hasSum_zero.congr_fun
  intro n
  let r (k : Shell n) : ℝ := (1 + (shellEnergy c.hbar 1).value n k)^p
  let s (k : Shell n) : ℝ := A.value n k
  have hReal : sectorInner (S.wave n x) (S.wave n y) =
      ((∫ k, ∑ i, r k * s k * ‖S.wave n v k i‖^2) : ℝ) := by
    rw [sectorInner, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hxWave n, hyWave n] with k hxk hyk
    rw [hxk, hyk, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj ((r k : ℂ) * S.wave n v k i) * ((s k : ℂ) * S.wave n v k i) =
      ((r k * s k * ‖S.wave n v k i‖^2 : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  rw [hReal, Complex.ofReal_im]

/-- The joint-core insertions realize the original physical graphs. The
additive insertion contributes a real diagonal pairing at every joint weight. -/
theorem newton_cubic_insertion (c : Constants) {L B t : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (hw : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (V : NewtonProfileInsertion completedSectors c L B t f) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    let U := newtonJointToFree S c
    ∃ A R : Module.End ℂ (movingEnergyCore J),
      (∀ v, U (A v) = V.additive (U v)) ∧ (∀ v, U (R v) = V.linear (U v)) ∧
      (∀ p : ℕ, ∀ v, (⟪movingCorePower J (p+p) v, (A v).val⟫_ℂ).im = 0) := by
  intro S J U
  let E := (S.fock c.hbar).energy
  let N := (S.fock c.hbar).number
  let A₀ := (movingEnergyCore E).subtype.comp (V.additive.comp U)
  let R₀ := (movingEnergyCore E).subtype.comp (V.linear.comp U)
  have hAdd (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (V.additive u).val = (V.additive u).val :=
    count_cut_mono N (by linarith) (profile_additive_count V a u hu)
  have hLin (a : ℝ) (_ha : 0 ≤ a) (u : movingEnergyCore E) (hu : N.P (Iic a) u.val = u.val) :
      N.P (Iic (a+11)) (V.linear u).val = (V.linear u).val :=
    count_cut_mono N (by linarith) (profile_linear_count V hf hw a u hu)
  have hPower (p : ℕ) (v : movingEnergyCore J) :
      A₀ v ∈ (J.power p).domain ∧ R₀ v ∈ (J.power p).domain := by
    obtain ⟨_, _, lift⟩ := newton_cubic_lift p 2
    obtain ⟨C, hC, hPrice⟩ := profile_insertion_free_bounds S c hL hf hw V p
    have hv := movingCorePower_graph J (p+2+3) v
    obtain ⟨_, ha, _⟩ := lift c V.additive hC (hPrice 0 (Nat.zero_le p)).1
      (hPrice p le_rfl).1 hAdd (U v) hv
    obtain ⟨_, hr, _⟩ := lift c V.linear hC (hPrice 0 (Nat.zero_le p)).2
      (hPrice p le_rfl).2 hLin (U v) hv
    exact ⟨ha.1, hr.1⟩
  let A := A₀.codRestrict (movingEnergyCore J) fun v =>
    (Submodule.mem_iInf _).mpr fun p => (hPower p v).1
  let R := R₀.codRestrict (movingEnergyCore J) fun v =>
    (Submodule.mem_iInf _).mpr fun p => (hPower p v).2
  refine ⟨A, R, fun _ => rfl, fun _ => rfl, ?_⟩
  intro p v
  exact profile_joint_multiplier_im S c L B t (↑(p+p))
    (movingCorePower_graph J (p+p) v) (V.additive_graph (U v))

end QG.Scalar.Fields
