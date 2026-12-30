import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
import QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff
import QG.Spectral.Transport

/-! The native occupation cutoff of the two physical waves restricts the
common ordered count tower before either dated merge. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Spectral
open QG.Scalar.Microscopic QG.Scalar.Records
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts

namespace QG.Scalar.Evaporation.ClockJoinCountWindow

open ClockJoinCoherentCoordinates
open private expPart doubled coord ampCoordinates ampCoordinates_inner
  input_coordinates_exists from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation
open private cartesianAmp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private mem_jointCountPairs countSpectrum_empty from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

private abbrev ρ : ℝ := 1 / 2

private def dampSymbol (t : ℝ) : ℂ := (ρ ^ max t 0 : ℝ)

private theorem dampSymbol_bb : IsBoundedBorel dampSymbol := by
  refine ⟨?_, 1, fun t => ?_⟩
  · unfold dampSymbol
    exact ((Real.continuous_const_rpow (by norm_num : ρ ≠ 0)).comp
      (continuous_id.max continuous_const)).measurable.complex_ofReal
  · rw [dampSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (le_max_right _ _)

private theorem dampSymbol_nat (n : ℕ) : dampSymbol n = (ρ : ℂ) ^ n := by
  rw [dampSymbol, max_eq_left (Nat.cast_nonneg _), Real.rpow_natCast, Complex.ofReal_pow]

private theorem dampPower_injective : Function.Injective (fun n : ℕ => (ρ : ℂ) ^ n) := by
  intro n m he
  simp only [← Complex.ofReal_pow] at he
  exact pow_right_injective₀ (show 0 < ρ by norm_num) (show ρ ≠ 1 by norm_num)
    (Complex.ofReal_injective he)

variable {c : Constants} (x : Realized c)

/-- The original single-wave native number projection. -/
def nativeCount (n : ℕ) : Op x.H := x.F.number.P {(n : ℝ)}

private def damp : Op x.H := x.F.number.bounded dampSymbol

private theorem number_transport :
    Transported ((visitSectors x).fock c.hbar).number x.F.number (LinearIsometryEquiv.refl ℂ x.H.E) := by
  intro B hB v
  apply (visitSectors x).ext
  intro n
  filter_upwards [((visitSectors x).fock c.hbar).count B hB n v, x.F.count B hB n v] with k h₁ h₂
  exact h₁.trans h₂.symm

private theorem damp_exp {f : Amp} (hf : Amplitude f) :
    damp x (x.F.expVec f) = x.F.expVec ((ρ : ℂ) • f) := by
  let S := visitSectors x
  have he := transportBounded (number_transport x) dampSymbol_bb (x.F.expVec f)
  change (S.fock c.hbar).number.bounded dampSymbol (x.F.expVec f) = damp x (x.F.expVec f) at he
  apply S.ext
  intro n
  have hb := ShellObservable.number.spectral_bounded S dampSymbol_bb n (x.F.expVec f)
  change S.wave n ((S.fock c.hbar).number.bounded dampSymbol (x.F.expVec f)) =ᵐ[volume]
    fun k => dampSymbol n • S.wave n (x.F.expVec f) k at hb
  rw [he] at hb
  filter_upwards [hb, x.F.exponential f hf n, x.F.exponential _ (amplitude_smul (ρ : ℂ) hf) n]
    with k h₁ h₂ h₃
  change x.F.wave n (damp x (x.F.expVec f)) k = dampSymbol n • x.F.wave n (x.F.expVec f) k at h₁
  change x.F.wave n (damp x (x.F.expVec f)) k = x.F.wave n (x.F.expVec ((ρ : ℂ) • f)) k
  rw [h₁, h₂, h₃, dampSymbol_nat, exponential_scale]
  rfl

private theorem nativeCount_diagonal (v : x.H.E) :
    Diagonal x.F.number (fun n => nativeCount x n v) (fun n : ℕ => (n : ℝ)) := by
  intro B hB n
  change x.F.number.P B (x.F.number.P {(n : ℝ)} v) = if (n : ℝ) ∈ B then nativeCount x n v else 0
  have he := DFunLike.congr_fun (x.F.number.inter B {(n : ℝ)} hB (measurableSet_singleton _)) v
  change x.F.number.P (B ∩ {(n : ℝ)}) v = x.F.number.P B (x.F.number.P {(n : ℝ)} v) at he
  rw [← he]
  by_cases hn : (n : ℝ) ∈ B
  · rw [show B ∩ {(n : ℝ)} = {(n : ℝ)} from Set.inter_eq_right.mpr (by simpa using hn), ite_eq_left hn]
    rfl
  · rw [show B ∩ {(n : ℝ)} = ∅ from by ext t; simp only [mem_inter_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]; rintro ht rfl; exact hn ht,
      ite_eq_right hn, countSpectrum_empty, zero_apply]

private theorem damp_nativeCount (n : ℕ) (v : x.H.E) :
    damp x (nativeCount x n v) = (ρ : ℂ) ^ n • nativeCount x n v := by
  rw [damp, (nativeCount_diagonal x v).boundedAt dampSymbol_bb n, dampSymbol_nat]

private def scaled (t : ℂ) (f : ValidAmp) : ValidAmp :=
  ⟨t • f.val, amplitude_smul t f.property⟩

private theorem ampCoordinates_scaled (t : ℂ) (f : ValidAmp) :
    ampCoordinates (scaled t f) = t • ampCoordinates f := by
  apply PiLp.ext
  intro j
  change cartesianAmp (scaled t f).property j = t • cartesianAmp f.property j
  apply Lp.ext
  filter_upwards [((scaled t f).property.1 j).coeFn_toLp, (f.property.1 j).coeFn_toLp,
    Lp.coeFn_smul t (cartesianAmp f.property j)] with k ha hf hs
  change (cartesianAmp f.property j : Space3 → ℂ) k = f.val k j at hf
  rw [ha, hs, Pi.smul_apply, hf]
  rfl

private theorem doubled_scaled (t : ℂ) (p : ValidAmp × ValidAmp) :
    doubled ampCoordinates (scaled t p.1, scaled t p.2) = t • doubled ampCoordinates p := by
  change WithLp.toLp 2 (ampCoordinates (scaled t p.1), ampCoordinates (scaled t p.2)) = _
  rw [ampCoordinates_scaled, ampCoordinates_scaled]
  rfl

private theorem pair_smul_both {H K L : Hilbert} (S : Split H K L)
    (a b : ℂ) (v : H.E) (w : K.E) :
    S.pair (a • v) (b • w) = (a * b) • S.pair v w := by
  change pairWith S (b • w) (a • v) = _
  rw [map_smul]
  change a • pairWith (swapLegs S) v (b • w) = _
  rw [map_smul, smul_smul]
  rfl

private theorem orderedProduct_scale {H : Hilbert} (S : TensorModel H) (t : ℂ) (v : H.E)
    (z : (S.carrier 0).E) (n : ℕ) :
    orderedProduct S n (fun _ => t • v) z = t ^ n • orderedProduct S n (fun _ => v) z := by
  induction n with
  | zero => simp [orderedProduct]
  | succ n ih =>
    change (S.split n).pair (t • v) (orderedProduct S n (fun _ => t • v) z) =
      t ^ (n + 1) • (S.split n).pair v (orderedProduct S n (fun _ => v) z)
    rw [ih, pair_smul_both, pow_succ, mul_comm t]

private theorem expPart_scale {H : Hilbert} (S : TensorModel H) (t : ℂ) (v : H.E) (n : ℕ) :
    expPart S (t • v) n = t ^ n • expPart S v n := by
  rw [expPart, expPart, orderedProduct_scale, smul_comm]

variable (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private def jointDamp : Op (J).total := tensorOperator (J).joint (damp x) (damp x)

private theorem input_exp_coordinate (p : ValidAmp × ValidAmp) (n : ℕ) :
    physicalInputCoordinates x h s ((J).joint.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) n =
      expPart physicalModel (doubled ampCoordinates p) n := by
  exact congrArg (fun w : (CountSum physicalModel).E => w n)
    ((input_coordinates_exists x (J).joint physicalModel ampCoordinates ampCoordinates_inner).choose_spec p)

private theorem coordinate_jointDamp (v : (J).total.E) (n : ℕ) :
    physicalInputCoordinates x h s (jointDamp x h s v) n =
      (ρ : ℂ) ^ n • physicalInputCoordinates x h s v n := by
  let W := (coord physicalModel n).comp (physicalInputCoordinates x h s).toContinuousLinearMap
  have hOp : W.comp (jointDamp x h s) = (ρ : ℂ) ^ n • W := by
    apply onTotal (coherent_pairs_total x (J).joint)
    intro p
    change physicalInputCoordinates x h s
        (jointDamp x h s ((J).joint.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val))) n =
      (ρ : ℂ) ^ n • physicalInputCoordinates x h s
        ((J).joint.pair (x.F.expVec p.1.val) (x.F.expVec p.2.val)) n
    rw [jointDamp, tensorOperator_pair, damp_exp x p.1.property, damp_exp x p.2.property,
      input_exp_coordinate]
    change physicalInputCoordinates x h s
        ((J).joint.pair (x.F.expVec (scaled (ρ : ℂ) p.1).val) (x.F.expVec (scaled (ρ : ℂ) p.2).val)) n = _
    rw [input_exp_coordinate x h s (scaled (ρ : ℂ) p.1, scaled (ρ : ℂ) p.2), doubled_scaled, expPart_scale]
  exact DFunLike.congr_fun hOp v

/-- A pair in the native `i` and `j` sectors has joined coordinates only at `i + j`. -/
theorem physicalInputCoordinates_pair_count (i j n : ℕ) (v w : x.H.E)
    (hn : n ≠ i + j) :
    physicalInputCoordinates x h s ((J).joint.pair (nativeCount x i v) (nativeCount x j w)) n = 0 := by
  let u := (J).joint.pair (nativeCount x i v) (nativeCount x j w)
  have hD : jointDamp x h s u = (ρ : ℂ) ^ (i + j) • u := by
    dsimp only [u]
    rw [jointDamp, tensorOperator_pair, damp_nativeCount, damp_nativeCount,
      pair_smul_both, ← pow_add]
  have he := coordinate_jointDamp x h s u n
  rw [hD, map_smul] at he
  change (ρ : ℂ) ^ (i + j) • physicalInputCoordinates x h s u n =
    (ρ : ℂ) ^ n • physicalInputCoordinates x h s u n at he
  have hz : ((ρ : ℂ) ^ (i + j) - (ρ : ℂ) ^ n) • physicalInputCoordinates x h s u n = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun e => hn (dampPower_injective e).symm)

/-- The joint native count cutoff is taken on the original input split. -/
def nativeJointCutoff (cap : ℕ) : Op (J).total :=
  jointCountProjection (J).joint (nativeCount x) (nativeCount x) cap

/-- Every joined degree above the total native count cutoff vanishes on its full range. -/
theorem physicalInputCoordinates_jointCutoff (cap n : ℕ) (hn : cap < n) (v : (J).total.E) :
    physicalInputCoordinates x h s (nativeJointCutoff x h s cap v) n = 0 := by
  let W := (coord physicalModel n).comp (physicalInputCoordinates x h s).toContinuousLinearMap
  have hOp : W.comp (nativeJointCutoff x h s cap) = 0 := by
    apply onTotal (pairTotal (J).joint)
    rintro ⟨a, b⟩
    change W (nativeJointCutoff x h s cap ((J).joint.pair a b)) = 0
    rw [nativeJointCutoff, jointCountProjection, sum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := (mem_jointCountPairs cap p).mp hp
    change W (tensorOperator (J).joint (nativeCount x p.1) (nativeCount x p.2) ((J).joint.pair a b)) = 0
    rw [tensorOperator_pair]
    exact physicalInputCoordinates_pair_count x h s p.1 p.2 n a b (by omega)
  exact DFunLike.congr_fun hOp v

theorem physicalInputCoordinates_supported (cap n : ℕ) (hn : cap < n) (v : (J).total.E)
    (hv : nativeJointCutoff x h s cap v = v) : physicalInputCoordinates x h s v n = 0 := by
  rw [← hv]
  exact physicalInputCoordinates_jointCutoff x h s cap n hn v

end QG.Scalar.Evaporation.ClockJoinCountWindow
