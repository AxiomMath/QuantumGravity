import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale
import QG.Boson.JointFlight
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-! Polynomial graph propagation for the drift in the joint occupation and energy graph. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

variable {H : Hilbert}

private theorem reached_joint_energy_one {S : Sectors H} {h : ℝ} (hh : 0 < h)
    {v u : H.E} (hu : Graph ((S.jointEnergy h 1).power 1) v u) :
    ∃ z, Graph ((S.fock h).energy.power 1) v z := by
  obtain ⟨e, _, he, _, _⟩ := S.energy_jointPower hh (show (0 : ℝ) ≤ 1 by norm_num) 0
    (by simpa only [zero_add, Nat.cast_one] using hu)
  exact ⟨e+v, (powerOne _ _ _).mpr he⟩

private theorem reached_joint_step {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative) (m : ℕ)
    {v z : H.E} (hz : Graph (E.power (↑m + 1)) v z) :
    ∃ e w, Graph E.operator v e ∧ Graph (E.power m) e w ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨u, hu, _⟩ := powerMono hE (by linarith : (1 : ℝ) ≤ ↑m + 1) hz
  obtain ⟨w, hw, hN⟩ := powerMono hE (by linarith : (m : ℝ) ≤ ↑m + 1) hz
  have he : Graph E.operator v (u-v) := (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have hzu : Graph (E.power m) u z :=
    (powerProduct hE hu (m : ℝ) z).mpr (by simpa only [add_comm (1 : ℝ)] using hz)
  refine ⟨u-v, z-w, he, graphMem.mpr ((E.power m).graph.sub_mem (graphMem.mp hzu) (graphMem.mp hw)), ?_⟩
  exact (norm_sub_le _ _).trans (by linarith)

private theorem reached_joint_displaced_power_one {S : Sectors H} {h : ℝ} (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (labelWeight 1) g))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖ + 1) g))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖ + 1) (weightAmp (labelWeight 1) g)))
    {X : Spectrum H} (hX : Stone X
      (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g))))
    {v u e l : H.E} (hu : Graph ((S.jointEnergy h 1).power 1) v u)
    (he : Graph (S.jointEnergy h 1).operator v e) (hl : Graph X.operator v l) :
    Graph ((S.jointEnergy h 1).power 1) (S.displacement g v)
      (S.displacement g (e + l + (pairAmp g (weightAmp (fun k => h * ‖k‖ + 1) g)).re • v + v)) := by
  rw [map_add]
  apply (powerOne _ _ _).mpr
  obtain ⟨y, hy⟩ := reached_joint_energy_one hh hu
  have hw : Measurable (fun k : Space3 => h * ‖k‖ + 1) := by fun_prop
  change Graph (Spectrum.operator ((sharpAdditiveObservable _ hw).spectral S)) _ _ at he ⊢
  exact sharpAdditiveObservable_graph_displacement hh S hw hg hg₁ hω hω₁ hX hy he hl

set_option maxHeartbeats 950000 in
/-- The ordinary displacement preserves each full integer joint energy
and occupation graph, at a polynomial cost in the indicated labels. -/
theorem rareReturn_reached_displacement_joint_power {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (labelWeight (j + 1))
          (Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g)) ∧
          normAmp (weightAmp (labelWeight (j + 1))
            (Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g)) ≤ B) →
        ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
          (S.jointEnergy h 1).graphBound m (S.displacement g v)
            ((3 + C * B + |(pairAmp g (weightAmp (fun k => h * ‖k‖ + 1) g)).re|) ^ m * ‖z‖) := by
  let E := (S.jointEnergy h 1)
  have hE := S.joint_nonnegative hh zero_le_one
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {g} _ _ _ _ B _ _ {v z} hz => ?_⟩
    have eq : v = z := (powerZero E v z).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement g v, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero E _ _).mpr rfl
    · simp [eq]
  | succ m ih =>
    obtain ⟨C₀,hC₀,hInd⟩ := ih
    obtain ⟨C₁,hC₁,hLinear⟩ := ordinary_linear_graph_on_scale S hh (S.jointScale hh zero_le_one) m
    refine ⟨C₀ + C₁, by positivity, fun {g} hg hg₁ hω hω₁ B hB hw {v z} hz => ?_⟩
    let f := Complex.I • weightAmp (fun k => h * ‖k‖ + 1) g
    let a := (pairAmp g (weightAmp (fun k => h * ‖k‖ + 1) g)).re
    have hf : Amplitude f := amplitude_smul Complex.I hω
    obtain ⟨X,hX⟩ := ordinaryStone_exists S hf
    obtain ⟨T,U,_,_,hU,_,hT,hTU,_⟩ :=
      hLinear hf (hw m (Nat.lt_succ_self m)).1 hX
    have hz' : Graph (E.power ((m : ℝ) + 1)) v z := by
      simpa only [Nat.cast_succ] using hz
    obtain ⟨e,we,he,hwe,heN⟩ := reached_joint_step hE m hz'
    obtain ⟨wv,hwv,hvN⟩ := powerMono hE (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) hz'
    obtain ⟨u,hu,_⟩ := powerMono hE
      (by linarith only [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) hz'
    have hv : v = graphInverse E 1 (graphInverse E m z) := by
      rw [← graphInverse_add hE]
      apply (graphInverse_iff hE (1 + m) _ _).mp
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using hz'
    let l := T (graphInverse E m z)
    have hl : Graph X.operator v l := by rw [hv]; exact hT _
    have hwl : Graph (E.power m) l (U z) :=
      (graphInverse_iff hE m _ _).mpr (hTU z)
    have hlN : ‖U z‖ ≤ C₁ * B * ‖z‖ := by
      apply (U.le_opNorm z).trans
      exact mul_le_mul_of_nonneg_right
        (hU.trans (mul_le_mul_of_nonneg_left (hw m (Nat.lt_succ_self m)).2 hC₁.le))
        (norm_nonneg _)
    let y := e + l + a • v + v
    let q := we + U z + a • wv + wv
    have hy : Graph (E.power m) y q := by
      apply graphMem.mpr
      have ha := (E.power m).graph.smul_mem (a : ℂ) (graphMem.mp hwv)
      have hadd := (E.power m).graph.add_mem (graphMem.mp hwe) (graphMem.mp hwl)
      simpa only [y, q, Complex.coe_smul, Prod.mk_add_mk, Prod.smul_mk] using
        (E.power m).graph.add_mem ((E.power m).graph.add_mem hadd ha) (graphMem.mp hwv)
    have hyN : ‖q‖ ≤ (3 + C₁ * B + |a|) * ‖z‖ := by
      calc
        ‖q‖ ≤ ‖we‖ + ‖U z‖ + ‖a • wv‖ + ‖wv‖ := by
          calc
            _ ≤ ‖we + U z + a • wv‖ + ‖wv‖ := norm_add_le _ _
            _ ≤ (‖we + U z‖ + ‖a • wv‖) + ‖wv‖ :=
              add_le_add_left (norm_add_le _ _) _
            _ ≤ _ := add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
        _ ≤ (2 * ‖z‖) + (C₁ * B * ‖z‖) + (|a| * ‖z‖) + ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
        _ = _ := by ring
    have hDy : Graph (E.power 1) (S.displacement g v) (S.displacement g y) :=
      reached_joint_displaced_power_one hh hg hg₁ hω hω₁ hX hu he hl
    obtain ⟨q',hq',hN'⟩ := hInd hg hg₁ hω hω₁ B hB
      (fun j hj => hw j (hj.trans (Nat.lt_succ_self m))) hy
    refine ⟨q', ?_, ?_⟩
    · have hp := (powerProduct hE hDy m q').mp hq'
      rw [add_comm (1 : ℝ)] at hp
      simpa only [Nat.cast_succ] using hp
    · let K := 3 + (C₀ + C₁) * B + |a|
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hK₀ : 3 + C₀ * B + |a| ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₁.le hB]
      have hK₁ : 3 + C₁ * B + |a| ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC₀.le hB]
      calc
        ‖q'‖ ≤ (3 + C₀ * B + |a|)^m * ‖q‖ := hN'
        _ ≤ K^m * (K * ‖z‖) := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) hK₀ _) (hyN.trans ?_)
            (norm_nonneg _) (pow_nonneg hK _)
          exact mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)
        _ = K^(m+1) * ‖z‖ := by rw [pow_succ, mul_assoc]

/-- An annular drift label has a polynomial price in the true joint graph. -/
theorem rareReturn_reached_annular_displacement_joint_power {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
      ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
        let W := (1+R)^m * (1+r^(-3/4 : ℝ))
        (S.jointEnergy h 1).graphBound m (S.displacement g v)
          ((3 + C*((h*R+1)*W*normAmp g) + (h*R+1)*(normAmp g)^2)^m * ‖z‖) := by
  obtain ⟨C, hC, hPoly⟩ := rareReturn_reached_displacement_joint_power S hh m
  refine ⟨C, hC, ?_⟩
  intro r R hr hR g hg hSupport v z hz W
  let ω (k : Space3) := h*‖k‖+1
  let W₁ := (1+R)^1 * (1+r^(-3/4 : ℝ))
  have hωm : Measurable ω := (measurable_const.mul continuous_norm.measurable).add_const 1
  have hω₀ (k : Space3) : 0 ≤ ω k := by dsimp [ω]; positivity
  have hLabel (j : ℕ) (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
      labelWeight j k ≤ (1+R)^j * (1+r^(-3/4 : ℝ)) := by
    dsimp only [labelWeight]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) j)
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num)) 1)
      (by positivity) (by positivity)
  have hSome : ∀ᵐ k ∂volume, g k ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    hSupport.mono fun _ h hg' => by by_contra hz; exact hg' (h hz)
  have hg₁ : Amplitude (weightAmp (labelWeight 1) g) := (closing_weighted_amplitude hg
    (LabelBounds.measurable_labelWeight 1) (show 0 ≤ W₁ by dsimp [W₁]; positivity)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (by dsimp [labelWeight]; positivity)]
      exact hLabel 1 k (hk hnz))).1
  obtain ⟨hω, hNω⟩ := closing_weighted_amplitude hg hωm (by positivity : 0 ≤ h*R+1)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (hω₀ k)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) 1)
  have hWeighted (j : ℕ) (hj : j ≤ m) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤ (h*R+1)*W*normAmp g := by
    apply closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight j))
      (by dsimp [W]; positivity)
    filter_upwards [hSome] with k hk hnz
    change |ω k * labelWeight j k| ≤ (h * R + 1) * W
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
    apply mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) 1) _
      (by dsimp [labelWeight]; positivity) (by positivity)
    exact (hLabel j k (hk hnz)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hj) (by positivity))
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he : weightAmp ω (weightAmp (labelWeight 1) g) =
        weightAmp (fun k => ω k * labelWeight 1 k) g := by funext k i; simp [weightAmp, mul_assoc]
    rw [he]
    exact (closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight 1))
      (show 0 ≤ (h*R+1)*W₁ by dsimp [W₁]; positivity) (hSome.mono fun k hk hnz => by
        change |ω k * labelWeight 1 k| ≤ (h * R + 1) * W₁
        rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
        exact mul_le_mul (add_le_add_left (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) 1) (hLabel 1 k (hk hnz))
          (by dsimp [labelWeight]; positivity) (by positivity))).1
  have hB : 0 ≤ (h*R+1)*W*normAmp g := by dsimp [W, normAmp]; positivity
  have hStone (j : ℕ) (hj : j < m) :
      let f := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)
      Amplitude f ∧ normAmp f ≤ (h*R+1)*W*normAmp g := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨hf, hfN⟩ := hWeighted (j+1) (Nat.succ_le_of_lt hj)
    have hIf := amplitude_smul Complex.I hf
    refine ⟨hIf, ?_⟩
    rw [← ampLp_norm hIf, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf]
    exact hfN
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ (h*R+1)*(normAmp g)^2 := by
    calc
      _ ≤ ‖pairAmp g (weightAmp ω g)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp g * normAmp (weightAmp ω g) := pair_bound hg hω
      _ ≤ normAmp g * ((h*R+1)*normAmp g) := mul_le_mul_of_nonneg_left hNω (by dsimp [normAmp]; positivity)
      _ = _ := by ring
  obtain ⟨y, hy, hN⟩ := hPoly hg hg₁ hω hω₁ _ hB hStone hz
  refine ⟨y, hy, hN.trans ?_⟩
  gcongr

end QG.Scalar.Fields
