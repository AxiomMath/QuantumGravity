import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRestoredGraphs
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Same-order graph bounds for restoring the fitted displacement. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open QG.Scalar.Geometry (x_smul xNorm_smul)
open private outgoing_weighted_centre_norm
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRestoredGraphs
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {x : Realized c}

/-- The data needed at integer order come from the unweighted
amplitude and the positive energy weighted label. -/
theorem largePhysicalRestore_displacement_integer (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ (s : ℝ) {g : Amp}, Amplitude g →
      X (m+2) (toEnergy c g) → xNorm (m+2) (toEnergy c g) ≤ B → normAmp g ≤ B →
      ∀ {v z : x.H.E}, Graph (x.F.energy.power m) v z →
      x.F.energy.graphBound m (S.displacement (s • g) v) ((K * (1+s^2))^m * ‖z‖) := by
  obtain ⟨C,hC,hDisplace⟩ := moving_displacement_power_polynomial_without_infrared S c.quantum m
  let A := (c.hbar * (2 : ℝ)^(m+2))*B + (Real.sqrt c.hbar * (2 : ℝ)^(m+2))*B
  have hA : 0 ≤ A := by dsimp [A]; positivity [c.quantum]
  let K := 3 + C*A + B*A
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC.le hA, mul_nonneg hB hA]
  refine ⟨K,hK,?_⟩
  intro s g hg hE hEN hgN v z hz
  let a := s • g
  have ha : Amplitude a := by
    change Amplitude ((s : ℂ) • g)
    exact amplitude_smul _ hg
  have haE : toEnergy c a = s • toEnergy c g := by
    funext k
    change Real.sqrt (c.hbar * ‖k‖) • (s • g k) =
      s • (Real.sqrt (c.hbar * ‖k‖) • g k)
    exact smul_comm _ _ _
  have haN : normAmp a ≤ |s| * B := by
    change normAmp (s • g) ≤ _
    rw [normAmp_real_smul s hg]
    exact mul_le_mul_of_nonneg_left hgN (abs_nonneg _)
  let ω (k : Space3) := c.hbar * ‖k‖
  have hω (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hωMeas : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hLabelMono (k : Space3) {j : ℕ} (hj : j ≤ m+1) :
      labelWeight j k ≤ labelWeight (m+1) k := by
    unfold labelWeight
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hLabelOne (k : Space3) : 1 ≤ labelWeight (m+1) k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_right (by positivity))
  have hW {w : Space3 → ℝ} (hw : Measurable w)
      (hDom : ∀ k, |w k| ≤ ω k * labelWeight (m+1) k) :
      Amplitude (weightAmp w a) ∧ normAmp (weightAmp w a) ≤ |s| * A := by
    have haX : X (m+2) (toEnergy c a) := haE.symm ▸ x_smul s hE
    have haEN : xNorm (m+2) (toEnergy c a) ≤ |s| * B := by
      rw [haE, xNorm_smul s hE]
      exact mul_le_mul_of_nonneg_left hEN (abs_nonneg _)
    obtain ⟨ht, htN⟩ := outgoing_weighted_centre_norm ha (m+1) haX hw hDom
    refine ⟨ht, htN.trans ?_⟩
    calc
      _ ≤ (c.hbar * (2 : ℝ)^(m+2))*(|s| * B) + (Real.sqrt c.hbar * (2 : ℝ)^(m+2))*(|s| * B) :=
        add_le_add (mul_le_mul_of_nonneg_left haN (by positivity [c.quantum]))
          (mul_le_mul_of_nonneg_left haEN (by positivity))
      _ = _ := by dsimp [A]; ring
  have hEnergy := hW hωMeas fun k => by
    rw [abs_of_nonneg (hω k)]
    exact le_mul_of_one_le_right (hω k) (hLabelOne k)
  have hEnergyLabel (j : ℕ) (hj : j ≤ m+1) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) a) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) a) ≤ |s| * A := by
    apply hW (hωMeas.mul (LabelBounds.measurable_labelWeight j))
    intro k
    change |ω k * labelWeight j k| ≤ _
    rw [abs_of_nonneg (mul_nonneg (hω k) (by unfold labelWeight; positivity))]
    exact mul_le_mul_of_nonneg_left (hLabelMono k hj) (hω k)
  have hE₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) a)) := by
    have hEq : weightAmp ω (weightAmp (labelWeight 1) a) =
        weightAmp (fun k => ω k * labelWeight 1 k) a := by
      funext k
      simp only [weightAmp, Complex.ofReal_mul, mul_smul]
    rw [hEq]
    exact (hEnergyLabel 1 (by omega)).1
  have hColumn (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω a)) ∧
        normAmp (weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω a)) ≤ |s| * A := by
    have hEq : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω a) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) a := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    obtain ⟨ht,htN⟩ := hEnergyLabel (j+1) (by omega)
    rw [hEq]
    refine ⟨amplitude_smul _ ht, ?_⟩
    simpa only [← ampLp_norm (amplitude_smul Complex.I ht), ampLp_smul _ ht,
      norm_smul, Complex.norm_I, one_mul, ampLp_norm ht] using htN
  rw [hF] at hz ⊢
  obtain ⟨y,hy,hyN⟩ := hDisplace ha hEnergy.1 hE₁ (|s| * A) (by positivity) hColumn hz
  refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (norm_nonneg _))⟩
  · exact add_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs : |s| ≤ 1+s^2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  have hProduct := mul_le_mul haN hEnergy.2 (Real.sqrt_nonneg _) (by positivity)
  calc
    _ ≤ 3 + C*(|s| * A) + (|s| * B)*(|s| * A) := add_le_add le_rfl hProduct
    _ = 3 + (C*A)*|s| + (B*A)*s^2 := by
      calc
        _ = 3 + (C*A)*|s| + (B*A)*(|s| ^ 2) := by ring
        _ = _ := by rw [sq_abs]
    _ ≤ 3*(1+s^2) + (C*A)*(1+s^2) + (B*A)*(1+s^2) := by
      exact add_le_add (add_le_add (by nlinarith [sq_nonneg s])
        (mul_le_mul_of_nonneg_left hs (by positivity)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    _ = _ := by dsimp [K]; ring

/-- The same real order is preserved at bounded counts by interpolation. -/
theorem largePhysicalRestore_displacement_bounded (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : ℝ} (hp : 0 ≤ p) {M : ℝ} :
    ∃ N : ℕ, ∀ {B : ℝ}, 0 ≤ B → ∃ K ≥ (1 : ℝ), ∀ {s : ℝ}, |s| ≤ M →
      ∀ {g : Amp}, Amplitude g →
      X (N+2) (toEnergy c g) → xNorm (N+2) (toEnergy c g) ≤ B → normAmp g ≤ B →
      ∀ {v z : x.H.E}, Graph (x.F.energy.power p) v z →
      x.F.energy.graphBound p (S.displacement (s • g) v) (K * ‖z‖) := by
  obtain ⟨n,hn⟩ := exists_nat_ge p
  let N := n+1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hpN : p ≤ (N : ℝ) := hn.trans (Nat.cast_le.mpr (Nat.le_succ _))
  let θ := p/(N : ℝ)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp hN.le, (div_le_one hN).mpr hpN⟩
  have hEq : (N : ℝ)*θ = p := by dsimp only [θ]; field_simp
  refine ⟨N,fun {B} hB => ?_⟩
  obtain ⟨K,hK,hInteger⟩ := largePhysicalRestore_displacement_integer S hF N hB
  let C := (K*(1+M^2))^N
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK (by nlinarith))
  refine ⟨C,hC,?_⟩
  intro s hs g hg hE hEN hgN v z hz
  let U := unitaryOp (S.displacement (s • g))
  let E := x.F.energy
  have hE₀ : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hU : ‖U‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hC)
    intro v
    change ‖S.displacement (s • g) v‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have hPrice (u w : x.H.E) (hw : Graph (E.power N) u w) :
      E.graphBound N (U u) (C * ‖w‖) := by
    obtain ⟨y,hy,hyN⟩ := hInteger s hg hE hEN hgN hw
    refine ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hs₂ : s^2 ≤ M^2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    exact pow_le_pow_left₀ (by positivity [zero_le_one.trans hK])
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs₂) (zero_le_one.trans hK)) _
  have hz' : Graph (E.power ((N : ℝ)*θ)) v z := hEq.symm ▸ hz
  change E.graphBound p (U v) (C * ‖z‖)
  simpa only [hEq] using powerGraphBoundInterpolate E E hE₀ hE₀ hN.le hN.le U
    (zero_le_one.trans hC) hU hPrice θ hθ v z hz'

end QG.Scalar.Dynamics.Radiation
