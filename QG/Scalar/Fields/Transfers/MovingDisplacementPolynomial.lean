import QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

/-! Polynomial propagation of free-energy graphs through an ordinary displacement. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_free_step from QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

variable {H : Hilbert}

private theorem moving_displaced_power_one {S : Sectors H} {h : ℝ} (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (hg₁ : Amplitude (weightAmp (labelWeight 1) g))
    (hω : Amplitude (weightAmp (fun k => h * ‖k‖) g))
    (hω₁ : Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) g)))
    {X : Spectrum H} (hX : Stone X
      (fun t => S.displacement (t • (Complex.I • weightAmp (fun k => h * ‖k‖) g))))
    {v u e l : H.E} (hu : Graph ((S.fock h).energy.power 1) v u)
    (he : Graph (S.fock h).energy.operator v e) (hl : Graph X.operator v l) :
    Graph ((S.fock h).energy.power 1) (S.displacement g v)
      (S.displacement g (e + l + (pairAmp g (weightAmp (fun k => h * ‖k‖) g)).re • v + v)) := by
  rw [map_add]
  apply (powerOne _ _ _).mpr
  exact moving_free_graph_displacement hh S hg hg₁ hω hω₁ hX hu he hl

set_option maxHeartbeats 900000 in
/-- For every integer order the ordinary displacement acts on the maximal
shifted free-energy graph with polynomial cost in the weighted Stone label
and its free-energy mean. No number moment is required. -/
theorem moving_displacement_power_polynomial {h : ℝ} (S : Sectors H) (hh : 0 < h)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖) g) →
      Amplitude (weightAmp (fun k => h * ‖k‖) (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ),
        (∀ j < m, Amplitude (weightAmp (labelWeight (j + 1))
          (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ∧
          normAmp (weightAmp (labelWeight (j + 1))
            (Complex.I • weightAmp (fun k => h * ‖k‖) g)) ≤ B) →
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
          (S.fock h).energy.graphBound m (S.displacement g v)
            ((3 + C * B + |(pairAmp g (weightAmp (fun k => h * ‖k‖) g)).re|) ^ m * ‖z‖) := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, fun {g} _ _ _ _ B _ _ {v z} hz => ?_⟩
    have eq : v = z := (powerZero E v z).mp (by simpa only [Nat.cast_zero] using hz)
    refine ⟨S.displacement g v, ?_, ?_⟩
    · simpa only [Nat.cast_zero] using (powerZero E _ _).mpr rfl
    · simp [eq]
  | succ m ih =>
    obtain ⟨C₀,hC₀,hInd⟩ := ih
    obtain ⟨C₁,hC₁,hLinear⟩ := ordinary_linear_energy_graph S hh m
    refine ⟨C₀ + C₁, by positivity, fun {g} hg hg₁ hω hω₁ B hB hw {v z} hz => ?_⟩
    let f := Complex.I • weightAmp (fun k => h * ‖k‖) g
    let a := (pairAmp g (weightAmp (fun k => h * ‖k‖) g)).re
    have hf : Amplitude f := amplitude_smul Complex.I hω
    obtain ⟨X,hX⟩ := ordinaryStone_exists S hf
    obtain ⟨T,U,_,_,hU,_,hT,hTU,_⟩ :=
      hLinear hf (hw m (Nat.lt_succ_self m)).1 hX
    have hz' : Graph (E.power ((m : ℝ) + 1)) v z := by
      simpa only [Nat.cast_succ] using hz
    obtain ⟨e,we,he,hwe,heN⟩ := weighted_free_step S hh m hz'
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
      moving_displaced_power_one hh hg hg₁ hω hω₁ hX hu he hl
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

end QG.Scalar.Fields
