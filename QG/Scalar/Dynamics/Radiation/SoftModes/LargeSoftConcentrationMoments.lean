import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
import QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

/-! Centered ordinary energy moments for the displaced incident column. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Removal
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private moving_coherent_energy_action from QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep

variable {H : Hilbert} {c : Constants}

private theorem softConcentration_iteration (E : Spectrum H) (U : Unitary H H) (a : ℝ)
    {r F : ℝ} (hr : 1 ≤ r) (hF : 0 ≤ F) {N : ℕ}
    (hStep : ∀ p : ℝ, 0 ≤ p → p ≤ N → ∀ {v u w : H.E},
      Graph (E.power (p+1)) v u → Graph (E.power (p+1/2)) v w →
      ∃ z, Graph (E.mult fun e => ((e-a : ℝ) : ℂ)) (U v) (U z) ∧
        E.graphBound p z (2*‖u‖ + F*‖w‖))
    {v : H.E} {B : ℝ} (hB : 0 ≤ B)
    (hInit : ∀ p ∈ Icc (0 : ℝ) (N : ℝ), E.graphBound p v (B*r^p)) :
    ∃ z, Graph (E.mult fun e => ((e-a : ℝ) : ℂ)^N) (U v) z ∧
      ‖z‖ ≤ B*(2*r+F*r^(1/2 : ℝ))^N := by
  let f (e : ℝ) : ℂ := (e-a : ℝ)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  let K := 2*r+F*r^(1/2 : ℝ)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hIter : ∀ n : ℕ, n ≤ N → ∀ (u : H.E) G, 0 ≤ G →
      (∀ p ∈ Icc (0 : ℝ) (n : ℝ), E.graphBound p u (G*r^p)) →
      ∃ z, Graph (E.mult fun e => f e^n) (U u) z ∧ ‖z‖ ≤ G*K^n := by
    intro n
    induction n with
    | zero =>
      intro _ u G _ hu
      obtain ⟨w, hw, hN⟩ := hu 0 (by simp)
      rw [powerZero] at hw
      refine ⟨U u, by simpa only [pow_zero, one_smul] using graphConst E (U u) 1, ?_⟩
      simpa only [hw, LinearIsometryEquiv.norm_map, pow_zero, Real.rpow_zero, mul_one] using hN
    | succ n ih =>
      intro hn u G hG hu
      have hall (p : ℝ) (hp : p ∈ Icc (0 : ℝ) (n : ℝ)) :
          ∃ z, Graph (E.mult f) (U u) (U z) ∧ E.graphBound p z ((G*K)*r^p) := by
        have hpN : p ≤ (N : ℝ) := hp.2.trans (by exact_mod_cast (Nat.le_succ n).trans hn)
        obtain ⟨b, hb, hbN⟩ := hu (p+1) ⟨by linarith [hp.1], by
          rw [Nat.cast_succ]
          linarith [hp.2]⟩
        obtain ⟨w, hw, hwN⟩ := hu (p+1/2) ⟨by linarith [hp.1], by
          rw [Nat.cast_succ]
          linarith [hp.2]⟩
        obtain ⟨z, hz, q, hq, hqN⟩ := hStep p hp.1 hpN hb hw
        refine ⟨z, hz, q, hq, hqN.trans ?_⟩
        calc
          _ ≤ 2*(G*r^(p+1)) + F*(G*r^(p+1/2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hbN (by norm_num))
              (mul_le_mul_of_nonneg_left hwN hF)
          _ = _ := by
            rw [Real.rpow_add hr₀, Real.rpow_add hr₀, Real.rpow_one]
            dsimp only [K]
            ring
      obtain ⟨z, hz, _⟩ := hall 0 ⟨le_rfl, Nat.cast_nonneg n⟩
      obtain ⟨y, hy, hyN⟩ := ih ((Nat.le_succ n).trans hn) z (G*K) (mul_nonneg hG hK)
        (fun p hp => by
          obtain ⟨z', hz', hz'p⟩ := hall p hp
          exact (U.injective (graphUnique hz' hz)) ▸ hz'p)
      refine ⟨y, ?_, hyN.trans_eq (by rw [pow_succ']; ring)⟩
      have h := (graphProduct hf (hf.pow_const n) hz).mp hy
      change Graph (E.mult (fun e => f e^n * f e)) (U u) y at h
      simpa only [pow_succ] using h
  exact hIter N le_rfl v B hB hInit

/-- Each centered insertion is the sum of the free-energy action and a
linear field. On the family of incident graphs at scale `r` these cost
`2*r` and the exact removal norm times `√r`, respectively. -/
private theorem softConcentration_centeredMoments (S : Sectors H) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) →
      Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (weightAmp (labelWeight 1) g)) →
      Amplitude (weightAmp (linearRemovalWeight N)
        (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g)) →
      ∀ {r B : ℝ}, 1 ≤ r → 0 ≤ B → ∀ {v : H.E},
      (∀ p ∈ Icc (0 : ℝ) (N : ℝ), (S.fock c.hbar).energy.graphBound p v (B*r^p)) →
      let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
      ∃ z, Graph ((S.fock c.hbar).energy.mult fun e => ((e-a : ℝ) : ℂ)^N)
        (S.displacement g v) z ∧
        ‖z‖ ≤ B*(2*r+C*normAmp (weightAmp (linearRemovalWeight N)
          (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g))*r^(1/2 : ℝ))^N := by
  obtain ⟨C, hC, hLinear⟩ := softConcentration_half_energy (c := c) S N
  refine ⟨C, hC, ?_⟩
  intro g hg hg₁ hω hω₁ hWeight r B hr hB v hv a
  let E := (S.fock c.hbar).energy
  let G := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) g
  have hE := (S.energyScale c.quantum).nonnegative
  have hG : Amplitude G := amplitude_smul _ hω
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hG
  let F := C*normAmp (weightAmp (linearRemovalWeight N) G)
  have hF : 0 ≤ F := mul_nonneg hC.le (Real.sqrt_nonneg _)
  apply softConcentration_iteration E (S.displacement g) a hr hF _ hB hv
  intro p hp hpN u y w hy hw
  obtain ⟨z, hzu, hyz⟩ := (powerAdd hE 1 hp u y).mp (by
    simpa only [add_comm (1 : ℝ)] using hy)
  obtain ⟨y', hy', hy'N⟩ := powerMono hE (le_add_of_nonneg_right zero_le_one : p ≤ p+1) hy
  have he : Graph E.operator u (z-u) :=
    (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have hze : Graph (E.power p) (z-u) (y-y') := graphSub hyz hy'
  obtain ⟨l, hl, w', hw', hw'N⟩ := hLinear p hp hpN hG hWeight hX
    (show Graph (E.power (p+halfOrder)) u w from hw)
  have hMove := moving_coherent_energy_action S c.quantum hg hg₁ hω hω₁ hX
    (ε := 1) one_pos hzu he hl
  refine ⟨z-u+l, ?_, y-y'+w', ?_, ?_⟩
  · simpa only [one_pow, one_mul, inv_one, one_smul] using hMove
  · exact graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hze) (graphMem.mp hw'))
  · calc
      _ ≤ ‖y‖ + ‖y'‖ + ‖w'‖ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith only [hy'N, hw'N]

end QG.Scalar.Dynamics.Radiation
