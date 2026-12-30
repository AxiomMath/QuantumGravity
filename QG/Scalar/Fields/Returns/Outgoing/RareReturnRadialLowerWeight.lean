import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedShift

/-! Bounded representatives of homogeneous graph weights on the installed lab-energy interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical RadialGroup LogMass

open private fockEnergy_nonnegative fock_graph_bounded
  from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private rareReturn_insert_displacement_in_low from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

variable {c : Constants} {x : Realized c}

private def rareReturn_bandSymbol (B q : ℝ) : ℝ → ℂ :=
  (Icc 0 B).indicator (radialFockEnergySymbol 0 q)

private theorem rareReturn_bandSymbol_bb (B : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    IsBoundedBorel (rareReturn_bandSymbol B q) := by
  refine ⟨(radialFockEnergySymbol_measurable 0 q).indicator measurableSet_Icc, (max B 0)^q, ?_⟩
  intro e
  by_cases he : e ∈ Icc 0 B
  · rw [rareReturn_bandSymbol, indicator_of_mem he, radialFockEnergySymbol, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he.1 _)]
    exact Real.rpow_le_rpow he.1 (he.2.trans (le_max_left _ _)) hq
  · simp [rareReturn_bandSymbol, he, Real.rpow_nonneg (le_max_right B 0) q]

/-- This multiplier agrees with the maximal homogeneous graph on the
installed band and discards inputs above the band. -/
def rareReturn_lowerWeight (x : Realized c) (B q : ℝ) : Op x.H :=
  x.F.energy.bounded (rareReturn_bandSymbol B q)

theorem rareReturn_lowerWeight_graph {B q : ℝ} (hq : 0 ≤ q) {u : x.H.E}
    (hu : boundedEnergy x B u) :
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u (rareReturn_lowerWeight x B q u) := by
  let E := x.F.energy
  have he : (Iic B)ᶜ = Ioi B := compl_Iic
  have hp : E.P (Ioi B) u = 0 := by
    have h := rareReturn_spectral_compl E B u
    rw [show E.P (Iic B) u = u from hu, add_eq_left] at h
    exact h
  have hl : ∀ᵐ e ∂E.law u, e ∈ Iic B :=
    ae_iff.mpr (by change E.law u (Iic B)ᶜ = 0; rw [he]; exact (lawZero E measurableSet_Ioi u).mpr hp)
  have hf := radialFockEnergySymbol_measurable 0 q
  have hb := rareReturn_bandSymbol_bb B hq
  rw [graphCongr E hf hb.1 (by
    filter_upwards [positiveAE (fockEnergy_nonnegative x.F) u, hl] with e he₀ heB
    exact (indicator_of_mem (show e ∈ Icc 0 B from ⟨he₀, heB⟩) _).symm)]
  exact graphBounded _ hb u

theorem rareReturn_lowerWeight_le_graph {B q : ℝ} (hq : 0 ≤ q) {u w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    ‖rareReturn_lowerWeight x B q u‖ ≤ ‖w‖ := by
  let E := x.F.energy
  have hf := radialFockEnergySymbol_measurable 0 q
  have he : ind (Icc 0 B) * radialFockEnergySymbol 0 q = rareReturn_bandSymbol B q := by
    funext e
    by_cases he : e ∈ Icc 0 B <;> simp [rareReturn_bandSymbol, ind, he]
  have h := boundedAfterGraph hf (indBB (measurableSet_Icc (a := (0 : ℝ)) (b := B))) hw
  rw [he, boundedInd E measurableSet_Icc] at h
  have hu := graphBounded E (rareReturn_bandSymbol_bb B hq) u
  rw [show rareReturn_lowerWeight x B q u = E.P (Icc 0 B) w from graphUnique hu h]
  exact (fromSpectral E).toEvents.contract measurableSet_Icc w

theorem rareReturn_lowerWeight_count {B q : ℝ} (hq : 0 ≤ q) {N : ℕ} {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (rareReturn_lowerWeight x B q u) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [fock_energy_bounded_wave x.F (rareReturn_bandSymbol_bb B hq) n u,
    (finiteCount_iff N u).mp hu n hn] with k hk hz
  rw [rareReturn_lowerWeight, hk, hz, Pi.zero_apply, smul_zero]

theorem rareReturn_lowerWeight_energy {B q : ℝ} (hq : 0 ≤ q) (u : x.H.E) :
    boundedEnergy x B (rareReturn_lowerWeight x B q u) := by
  apply (boundedEnergy_iff B _).mpr
  intro n
  filter_upwards [fock_energy_bounded_wave x.F (rareReturn_bandSymbol_bb B hq) n u] with k hk hE
  have hn : (freeTotal c.hbar k).1 ∉ Icc (0 : ℝ) B := fun h => hE.not_ge h.2
  rw [rareReturn_lowerWeight, hk, rareReturn_bandSymbol, indicator_of_notMem hn, zero_smul]

theorem rareReturn_lowerWeight_core {B q : ℝ} (hq : 0 ≤ q) {u : x.H.E}
    (hu : u ∈ collisionCore x) : rareReturn_lowerWeight x B q u ∈ collisionCore x := by
  obtain ⟨N, _, _, hN⟩ := hu
  exact ⟨N, B, rareReturn_lowerWeight_energy hq u, rareReturn_lowerWeight_count hq hN⟩

variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data}
variable {B : ℝ} {w : ℕ → Option ℝ} {full : Bool}

/-- The exact first column of the installed insertion gives the full
signed displacement rate as soon as the relative commutator yields
bounded-time propagation of the homogeneous lab weight. -/
theorem rareReturn_lowerClock_insert_weighted (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {δ C q K : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hsmall : LowerClockSmallGraph x δ C) (N : ℕ)
    (hW : ∀ t, |t| ≤ 1 → ∀ v, ‖rareReturn_lowerWeight x B q (F.run t v)‖ ≤
      K * ‖rareReturn_lowerWeight x B q v‖) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ {u : x.H.E}, boundedEnergy x h u → finiteCount x N u → ∀ {t : ℝ}, |t| ≤ 1 →
        ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (F.run t u - u) z ∧
          ‖z‖ ≤ h^q * (M * h * (1 + |Real.log h|)^6 * ‖u‖) := by
  obtain ⟨η, hη, M, hM, hbound⟩ := rareReturn_lowerClock_spliceColumn G hA hS hrows
    g T hscreen hδ hC hq hsmall N
  refine ⟨min η (B / Real.exp 1), lt_min hη (div_pos G.energy.1 (Real.exp_pos _)),
    K * (Real.exp 1)^q * M, by positivity, ?_⟩
  intro h hh u hu hN t ht
  let a : collisionCoreSubmodule x := ⟨u, N, h, hu, hN⟩
  let y := lowerClock_spliceAction g T G a
  obtain ⟨hyE, _, z, hz, hzn⟩ := hbound ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ a hu hN
  have hB : Real.exp 1 * h ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos 1)).mp (hh.2.trans (min_le_right _ _))
  have hyGraph := rareReturn_lowerWeight_graph hq (boundedEnergy_mono hB hyE)
  have hyW : rareReturn_lowerWeight x B q y = z := graphUnique hyGraph hz
  let v := F.run t u - u
  have hv : boundedEnergy x B v := by
    have hl := rareReturn_insert_displacement_in_low G hA hS hrows g T F hF t u
    change LowerClock.low x B v = v at hl
    rw [← hl]
    exact LowerClock.low_boundedEnergy B v
  refine ⟨_, rareReturn_lowerWeight_graph hq hv, ?_⟩
  have hn := rareReturn_flow_weighted_displacement F (rareReturn_lowerWeight x B q) hW
    (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF a) ht
  change ‖rareReturn_lowerWeight x B q v‖ ≤ |t| * (K * ‖rareReturn_lowerWeight x B q y‖) at hn
  rw [hyW] at hn
  refine hn.trans ((mul_le_of_le_one_left (mul_nonneg hK (norm_nonneg z)) ht).trans ?_)
  refine (mul_le_mul_of_nonneg_left hzn hK).trans_eq ?_
  change K * ((Real.exp 1 * h)^q * (M * h * (1 + |Real.log h|)^6 * ‖u‖)) = _
  rw [Real.mul_rpow (Real.exp_nonneg _) hh.1.le]
  ring

end QG.Scalar.Fields
