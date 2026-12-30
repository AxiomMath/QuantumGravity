import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGraph
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourTests
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalDifference
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Spectral.SparseDisplacement

/-! Comparison on the actual local orbit, `sp:II:dy:subtract`, comparison of generators and
restoration of the partition. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private colour_recovery_cost moving_count_budget from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

/-- Cut the actual moving column in energy and number. Both placements
of every narrow square in the test refer to this one cut. -/
def newtonLocalCut (c : Constants) (d L : ℝ) (v : completedHilbert.E) : completedHilbert.E :=
  (base c).F.energy.P (newtonColourBand d 3) ((base c).F.number.P (Iic (⌈L^4⌉₊ : ℝ)) v)

/-- One local colour at its actual partial times. The comparison row
is the bounded representative of its own Stone generator. -/
def NewtonLocalTests (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K H : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (G : NewtonLocalGroup c) (d L : ℝ) (x : completedHilbert.E) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1,
    let v := G.flow (-1/c.hbar * r) x
    NewtonColourTests c s visible first stage K H near d L (newtonLocalCut c d L v) (G.row ⌈L^4⌉₊)

private theorem local_stone_comparison (G A : Spectrum completedHilbert)
    (U V : ℝ → Unitary completedHilbert completedHilbert) (hU : Stone G U) (hV : Stone A V)
    (x : completedHilbert.E) (t : ℝ) {M : ℝ}
    (compare : ∀ r ∈ Icc (0:ℝ) 1,
      ∃ y z, Graph G.operator (U (t*r) x) y ∧ Graph A.operator (U (t*r) x) z ∧ ‖y-z‖ ≤ M) :
    ‖U t x - V t x‖ ≤ |t| * M := by
  obtain ⟨y,_,hy,_⟩ := compare 0 (by norm_num)
  rw [mul_zero, hU.1] at hy
  change Graph G.operator (G.bounded (Recognition.wave 0) x) y at hy
  rw [waveZero, boundedOne] at hy
  apply response_stone_wait_comparison hV hU (LinearIsometryEquiv.refl ℂ completedHilbert.E) hy t
  intro r hr
  obtain ⟨w,z,hw,hz,hDiff⟩ := compare r hr
  refine ⟨z,hz,?_⟩
  rwa [graphUnique hw (stoneAlong hU hy (t*r)).1] at hDiff

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}

/-- Uniform comparison with every admissible reference interval, on
the uncut entrance. The interval generator is applied only along
the true inner orbit. The initial graph follows at time zero. -/
theorem newton_local_orbit (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) {i : Bool}
    (hidden : Hidden c visible (K i) C) (raw : Raw c visible first stage (K i) (H i) C)
    (G : NewtonLocalGroup c) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d → ∀ {A : Set ℝ}, MeasurableSet A →
      newtonColourBand d 4 ⊆ A → ∀ (D : Interval c s visible first stage (K i) near (T i) (2*C) A),
      NewtonColourForm c D.generator d → ∀ x : completedHilbert.E, ‖x‖ ≤ 1 →
      (∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
        let E : Spectrum completedHilbert := (base c).F.energy
        let N : Spectrum completedHilbert := (base c).F.number
        let u := G.flow t x
        ‖u - E.P (newtonColourBand d 3) u‖ ≤ 5 * (L^8)⁻¹ ∧
        ∀ k : ℕ, ‖u - N.P (Iic ((2^k * ⌈L^4⌉₊ : ℕ) : ℝ)) u‖ ≤ (L^8)⁻¹ * (1/4:ℝ)^k) →
      NewtonLocalTests c s visible first stage (K i) (H i) near G d L x →
      ‖G.flow (-1/c.hbar) x - D.flow (-1/c.hbar) x‖ ≤ c.hbar⁻¹ * (3 * L^(-31/32:ℝ)) := by
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp (G.transfer.and ((newton_colour_restore c s first).and
    (newton_local_difference installed pos hC G.nonneg G.generator G.row G.step)))
  let M := G.C + 2*C
  have hM : 0 ≤ M := add_nonneg G.nonneg (by positivity)
  filter_upwards [newton_colour_tests s hb hC hidden pos raw, moving_count_budget hb,
    eventually_ge_atTop (d₀/b), eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (240 * (3 * M))] with L tests price hLarge hL hCost
  intro d hd A hA hSub D form x hx tail localTests
  have hL₀ := zero_lt_one.trans_le hL
  have hd' := (mul_pos hb hL₀).trans_le hd
  obtain ⟨transfer,restore,diff⟩ := hd₀ d (((div_le_iff₀ hb).mp hLarge).trans
    ((mul_comm L b).trans_le hd))
  let t := -1 / c.hbar
  have ht : |t| = c.hbar⁻¹ := by rw [abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div]
  rw [← ht]
  apply local_stone_comparison G.generator D.generator G.flow D.flow G.stone D.stone
  intro r hr
  have ht' : |t*r| ≤ c.hbar⁻¹ := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans_eq ht
  let v := G.flow (t*r) x
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  let w := newtonLocalCut c d L v
  let n := ⌈L^4⌉₊
  let δ := 6 * (L^8)⁻¹
  obtain ⟨hEnergy,hCount⟩ := tail ht'
  obtain ⟨_,hc,hw,hn,herr⟩ := newton_colour_cut c (d - 3*(d/1000)) (d + 3*(d/1000)) n v
  have hApprox : ‖v - w‖ ≤ δ := by
    have hz : ‖v - N.P (Iic (n : ℝ)) v‖ ≤ (L^8)⁻¹ := by
      simpa only [pow_zero, one_mul, mul_one] using hCount 0
    exact herr.trans ((add_le_add hEnergy hz).trans_eq (by unfold δ; ring))
  have hTail (k : ℕ) : ‖v - N.P (Iic ((2^k * n : ℕ) : ℝ)) v‖ ≤ δ * (1/4:ℝ)^k :=
    (hCount k).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 6)) (by positivity))
  have hw₁₀ : E.P (newtonColourBand d 10) w = w := by
    have eq : E.P (newtonColourBand d 3) w = w := hw
    exact (congrArg (E.P (newtonColourBand d 10)) eq.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd' (by norm_num : (3:ℝ) ≤ 10)) w).trans eq)
  have hWindow := restore (by positivity : 0 ≤ L^(-31/32:ℝ)/8) hw₁₀
    (tests hd hc (localTests r hr))
  obtain ⟨y,z,hy,hz,estimate⟩ := diff hA hSub D form (price hd).1
    (by positivity : 0 ≤ δ) v w hw hc hApprox hTail (transfer hc hw) hWindow
  have hBudget : 40 * M * ((n:ℝ)+1) * δ ≤ L⁻¹ := by
    convert colour_recovery_cost (by positivity : 0 ≤ 3*M) hL hCost using 1
    unfold δ n
    ring
  have hwL : ‖w‖ ≤ L := hn.trans ((G.flow (t*r)).norm_map x |>.trans_le (hx.trans hL))
  have hRate : L⁻¹ ≤ L^(-31/32:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine ⟨y,z,hy,hz,estimate.trans ?_⟩
  have hLeak := (mul_le_mul_of_nonneg_left hwL (by positivity : 0 ≤ (d^4)⁻¹)).trans (price hd).2
  linarith only [hBudget,hLeak,hRate,show 0 ≤ L^(-31/32:ℝ) by positivity]

end QG.Scalar.Laboratory
