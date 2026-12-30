import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawPrefix
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-! Bounds for the early dated shells of the raw Newton row. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The incident-energy estimate controls every finite selection of early shells. -/
theorem broad_early_sum (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ l^4) → ∀ v : completedHilbert.E,
      boundedEnergy (base c) (4*l) v → ‖broadNewtonSum Y D j masked I v‖ ≤ l^10*‖v‖ := by
  have hScale : Tendsto (fun l : ℝ => l^4) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [hScale.eventually (broad_newton_incident Y), eventually_ge_atTop (4 : ℝ)]
    with l hIncident hl
  intro D hD j masked I hI v hv
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 4).trans hl
  have hl₀ := zero_le_one.trans hl₁
  have hL : 1 ≤ l^4 := one_le_pow₀ hl₁
  have hR : 1 ≤ 4*l^5 := by
    have hPow : 1 ≤ l^5 := one_le_pow₀ hl₁
    linarith only [hPow]
  have hCut (i : ℕ) (hi : i ∈ I) : (2 : ℝ)^(Z.window.d+i) ≤ (l^4)^(102/100 : ℝ) :=
    (hI i hi).trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ) ≤ 102/100))
  have hEnergy : (4*l^5)/l^4 = 4*l := by
    field_simp [ne_of_gt (zero_lt_one.trans_le hl₁)]
  have hCost : (l^4)^(-97/100 : ℝ)*(4*l^5)^(3/2 : ℝ) ≤ l^10 := by
    have hDecay : (l^4)^(-97/100 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    have hFour : (4 : ℝ)^(3/2 : ℝ) ≤ 16 := by
      simpa only [Real.rpow_two, show (4 : ℝ)^2 = 16 by norm_num] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by norm_num : (3/2 : ℝ) ≤ 2)
    have hPower : (l^5)^(3/2 : ℝ) ≤ l^8 := by
      rw [← Real.rpow_natCast_mul hl₀]
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num : ((5 : ℕ) : ℝ)*(3/2) ≤ (8 : ℕ))
    have hSquare : 16 ≤ l^2 :=
      (by norm_num : (16 : ℝ) = 4^2).le.trans (pow_le_pow_left₀ (by norm_num) hl 2)
    calc
      _ ≤ 1*(4*l^5)^(3/2 : ℝ) := mul_le_mul_of_nonneg_right hDecay (by positivity)
      _ = (4 : ℝ)^(3/2 : ℝ)*(l^5)^(3/2 : ℝ) := by rw [one_mul, Real.mul_rpow (by norm_num) (pow_nonneg hl₀ 5)]
      _ ≤ 16*l^8 := mul_le_mul hFour hPower (by positivity) (by norm_num)
      _ ≤ l^2*l^8 := mul_le_mul_of_nonneg_right hSquare (pow_nonneg hl₀ _)
      _ = l^10 := (pow_add l 2 8).symm
  have hv' : boundedEnergy (base c) ((4*l^5)/l^4) v := by rwa [hEnergy]
  exact (hIncident hD hR j masked I hCut hv').trans
    (mul_le_mul_of_nonneg_right hCost (norm_nonneg _))

/-- Commuting with each late masked shell reduces the raw bracket to a
finite early sum on the original and projected inputs. -/
theorem broad_early_bracket (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100 : ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t b : Bool) (n j : ℕ) (P : Op completedHilbert), ‖P‖ ≤ 1 →
      (∀ v, finiteCount (base c) n v → finiteCount (base c) n (P v)) →
      (∀ v, (base c).F.energy.P (newtonColourBand d 3) v = v →
        (base c).F.energy.P (newtonColourBand d 3) (P v) = P v) →
      (∀ i, l^4 < r (Z.window.d+i) →
        let M := if t then Y.mask j i else 1
        let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
        Commute P (M*S*M)) →
      ∀ v, finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
        ‖P (Y.A t b n j v) - Y.A t b n j (P v)‖ ≤ 2*l^10*‖v‖ := by
  obtain ⟨d₀, hSeries⟩ := eventually_atTop.mp (broad_raw_series Y)
  filter_upwards [broad_early_sum Y,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (4*max 0 d₀)]
    with l hEarly hLarge
  intro d hLo hHi t b n j P hP hCount hBand hComm v hv hvBand
  have hd : max 0 d₀ ≤ d := by linarith only [hLo, hLarge]
  have hd₀ := (le_max_left 0 d₀).trans hd
  have hThreshold := (le_max_right 0 d₀).trans hd
  let keep := newtonRawKeep Z.window.d b j
  let U (i : ℕ) : Op completedHilbert :=
    let M := if t then Y.mask j i else 1
    M * Z.window.datedShell completedSectors (Y.U (2*d)) i * M
  let f (i : ℕ) (w : completedHilbert.E) := if keep i then U i w else 0
  obtain ⟨m, hm⟩ := eventually_atTop.mp (radialDyad_tendsto.eventually_gt_atTop (l^4))
  let I := (Finset.range m).filter (fun i => keep i ∧ r (Z.window.d+i) ≤ l^4)
  have hMember (i : ℕ) : i ∈ I ↔ keep i ∧ r (Z.window.d+i) ≤ l^4 := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hi =>
      lt_of_not_ge fun hmi => hi.2.not_gt (hm (Z.window.d+i) (by omega))
  have hZero (i : ℕ) (hi : i ∉ I) : P (f i v) - f i (P v) = 0 := by
    by_cases hKeep : keep i
    · have hRadius : l^4 < r (Z.window.d+i) :=
        lt_of_not_ge fun hLe => hi ((hMember i).mpr ⟨hKeep, hLe⟩)
      simp only [f, ite_eq_left hKeep]
      exact sub_eq_zero.mpr (DFunLike.congr_fun (hComm i hRadius).eq v)
    · simp only [f, ite_eq_right hKeep, map_zero, sub_self]
  have hSum (w : completedHilbert.E) (hw : finiteCount (base c) n w)
      (hwBand : (base c).F.energy.P (newtonColourBand d 3) w = w) :
      HasSum (fun i => f i w) (Y.A t b n j w) := hSeries d hThreshold t b j n w hw hwBand
  have hvPBand := hBand v hvBand
  have hFinite : P (Y.A t b n j v) - Y.A t b n j (P v) = ∑ i ∈ I, (P (f i v) - f i (P v)) :=
    ((P.hasSum (hSum v hv hvBand)).sub (hSum (P v) (hCount v hv) hvPBand)).unique
      (hasSum_sum_of_ne_finset_zero hZero)
  have hPrefix (w : completedHilbert.E) : ∑ i ∈ I, f i w = broadNewtonSum Y (2*d) j t I w := by
    simp only [broadNewtonSum, sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ite_eq_left ((hMember i).mp hi).1
  rw [Finset.sum_sub_distrib, ← map_sum P, hPrefix v, hPrefix (P v)] at hFinite
  let E : Spectrum completedHilbert := (base c).F.energy
  have hSubset : newtonColourBand d 3 ⊆ Iic (4*l) :=
    fun _ he => he.2.trans (by linarith only [hd₀, hHi])
  have hEnergy (w : completedHilbert.E) (hw : E.P (newtonColourBand d 3) w = w) :
      boundedEnergy (base c) (4*l) w := by
    change E.P (Iic (4*l)) w = w
    rw [← hw]
    exact outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hSubset w
  let B := broadNewtonSum Y (2*d) j t I
  have hB (w : completedHilbert.E) (hw : E.P (newtonColourBand d 3) w = w) :
      ‖B w‖ ≤ l^10*‖w‖ :=
    hEarly (mul_nonneg (by norm_num) hd₀) j t I (fun i hi => ((hMember i).mp hi).2) w (hEnergy w hw)
  have hPNorm (w : completedHilbert.E) : ‖P w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le hP w
  rw [hFinite]
  change ‖P (B v) - B (P v)‖ ≤ _
  calc
    _ ≤ ‖P (B v)‖ + ‖B (P v)‖ := norm_sub_le _ _
    _ ≤ l^10*‖v‖ + l^10*‖v‖ := add_le_add ((hPNorm _).trans (hB v hvBand))
      ((hB _ hvPBand).trans (mul_le_mul_of_nonneg_left (hPNorm v) (by positivity)))
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
