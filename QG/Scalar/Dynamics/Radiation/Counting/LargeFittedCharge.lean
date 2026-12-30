import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedWeights
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalClock
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalBroad
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMSDyadic
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRestore

/-! The physical charge bands from the first comoving graphs of the reached
columns and their raw time comparisons. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

/-- Three tests on a closing history. Small entries use the actual
residual and the low test uses Hₚ−E. Broad entries use the leading
comparison column only, with its raw time expansion at the same centre. -/
def FittedChargePrices (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History)
    (L b : ℕ → ℝ) (y grad : ℕ → Amp) (F : ℝ → Amp → ℝ) : Prop :=
  let U (n : ℕ) := fittedDisplacement (x := x) S (L n) (b n) (y n)
  let J (n : ℕ) := fittedFrame f S (L n) (b n) (y n)
  let s := countScale L b
  let E := (S.fock c.hbar).energy
  let out (n : ℕ) (v : x.H.E) := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
  ∃ (κ G : ℕ → ℝ) (D : ℝ), 1 ≤ D ∧ subpower atTop L κ 0 ∧ subpower atTop L G 0 ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
        let R := (2:ℝ)^j
        let A := if s n ≤ (L n)^(1/4:ℝ) then 1 else |G n|
        let z := (J n).symm (out n v)
        E.graphBound 1 z (A * (D * R) * ‖v‖) ∧
          ∀ {a : x.H.E}, Graph x.F.energy.operator (U n z) (U n a) → ∃ err,
            Graph x.F.energy.operator (f.radial (U n z)) (f.radial (U n (a + err))) ∧
              ‖err‖ ≤ A * (|G n| * (L n)^(-(3:ℝ)) * R^3) * ‖v‖) ∧
    (∀ᶠ n in atTop, κ n * |b n| ≤ 1 → ∀ j : ℕ, (L n)^(1/100:ℝ) < (2:ℝ)^j →
      (2:ℝ)^j ≤ (L n)^(9/10:ℝ) → ∀ v : x.H.E,
      rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) →
      x.F.energy.graphBound 1 ((J n).symm (out n v)) (|G n| * (2:ℝ)^j * ‖v‖)) ∧
    ∀ᶠ n in atTop, 1 < κ n * |b n| → ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(41/100:ℝ) →
      ∀ v : x.H.E, rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(41/100:ℝ)) →
        let R := (2:ℝ)^j
        ∃ φ : x.H.E, ‖out n v - φ‖ ≤ D*(L n)^(-(9/10:ℝ))*R^(3/2:ℝ)*‖v‖ ∧
          E.graphBound 1 ((J n).symm φ) (|G n| * R * ‖v‖) ∧
          ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
            ((J n).symm φ) 0 (|G n| * R * ‖v‖)

private theorem broad_charge_of_time (f : Factors x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ K ≥ (1:ℝ), ∀ {l t : ℝ}, 1 ≤ l → |t| ≤ 1 → t ≠ 0 →
    ∀ (a g : Amp) (fitted : ℝ), SmoothEnergy a → ∀ (φ : x.H.E) {M Z : ℝ},
      let v := (fittedFrame f S l t a).symm φ
      X 3 ((t^2)⁻¹ • g) → xNorm 3 ((t^2)⁻¹ • g) ≤ M → Amplitude (toAmp c ((t^2)⁻¹ • a)) →
      (∀ i, Amplitude (weightAmp (labelWeight 1) (freeChargeLabel c t a i)) ∧
        normAmp (weightAmp (labelWeight 1) (freeChargeLabel c t a i)) ≤ M) →
      (S.fock c.hbar).energy.graphBound 1 v Z →
      ClockRawTimeComparison f S l t a g fitted v 0 Z →
      CenteredChargeBound x (l • (fitted, flux a)) φ ((K*(M+1)+1)*Z) := by
  obtain ⟨A,hA,hUpper⟩ := broadReference_installed_raw_charge f S hF
  obtain ⟨B,_,hLower⟩ := broadReference_free_endpoint_raw_charge f S hF
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro l t hl ht ht₀ a g fitted ha φ M Z v hg hgN hAmp hWeight hGraph hTime
  have hZ : 0 ≤ Z := (norm_nonneg hGraph.choose).trans hGraph.choose_spec.2
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans hgN
  have hZero {u : x.H.E} (h : (S.fock c.hbar).energy.graphBound (0:ℕ) u Z) : ‖u‖ ≤ Z := by
    obtain ⟨z,hz,hN⟩ := h
    rw [(powerZero _ u z).mp (by simpa only [Nat.cast_zero] using hz)]
    exact hN
  rw [add_mul, one_mul]
  rcases hTime with ⟨raw,hTime⟩ | ⟨_,rfl,hTime⟩
  · apply (hUpper hl ht ht₀ a g fitted ha φ hg hgN hAmp hWeight hGraph raw
      (fun h => (hTime h).imp fun _ h => ⟨h.1,hZero h.2⟩)).mono
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hZ) le_rfl
  · apply (hLower hl ht ht₀ a ha φ hZ hAmp hWeight hGraph
      (fun h => (hTime h).imp fun _ h => ⟨h.1,hZero h.2⟩)).mono
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hZ) le_rfl

private theorem scaled_subpower {G : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hG : subpower atTop L G 0) (A : ℝ) : subpower atTop L (fun n => A * G n) 0 := by
  apply closing_pair_subpower_mul hL (F := fun _ => A) _ hG
  intro ε hε
  simpa only [Function.comp_apply, zero_add] using
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |A|

/-- Use the free centre on small entries and the nonlinear one on broad
entries. The two centres agree after macroscopic normalization. -/
theorem chargeBands_of_fitted_prices (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1)
    (hr : Canonical.ReturnWave e d r) (hsmall : SmallSignal L b)
    (hs : Tendsto (countScale L b) atTop atTop)
    (hEnd : FittedEndpoint e d L b y grad F)
    (hC : Tendsto (fun n => (L n*b n^4)⁻¹ • (L n • (F (L n) (y n), flux (y n)) : Four))
      atTop (𝓝 (meanCharge c r)))
    (hPrices : FittedChargePrices w f S d L b y grad F) :
    ChargeBands w d r L b := by
  obtain ⟨κ,G,D,hD,hκ,hG,hLo,hMid,hBroad⟩ := hPrices
  obtain ⟨M₀,_,hW₀⟩ := hEnd.weights hr hsmall.2 0
  obtain ⟨M₁,_,hW₁⟩ := hEnd.weights hr hsmall.2 1
  let small (n : ℕ) := κ n * |b n| ≤ 1
  let C (n : ℕ) : Four := if κ n * |b n| ≤ 1 then L n • ((normAmp (y n))^2, flux (y n))
    else L n • (F (L n) (y n), flux (y n))
  have hL := hsmall.1
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
  have hb₀ := tendsto_nhds_of_tendsto_nhdsWithin hsmall.2
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa using hb₀.abs
  obtain ⟨hu,hY⟩ := hEnd.1.energy hr hsmall.2
  have hFree := fittedEndpoint_centre_tendsto y (fun _ a => (normAmp a)^2) hr.2.1
    (hL.eventually_gt_atTop 0) hb hb₀ hu hY (A := 0) (Eventually.of_forall fun _ => by simp)
  have hCentre : Tendsto (fun n => (L n*b n^4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)) := by
    intro U hU
    change ∀ᶠ n in atTop, (L n*b n^4)⁻¹ • C n ∈ U
    filter_upwards [hFree.eventually hU,hC.eventually hU] with n hn hn'
    dsimp only [C]
    split_ifs <;> assumption
  obtain ⟨K,hK,hLow⟩ := lowDyad_installed_raw_charge_eventually f S hF w d
    (small := small) (G := G) y hL hs M₀ hD (by
      filter_upwards [hW₀] with n hn
      exact fun _ => ⟨hEnd.1.1 n,hn.1,hn.2.2.2⟩) hLo
  obtain ⟨B,hB,hDispl⟩ := hEnd.1.displacement hr hsmall.2 3
  obtain ⟨P,hP,hRestore⟩ := largePhysicalRestore_middle S hF one_pos hB hFix hOrder
  obtain ⟨Q,hQ,hCharge⟩ := broad_charge_of_time f S hF
  let M := max M₀ M₁
  let I := Q*(M+1)+1
  refine ⟨κ,G,_,_,C,K,D,hK,zero_le_one.trans hD,hκ,hG,scaled_subpower hL hG P,
    scaled_subpower hL hG I,hCentre,?_,?_,?_⟩
  · filter_upwards [hLow] with n hn
    intro h j hj v hv
    rw [show C n = _ from ite_eq_left h]
    exact hn h j hj v hv
  · filter_upwards [hL.eventually_gt_atTop 0,hDispl,hMid] with n hLn ⟨ha,he,heN,haN⟩ hm
    intro h j hj hj' v hv
    have hv₁ := hm h j hj hj' v hv
    let U := fittedDisplacement (x := x) S (L n) (b n) (y n)
    let J := fittedFrame f S (L n) (b n) (y n)
    let φ := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
    have hGraph := hRestore hLn (countScale L b n) ha he heN haN hv₁
    have hJ : U.trans f.particle = J := (particle_frame_eq f hAssigned U).symm
    change x.F.energy.graphBound 1 ((x.F.scaling (L n)).symm
      (U.trans f.particle (J.symm φ))) _ at hGraph
    rw [hJ,J.apply_symm_apply] at hGraph
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hP)]
    convert hGraph using 1
    ring
  · filter_upwards [hL.eventually_ge_atTop 1,hAbs.eventually_le_const zero_lt_one,
      hb,hW₀,hW₁,hBroad] with n hLn hbn hb hA hB hn
    intro h j hj v hv
    obtain ⟨φ,hN,hGraph,hTime⟩ := hn h j hj v hv
    refine ⟨φ,hN,?_⟩
    have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hB.2.2.1.trans (le_max_right _ _))
    have hI : 0 ≤ I := by dsimp [I]; positivity [zero_le_one.trans hQ]
    rw [show C n = _ from ite_eq_right (not_le.mpr h),abs_mul,abs_of_nonneg hI]
    have hOut := hCharge hLn hbn hb (y n) (grad n) (F (L n) (y n)) (hEnd.1.1 n) φ
      hB.2.1 (hB.2.2.1.trans (le_max_right M₀ M₁)) hA.1 (fun i =>
        ⟨(hA.2.2.2 i).1,(hA.2.2.2 i).2.trans (le_max_left _ _)⟩) hGraph hTime
    simpa only [I,M,mul_assoc] using hOut

end QG.Scalar.Dynamics.Radiation
