import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredInsertionAssembly
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCoreBound

/-! The ordinary number propagation rate for the original upper insertion
is absorbed by the physical fine widths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical LogMass RadialDelay UpperClock Scattering

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private radialNegativeWeight_propagates from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {d : Design c M}

private theorem FullCollisionNumberEntryBound.radialEntries
    (g : GeneratorLaw p A true) {D B : ℝ}
    (h : FullCollisionNumberEntryBound x D 1 B) :
    RadialEntries x (radialNumber x) 0 D B := by
  refine ⟨?_, ?_, ?_⟩
  · intro N v hv
    rw [radialNumber_P_Iic]
    exact hv
  · intro i v hv
    exact g.1 ⟨i, D, radialNumber_singleton_support x i hv⟩
  · intro i j _ v w hv hw y hy
    let a := (radialNumber x).P {i} v
    let b := (radialNumber x).P {j} w
    have hfix (k : ℕ) (z : x.H.E) :
        x.F.number.P {(k : ℝ)} ((radialNumber x).P {k} z) = (radialNumber x).P {k} z := by
      rw [radialNumber_singleton]
      change (x.F.number.P {(k : ℝ)} * x.F.number.P {(k : ℝ)}) z = _
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
    have hab := h i j a b y (radialNumber_singleton_support x i hv).1
      (radialNumber_singleton_support x j hw).1 (hfix i v) (hfix j w) hy
    simpa only [a, b, zero_max, Nat.cast_add, Nat.cast_one, neg_one_mul, add_comm (1 : ℝ)] using hab

private theorem upperCell_width_absorb_ordinary {m K C : ℝ}
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ u : ℝ in atTop,
      Real.exp (-Real.exp ((1+u)^501)/2) * Real.exp (K*(1+m*u)^2) *
        Real.exp (C*Real.exp (C*(1+m*u)^2)) ≤ 1 := by
  let L := max K C * (1+m)^2
  let J := 2*(1+C)
  filter_upwards [eventually_ge_atTop (max 1 (L+J))] with u hu
  let z := 1+u
  have hu₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have hz : 1 ≤ z := by dsimp only [z]; linarith
  have hLJ : L + J ≤ z := (le_max_right _ _).trans (hu.trans (by dsimp only [z]; linarith))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hE : 1+m*u ≤ (1+m)*z := by
    dsimp only [z]
    nlinarith only [hu₁, hm]
  have hE₀ : 0 ≤ 1+m*u := by positivity
  have hEsq := pow_le_pow_left₀ hE₀ hE 2
  rw [mul_pow] at hEsq
  have hKpow : K*(1+m*u)^2 ≤ L*z^2 := calc
    _ ≤ max K C * ((1+m)^2 * z^2) := by gcongr; exact le_max_left _ _
    _ = _ := by dsimp only [L]; ring
  have hCpow : C*(1+m*u)^2 ≤ L*z^2 := calc
    _ ≤ max K C * ((1+m)^2 * z^2) := by gcongr; exact le_max_right _ _
    _ = _ := by dsimp only [L]; ring
  have hexp : L*z^2 + J ≤ z^501 := calc
    _ ≤ (L+J)*z^2 := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hJ (one_le_pow₀ hz)) _
    _ ≤ z*z^2 := mul_le_mul_of_nonneg_right hLJ (sq_nonneg _)
    _ = z^3 := by ring
    _ ≤ z^501 := pow_le_pow_right₀ hz (by norm_num)
  have hJexp : J ≤ Real.exp J :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hTwo : 2 * (K*(1+m*u)^2 + C*Real.exp (C*(1+m*u)^2)) ≤ Real.exp (z^501) := calc
    _ ≤ 2 * (Real.exp (L*z^2) + C*Real.exp (L*z^2)) := by
      gcongr
      exact hKpow.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = J * Real.exp (L*z^2) := by dsimp only [J]; ring
    _ ≤ Real.exp J * Real.exp (L*z^2) := mul_le_mul_of_nonneg_right hJexp (Real.exp_nonneg _)
    _ = Real.exp (L*z^2 + J) := by rw [Real.exp_add, mul_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hexp
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  linarith only [hTwo]

variable (h : FullCollisionCoreBounds p A)

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

variable {V : CellReserve.Data h.fullSignedRealization M ϑ}

set_option maxHeartbeats 2000000 in
/-- Ordinary inverse number propagates for the original signed insertion,
with one quadratic-exponential rate majorant in the upper physical edge. -/
theorem upperInsertion_negative_number_energy_growth
    (hr : OrdinaryBandReserve p A) (U : UpperClock.Data d V) (q : ℕ) :
    let W := radialNegativeWeight (radialNumber h.fullSignedRealization) 0 q
    ∃ C > (0 : ℝ), ∀ (i : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E),
      let D := c.mass * M.edge (i+1)
      let Q := cellProjection h.fullSignedRealization M i
      ‖W (U.insert.run s (Q v))‖ ≤ Real.exp (C * Real.exp (C*(1+D)^2) * |s|) * ‖W (Q v)‖ := by
  obtain ⟨B₀, hB₀, B, hB⟩ := exists_installed_fullCollisionNumberEntryBound h hr 0
  obtain ⟨G, hG, hcomm⟩ := radialEntries_commutator q
  let C := max B₀ (G * B₀ * ‖U.total.op‖)
  have hC : 0 < C := hB₀.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro i s v D Q
  let hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
  have hEdge : 0 < M.edge (i+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (i+1)))
  obtain ⟨hBnonneg, hBgrow, hEntries⟩ := hB D (mul_nonneg (upperMass_pos c).le hEdge.le)
  have hRadial : RadialEntries h.fullSignedRealization (radialNumber h.fullSignedRealization) 0 D (B D) :=
    FullCollisionNumberEntryBound.radialEntries h.fullSignedRealization_generator
      (by simpa only [Nat.cast_zero, zero_add] using hEntries)
  rw [upperInsertion_run_on_cell h U i s v]
  refine (radialNegativeWeight_propagates (upperFullCellGroup h U.frame hc U.total i)
    (radialNumber h.fullSignedRealization) 0 q s (Real.exp_nonneg (G * B D * ‖U.total.op‖ * |s|))
    ?_ (Q v)).trans ?_
  · intro L w
    simpa only [abs_neg] using
      upperFullCellGroup_clip h U.frame hc U.total i (radialClip_selfAdjoint _ _ _ _)
        (upperClipCompatible_number d V U.frame U.total i L q) (mul_nonneg hG hBnonneg)
        (hcomm hBnonneg hRadial L) (-s) w
  · have hRate : G * B D * ‖U.total.op‖ ≤ C * Real.exp (C*(1+D)^2) := calc
      _ ≤ G * (B₀ * Real.exp (B₀*(1+D)^2)) * ‖U.total.op‖ := by gcongr
      _ = (G * B₀ * ‖U.total.op‖) * Real.exp (B₀*(1+D)^2) := by ring
      _ ≤ C * Real.exp (C*(1+D)^2) := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    gcongr

set_option maxHeartbeats 2000000 in
/-- The installed upper insertion has a uniform time-one cell gain using
only ordinary inverse count and the given physical core width estimate. -/
theorem rareReturn_upperCellInsertionGain_of_core_width_ordinary
    (hr : OrdinaryBandReserve p A) (U : UpperClock.Data d V)
    (S : Sectors h.fullSignedRealization.H)
    (hS : h.fullSignedRealization.F = S.fock c.hbar)
    (hGain : RareReturnUpperCellCoreWidthGain h U) :
    RareReturnUpperCellInsertionGain (x := h.fullSignedRealization) M
      (unitaryOp (U.insert.run 1)) S := by
  intro q
  obtain ⟨K, hK, hCore⟩ := hGain q
  obtain ⟨C, hC, hProp⟩ := upperInsertion_negative_number_energy_growth h hr U q
  let X := h.fullSignedRealization
  let u (i : ℕ) := M.edge (i+1)
  let W := radialNegativeWeight (radialNumber X) 0 q
  let k (i : ℕ) := K * Real.sqrt (u i - M.edge i) * Real.exp (K*(1+c.mass*u i)^2)
  let rate (i : ℕ) := C * Real.exp (C*(1+c.mass*u i)^2)
  let a (i : ℕ) := k i * Real.exp (rate i)
  have hk (i : ℕ) : 0 ≤ k i := by dsimp only [k]; positivity
  have hRate (i : ℕ) : 0 ≤ rate i := by dsimp only [rate]; positivity
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (hk i) (Real.exp_nonneg _)
  have hEdge : Tendsto u atTop atTop := M.unbounded.comp (tendsto_add_atTop_nat 1)
  have hTail : ∀ᶠ i : ℕ in atTop, a i ≤ K := by
    filter_upwards [M.fineWidth,
      hEdge.eventually (upperCell_width_absorb_ordinary (upperMass_pos c).le hK hC.le)]
      with i hw hAbsorb
    have hs := Real.sqrt_le_sqrt hw
    have he : Real.sqrt (Real.exp (-Real.exp ((1+u i)^501))) =
        Real.exp (-Real.exp ((1+u i)^501)/2) := by rw [← Real.exp_half]
    rw [he] at hs
    dsimp only [a, k, rate]
    calc
      _ ≤ K * Real.exp (-Real.exp ((1+u i)^501)/2) * Real.exp (K*(1+c.mass*u i)^2) *
           Real.exp (C * Real.exp (C*(1+c.mass*u i)^2)) := by gcongr
      _ ≤ K * 1 := by
        simp only [mul_assoc] at hAbsorb ⊢
        exact mul_le_mul_of_nonneg_left hAbsorb hK
      _ = _ := mul_one _
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let prefixCost := ∑ i ∈ Finset.range N, a i
  refine ⟨max K prefixCost, hK.trans (le_max_left _ _), ?_⟩
  intro i v
  let E := rareReturnUpperCellEnergy X M i
  let Q := cellProjection X M i
  let I := U.insert.run 1
  have hBound : a i ≤ max K prefixCost := by
    by_cases hi : N ≤ i
    · exact (hN i hi).trans (le_max_left _ _)
    · have hp : a i ≤ prefixCost := Finset.single_le_sum (fun j _ => ha j)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hi))
      exact hp.trans (le_max_right _ _)
  have hApplication : ‖E (I (Q v)) - I (E (Q v))‖ ≤ a i * ‖W (Q v)‖ := by
    have hd := rareReturn_upperInsertion_energy_commutator h U i W (hk i) (hRate i)
      (hCore i) (hProp i) 1 v
    simpa only [a, E, Q, I, abs_one, mul_one] using hd
  have hW : W = closingInverseNumber S c.hbar q := rareReturn_upper_negative_number_eq S hS q
  change ‖E (I (Q v)) - I (E (Q v))‖ ≤ max K prefixCost * ‖closingInverseNumber S c.hbar q (Q v)‖
  rw [← hW]
  exact hApplication.trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))

end QG.Scalar.Fields
