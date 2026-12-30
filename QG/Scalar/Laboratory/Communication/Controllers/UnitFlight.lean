import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders
import QG.Scalar.Laboratory.Communication.Controllers.WaitGraph
import QG.Scalar.Laboratory.Communication.WorkingSpace.PositionMoment

/-! From two ordinary scale estimates on a fixed design to the
uniform square graph price of the whole placement list. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition Spectral

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {c : Constants} {x : Realized c} {S : Sectors x.H}
  {w : Field x} {ι : Type} {A : OscFrame w ι} {j r n m N : ℕ} {ε D : ℝ}

def ListOrders (E : Spectrum H) (v : ℕ → H.E) : Prop :=
  ∀ n : ℕ, ∃ g : ℕ → ℝ, (∀ i, E.graphBound n (v i) (g i)) ∧
    (∑' i, ENNReal.ofReal (g i ^ 2)) < ⊤

private def waitPrice (D : ℝ) (N m : ℕ) : ℝ := 1 + 2 * (1 + (D + N)) ^ m

private theorem scaled_dial_cuts (hF : x.F = S.fock c.hbar)
    {B : Canonical.Timing.DialBank x r} {d : Op x.H}
    (hd : Canonical.Timing.conjugateRows B d) :
    ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ j : ℕ,
      let Q := carry (S.scaling (physicalS j)) d
      (∀ v, x.F.energy.P (Iic (D / physicalS j)) (Q v) = Q v) ∧
        ∀ v, finiteCount x N (Q v) := by
  obtain ⟨_, _, N, hN⟩ := conjugateRows_finitePacket_range B hd
  obtain ⟨D, R, hD, hR, _, _, hRows⟩ := QG.Scalar.Laboratory.labDialBank_columnEnergyCutoff B
  let M := D + c.hbar * R
  have hE : range d ⊆ range (x.F.energy.P (Iic M)) :=
    QG.Scalar.Laboratory.labConjugateRows_energyCutoff_range B hd hRows
  refine ⟨M, N, add_nonneg hD (mul_nonneg c.quantum.le hR), ?_⟩
  intro j Q
  have hL : 0 < physicalS j := by unfold physicalS; positivity
  constructor
  · intro v
    obtain ⟨u, hu⟩ := scaled_dial_range hF hL hE (mem_range_self v)
    change _ = Q v at hu
    have hP := x.F.energy.inter (Iic (M / physicalS j)) (Iic (M / physicalS j))
      measurableSet_Iic measurableSet_Iic
    rw [inter_self] at hP
    rw [← hu]
    exact DFunLike.congr_fun hP.symm u
  · intro v
    let u := d ((S.scaling (physicalS j)).symm v)
    have h : x.F.number.P (Iic (N : ℝ)) (S.scaling (physicalS j) u) =
        S.scaling (physicalS j) (x.F.number.P (Iic (N : ℝ)) u) := by
      rw [hF]
      exact QG.Scalar.Integration.fock_number_scaling _ hL measurableSet_Iic u
    unfold finiteCount
    dsimp only [Q]
    rw [carryApply]
    exact h.trans (congrArg (S.scaling (physicalS j)) (hN _))

private theorem afterRow_unitGraph (U : Canonical.Timing.StockBand A j ε)
    (hF : x.F = S.fock c.hbar) (hD : 0 ≤ D)
    (he : ∀ v, x.F.energy.P (Iic (D / physicalS j)) (U.d v) = U.d v)
    (hc : ∀ v, finiteCount x N (U.d v))
    (τ : State x.H) {g : ℕ → ℝ}
    (hg : ∀ i, (S.jointEnergy c.hbar 1).graphBound n
      ((S.scaling (physicalS j)).symm (τ.vec i)) (g i))
    {R : Op x.H} {C : ℝ} (hR : RowPrice (S.jointEnergy c.hbar 1) n m C R) (t h : ℝ) :
    let M := waitPrice D N m * (C * waitPrice D N n)
    UnitGraph S j m (afterRow U τ (carry (S.scaling (physicalS j)) R) t h)
      (ENNReal.ofReal (M^2) * ∑' i, ENNReal.ofReal (g i ^ 2)) := by
  intro M
  let V := S.scaling (physicalS j)
  let Q := carry V R
  refine ⟨fun i X => M * g i * ‖packet U.E j X‖, fun i => ae_of_all _ fun X => ?_, ?_⟩
  · let w := Canonical.Timing.lowWait U X (t + physicalS j) (τ.vec i)
    have h₁ := lowWait_unitGraph U hF hD he hc X (t + physicalS j) (hg i)
    have h₂ := hR h₁
    have hRow : R (V.symm w) = V.symm (Q w) := by
      dsimp only [Q]
      rw [carryApply, V.symm_apply_apply]
    rw [hRow] at h₂
    obtain ⟨u, hu, hub⟩ := lowWait_unitGraph U hF hD he hc X h h₂
    let z := packet U.E j X
    let W := Canonical.Timing.lowWait U X h
    let T := (S.jointEnergy c.hbar 1).power m
    change (S.jointEnergy c.hbar 1).graphBound m (V.symm (W (Q (z • w)))) _
    rw [map_smul, map_smul, map_smul]
    refine ⟨z • u, graphMem.mpr (T.graph.smul_mem z (graphMem.mp hu)), ?_⟩
    change ‖z • u‖ ≤ M * g i * ‖z‖
    rw [norm_smul, mul_comm (M*g i)]
    refine mul_le_mul_of_nonneg_left (hub.trans_eq ?_) (norm_nonneg _)
    dsimp [M, waitPrice]
    ring
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    change (∫⁻ X, ENNReal.ofReal ((M * g i * ‖packet U.E j X‖) ^ 2)) ≤ _
    simp_rw [mul_pow, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top), packet_density_lintegral, mul_one]

theorem eventually_ofReal_nat {T : ℝ≥0∞} (hT : T < ⊤) :
    ∀ᶠ j : ℕ in atTop, T ≤ ENNReal.ofReal j := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge T.toReal
  filter_upwards [eventually_ge_atTop j₀] with j hj
  exact (ENNReal.ofReal_toReal hT.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hj₀.trans (Nat.cast_le.mpr hj)))

variable {I : Type} [Finite I] {V : Set (Op x.H)}
  {σ : I → State x.H} {B : Canonical.Timing.DialBank x r} {d : Op x.H}

/-- The complete list has a common unit-scale graph budget independent
of the two dates, the dilation and the later placement. -/
theorem eventually_unitFlight (w : Field x) (hF : x.F = S.fock c.hbar)
    (hd : Canonical.Timing.conjugateRows B d)
    (hRows : RowOrders (S.jointEnergy c.hbar 1) V)
    (hσ : ∀ k, ListOrders (S.jointEnergy c.hbar 1) (σ k).vec) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε),
      U.d = carry (S.scaling (physicalS j)) d → ∀ τ : I → State x.H,
      (∀ k i, (τ k).vec i = S.scaling (physicalS j) ((σ k).vec i)) →
      ∀ k, ∀ Q ∈ returns (carry (S.scaling (physicalS j)) '' V), ∀ t h : ℝ,
        UnitGraph S j m (afterRow U (τ k) Q t h) (ENNReal.ofReal j) := by
  obtain ⟨D, N, hD, hCut⟩ := scaled_dial_cuts hF hd
  obtain ⟨n, _, C, _, hR⟩ := hRows.returns_price (S.joint_nonnegative c.quantum zero_le_one) m
  choose g hg hFin using fun k => hσ k n
  let M := waitPrice D N m * (C * waitPrice D N n)
  let T (k : I) := ENNReal.ofReal (M^2) * ∑' i, ENNReal.ofReal (g k i ^ 2)
  have hT (k : I) : T k < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFin k)
  filter_upwards [eventually_all.mpr fun k => eventually_ofReal_nat (hT k)] with j hj
  intro ι A ε U hU τ hτ k Q hQ t h
  rw [returns_carry] at hQ
  obtain ⟨R,hR',rfl⟩ := hQ
  have he : ∀ v, x.F.energy.P (Iic (D / physicalS j)) (U.d v) = U.d v := by
    rw [hU]
    exact (hCut j).1
  have hc : ∀ v, finiteCount x N (U.d v) := by
    rw [hU]
    exact (hCut j).2
  obtain ⟨f, hf, hp⟩ := afterRow_unitGraph U hF hD he hc (τ k) (g := g k)
    (fun i => by rw [hτ, LinearIsometryEquiv.symm_apply_apply]; exact hg k i) (hR R hR') t h
  exact ⟨f, hf, hp.trans (hj k)⟩

end QG.Scalar.Measurements.Laboratory
