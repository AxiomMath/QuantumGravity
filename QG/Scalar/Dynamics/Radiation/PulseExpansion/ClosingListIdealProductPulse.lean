import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProduct
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Exact moving-frame bookkeeping and graph prices on the zero-strength pulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def innerPulseComoving (x : Realized c) (L : ℝ)
    (U : Unitary x.H x.H) : Unitary x.H x.H :=
  ((x.F.scaling L).trans U).trans (x.F.scaling L).symm

private theorem innerPulseComoving_apply (x : Realized c) (L : ℝ)
    (U : Unitary x.H x.H) (u : x.H.E) :
    innerPulseComoving x L U u = (x.F.scaling L).symm (U (x.F.scaling L u)) := rfl

/-- The eleven unitary letters in their order of application. The inverse
colours act in reverse order at each impulse. -/
def innerPulseLetter (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (V : Fin 2 → ℝ → Unitary x.H x.H) (T : ℝ) (a : Amp) (L b : ℝ) :
    ℕ → Unitary x.H x.H
  | 0 | 6 => innerPulseComoving x L (V 1 1).symm
  | 1 | 7 => innerPulseComoving x L (V 0 1).symm
  | 2 => innerPulseComoving x L (A.W S B ((L*b) • dilate L a))
  | 3 | 9 => innerPulseComoving x L (V 0 1)
  | 4 | 10 => innerPulseComoving x L (V 1 1)
  | 5 => translations x.F.charge c.hbar (-T, 0)
  | 8 => innerPulseComoving x L (rareReturnOutgoingClosingLast A S B T a L b)
  | _ => LinearIsometryEquiv.refl ℂ x.H.E

/-- The literal ordered letters recover the maintained inner pulse. -/
theorem innerPulseLetter_word (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {Z : Unitary x.H x.H}
    {V : Fin 2 → ℝ → Unitary x.H x.H} (hZ : Z = (V 0 1).trans (V 1 1))
    (T : ℝ) (a : Amp) {L : ℝ} (hL : 0 < L) (b : ℝ) (v : x.H.E) :
    idealWordPrefix (fun j u => innerPulseLetter x A S B V T a L b j u) 11 v =
      innerPulse x A S B Z T a L b v := by
  let U := innerPulseLetter x A S B V T a L b
  change U 10 (U 9 (U 8 (U 7 (U 6 (U 5 (U 4 (U 3 (U 2 (U 1 (U 0 v)))))))))) = _
  simp only [U, innerPulseLetter, innerPulseComoving_apply,
    LinearIsometryEquiv.apply_symm_apply, translations_time, innerPulse, hZ,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  rw [← undilate_free S hF hL T, LinearIsometryEquiv.apply_symm_apply]

/-- The two colours cancel at each zero impulse, leaving precisely the
signed, macroscopic free wait. -/
theorem innerPulseLetter_zero_word (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {V : Fin 2 → ℝ → Unitary x.H x.H}
    (T : ℝ) (a : Amp) {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    idealWordPrefix (fun j u => innerPulseLetter x A S B V T a L 0 j u) 11 v =
      x.F.free T v := by
  rw [innerPulseLetter_word A S B hF rfl T a hL]
  simp only [innerPulse, rareReturnOutgoingClosingLast, mul_zero, zero_smul,
    freeFlight_zero_amp, neg_zero, A.W_zero, LinearIsometryEquiv.apply_symm_apply]
  rw [undilate_free S hF hL T, LinearIsometryEquiv.symm_apply_apply]

private theorem innerPulseLetter_zero_graph (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {V : Fin 2 → ℝ → Unitary x.H x.H} (hInv : ∀ i, (V i 1).symm = V i (-1))
    (T : ℝ) (a : Amp) {L p C : ℝ} (hL : 0 < L) (hC : 1 ≤ C)
    (hFlow : ∀ i, RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) p C)
    {j : ℕ} (hj : j < 11) {u z : x.H.E} (hGraph : Graph (x.F.energy.power p) u z) :
    x.F.energy.graphBound p (innerPulseLetter x A S B V T a L 0 j u) (C * ‖z‖) := by
  have hRot (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      x.F.energy.graphBound p (innerPulseComoving x L (V i t) u) (C * ‖z‖) := by
    rw [hF] at hGraph ⊢
    have hLab : Graph ((S.fock (L*c.hbar)).energy.power p) (S.scaling L u) (S.scaling L z) :=
      (rareReturn_ordered_scaledGraph S c hL p _ _).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hGraph)
    have h := rareReturn_ordered_scaledPrice S c hL (hFlow i t ht hLab)
    rw [innerPulseComoving_apply, hF]
    change (S.fock c.hbar).energy.graphBound p
      ((S.scaling L).symm (V i t (S.scaling L u))) (C * ‖z‖)
    simpa only [LinearIsometryEquiv.norm_map] using h
  have hRotF (i : Fin 2) :
      x.F.energy.graphBound p (innerPulseComoving x L (V i 1) u) (C * ‖z‖) :=
    hRot i 1 (by norm_num)
  have hRotI (i : Fin 2) :
      x.F.energy.graphBound p (innerPulseComoving x L (V i 1).symm u) (C * ‖z‖) := by
    rw [hInv]
    exact hRot i (-1) (by norm_num)
  have hId : x.F.energy.graphBound p u (C * ‖z‖) :=
    ⟨z, hGraph, le_mul_of_one_le_left (norm_nonneg _) hC⟩
  have hWait : x.F.energy.graphBound p (x.F.free T u) (C * ‖z‖) := by
    obtain ⟨hFree, hNorm⟩ := response_free_energyGraph p T hGraph
    exact ⟨_, hFree, hNorm.le.trans (le_mul_of_one_le_left (norm_nonneg _) hC)⟩
  interval_cases j <;> first
    | exact hRotI 1
    | exact hRotI 0
    | exact hRotF 0
    | exact hRotF 1
    | simpa only [innerPulseLetter, translations_time] using hWait
    | simpa only [innerPulseLetter, innerPulseComoving_apply, rareReturnOutgoingClosingLast,
        mul_zero, zero_smul, freeFlight_zero_amp, neg_zero, A.W_zero,
        LinearIsometryEquiv.symm_apply_apply] using hId

/-- Uniformly in the dilation and the signed date, all eleven
reference prefixes have the energy prices of the incoming dyad. -/
theorem innerPulse_zero_prefix_graphs (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hInv : ∀ i, (V i 1).symm = V i (-1))
    (hFlow : ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i,
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) m C)
    (k : ℕ) :
    ∃ Q ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → ∀ {v : x.H.E},
      (∀ᵐ e ∂x.F.energy.law v, e ≤ R) → ∀ (T : ℝ) (a : Amp) (j : ℕ), j ≤ 11 →
      ∀ m ≤ k, x.F.energy.graphBound m
        (idealWordPrefix (fun i u => innerPulseLetter x A S B V T a L 0 i u) j v)
        (R ^ m * (Q * ‖v‖)) := by
  classical
  choose K hK hRun using hFlow
  let C := 1 + ∑ m ∈ Finset.range (k + 1), K m
  have hSum : 0 ≤ ∑ m ∈ Finset.range (k + 1), K m :=
    Finset.sum_nonneg fun m _ => (hK m).le
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C ^ 11 * 2 ^ k, one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hC) (one_le_pow₀ (by norm_num)), ?_⟩
  intro L R hL hR v hCap T a j hj m hm
  have hKm : K m ≤ C := by
    have hOne : K m ≤ ∑ n ∈ Finset.range (k + 1), K n :=
      Finset.single_le_sum (fun n _ => (hK n).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [C]
    linarith
  have hFlowC (i : Fin 2) : RareReturnOrderedPowerFlow
      (S.fock (L*c.hbar)).energy (V i) m C := by
    intro t ht u z hGraph
    obtain ⟨w, hw, hn⟩ := hRun m hL i t ht hGraph
    exact ⟨w, hw, hn.trans (mul_le_mul_of_nonneg_right hKm (norm_nonneg _))⟩
  let U (i : ℕ) (u : x.H.E) := innerPulseLetter x A S B V T a L 0 i u
  have hGraph (i : ℕ) (hi : i ≤ 11) :
      x.F.energy.graphBound m (idealWordPrefix U i v) (C ^ i * ((1 + R) ^ m * ‖v‖)) := by
    induction i with
    | zero =>
      simpa only [idealWordPrefix_zero, pow_zero, one_mul, Real.rpow_natCast] using
        positivePower_of_upper_support x.F.energy (freeOrbit x.F c.quantum).positive
          (Nat.cast_nonneg m) (zero_le_one.trans hR) hCap
    | succ i ih =>
      obtain ⟨z, hz, hn⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨y, hy, hyN⟩ := innerPulseLetter_zero_graph A S B hF hInv T a
        (zero_lt_one.trans_le hL) hC hFlowC (Nat.lt_of_succ_le hi) hz
      rw [idealWordPrefix_succ]
      refine ⟨y, hy, hyN.trans ?_⟩
      calc
        _ ≤ C * (C ^ i * ((1 + R) ^ m * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hn (zero_le_one.trans hC)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨z, hz, hn⟩ := hGraph j hj
  refine ⟨z, hz, hn.trans ?_⟩
  have hR₀ := zero_le_one.trans hR
  have hRm : (1 + R) ^ m ≤ 2 ^ k * R ^ m := by
    calc
      _ ≤ (2 * R) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ m * R ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) (pow_nonneg hR₀ _)
  calc
    _ ≤ C ^ 11 * ((2 ^ k * R ^ m) * ‖v‖) := by
      gcongr
    _ = _ := by ring

/-- Telescope the combined error on the actual zero-strength prefixes.
The two comparison prices may come from a single generator estimate. -/
theorem innerPulse_norm_of_differences
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {Z : Unitary x.H x.H} {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hZ : Z = (V 0 1).trans (V 1 1)) (hInv : ∀ i, (V i 1).symm = V i (-1))
    (hFlow : ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i,
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) m C)
    (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → ∀ {v : x.H.E},
      (∀ᵐ e ∂x.F.energy.law v, e ≤ R) →
      ∀ (T : ℝ) (a : Amp) (b γ G : ℝ)
        (labels : ℕ → Amp) (angle : ℕ → ℝ),
      labels 0 = 0 → (∑ j ∈ Finset.range 11, angle j) = -γ →
      (∀ j < 11, ∀ u : x.H.E, ∀ D : ℝ,
        (∀ m ≤ k, x.F.energy.graphBound m u (R ^ m * D)) →
        ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) labels angle j u -
          innerPulseLetter x A S B V T a L 0 j u‖ ≤
          G * (|b| * R + L ^ (-(2 : ℝ)) * R ^ 3) * D) →
      ‖(S.displacement (labels 11)).symm (cis (-γ) • innerPulse x A S B Z T a L b v) -
        x.F.free T v‖ ≤ (K * G) * (|b| * R + L ^ (-(2 : ℝ)) * R ^ 3) * ‖v‖ := by
  obtain ⟨Q, hQ, hPrefix⟩ := innerPulse_zero_prefix_graphs A S B hF hInv hFlow k
  refine ⟨11 * Q, by linarith, ?_⟩
  intro L R hL hR v hCap T a b γ G labels angle hStart hAngle hStep
  let U := innerPulseLetter x A S B V T a L b
  let U₀ (j : ℕ) (u : x.H.E) := innerPulseLetter x A S B V T a L 0 j u
  let W := idealMovingLetter S U labels angle
  let price := (Q * G) * (|b| * R + L ^ (-(2 : ℝ)) * R ^ 3) * ‖v‖
  have hBound (j : ℕ) (hj : j < 11) :
      ‖W j (idealWordPrefix U₀ j v) - U₀ j (idealWordPrefix U₀ j v)‖ ≤ price := by
    let u := idealWordPrefix U₀ j v
    exact (hStep j hj u (Q * ‖v‖) (hPrefix hL hR hCap T a j hj.le)).trans_eq
      (by dsimp only [price]; ring)
  have h := idealWordPrefix_norm_le (v := v) (n := 11)
    (fun j _ => idealMovingLetter_isometry S U labels angle j) hBound
  change ‖idealWordPrefix W 11 v -
    idealWordPrefix (fun j u => innerPulseLetter x A S B V T a L 0 j u) 11 v‖ ≤ _ at h
  rw [show W = idealMovingLetter S U labels angle from rfl,
    idealWordPrefix_moving, hAngle, hStart, S.displacement_zero,
    show U = innerPulseLetter x A S B V T a L b from rfl,
    innerPulseLetter_word A S B hF hZ T a (zero_lt_one.trans_le hL),
    innerPulseLetter_zero_word A S B hF T a (zero_lt_one.trans_le hL)] at h
  exact h.trans_eq (by simp only [price, Nat.cast_ofNat]; ring)

/-- A uniform norm estimate on every incident dyad. The model errors and
the strength differences need only be supplied on inputs with the
reference prefix graph prices. -/
theorem closingList_innerPulse_norm_of_letters
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {Z : Unitary x.H x.H} {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hZ : Z = (V 0 1).trans (V 1 1)) (hInv : ∀ i, (V i 1).symm = V i (-1))
    (hFlow : ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i,
      RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) m C)
    (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → ∀ {v : x.H.E},
      (∀ᵐ e ∂x.F.energy.law v, e ≤ R) →
      ∀ (T : ℝ) (a : Amp) (b γ G : ℝ)
        (labels : ℕ → Amp) (angle : ℕ → ℝ) (model : ℕ → x.H.E → x.H.E),
      labels 0 = 0 → (∑ j ∈ Finset.range 11, angle j) = -γ →
      (∀ j < 11, ∀ u : x.H.E, ∀ D : ℝ,
        (∀ m ≤ k, x.F.energy.graphBound m u (R ^ m * D)) →
        ‖model j u - innerPulseLetter x A S B V T a L 0 j u‖ ≤ G * |b| * R * D ∧
        ‖idealMovingLetter S (innerPulseLetter x A S B V T a L b) labels angle j u -
          model j u‖ ≤ G * L ^ (-(2 : ℝ)) * R ^ 3 * D) →
      ‖(S.displacement (labels 11)).symm (cis (-γ) • innerPulse x A S B Z T a L b v) -
        x.F.free T v‖ ≤ (K * G) * (|b| * R + L ^ (-(2 : ℝ)) * R ^ 3) * ‖v‖ := by
  obtain ⟨K,hK,hNorm⟩ := innerPulse_norm_of_differences A S B hF hZ hInv hFlow k
  refine ⟨K,hK,?_⟩
  intro L R hL hR v hCap T a b γ G labels angle model hStart hAngle hStep
  refine hNorm hL hR hCap T a b γ G labels angle hStart hAngle ?_
  intro j hj u D hGraph
  obtain ⟨hNear,hModel⟩ := hStep j hj u D hGraph
  exact (norm_sub_le_norm_sub_add_norm_sub _ (model j u) _).trans
    ((add_le_add hModel hNear).trans_eq (by ring))

/-- The constant multiplying the common per-letter price leaves its
subpower growth unchanged. -/
theorem closingList_innerPulse_norm_price_subpower (K : ℝ) {G : ℝ → ℝ}
    (hG : subpower atTop id G 0) :
    subpower atTop id (fun L => K * G L) 0 :=
  radialSubpower_mul (radialSubpower_const K) hG

end QG.Scalar.Dynamics.Radiation
