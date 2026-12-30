import QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
import QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
import QG.Scalar.Scattering.Shifts.HardShiftGatedSupport

/-! Identification of the Cartesian forms with the canonical active section integrals. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition

set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockSlotBound lowerClock_slotTerm lowerClock_slotMeasure lowerClock_slotLeft lowerClock_slotRight
  lowerClock_slot_coords_quasi lowerClock_slotForm lowerClock_slotForm_apply
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private lowerClock_rawColumn lowerClock_conjugateColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae lowerClock_pvColumn_ae lowerClock_free_zero
  from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_slotPair lowerClock_slotPair_inner lowerClock_slotGenerator
  lowerClock_slotGenerator_free_inner lowerClock_slotGenerator_free_tendsto
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open Canonical.LogMass

private theorem lowerClock_cutSlotForm_entry (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (D : ℝ) (F : Shell n → Sector (2+m))
    (G : Shell n → Sector (2+l))
    (U : Spins (2+m) → LowerClockCartesianL2 m n) (V : Spins (2+l) → LowerClockCartesianL2 l n)
    (L : Spins (2+m) → Spins (2+l) → ℝ)
    (hK : ∀ i j, LowerClockSlotBound p (lowerClock_cutKernel D K) n i j (L i j))
    (hU : ∀ i, U i =ᵐ[lowerClock_cartesianMeasure m n] fun z => cartesian c (F z.1) z.2 i)
    (hV : ∀ j, V j =ᵐ[lowerClock_cartesianMeasure l n] fun z => cartesian c (G z.1) z.2 j)
    (hzero : ∀ᵐ z ∂lowerClock_slotMeasure p m l n, D < (total z.2.1).1 →
      F z.1 z.2.1 = 0 ∨ G z.1 z.2.2 = 0) :
    Integrable (fun z => contraction K (F z.1) (G z.1) z.2)
      (lowerClock_slotMeasure p m l n) ∧
    (∑ i, ∑ j, lowerClock_slotForm p (lowerClock_cutKernel D K) n i j (hK i j) (U i) (V j)) =
      ∫ k, RadialForms.entry p K (F k) (G k) := by
  let μ := lowerClock_slotMeasure p m l n
  let q (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotTerm c (lowerClock_cutKernel D K) i j (U i) (V j)
  have hq (i j) : Integrable (q i j) μ := (hK i j (U i) (V j)).1
  have hsum : Integrable (fun z => ∑ i, ∑ j, q i j z) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j))
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae hμ.1
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have he : (fun z => ∑ i, ∑ j, q i j z) =ᵐ[μ]
      fun z => contraction K (F z.1) (G z.1) z.2 := by
    filter_upwards [hc, hzero, ae_all_iff.mpr (fun i => hL.ae (hU i)),
      ae_all_iff.mpr (fun j => hR.ae (hV j))] with z hz hzero hu hv
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hleft := congrFun (invariant_cartesian_of_massShell (c := c) (F z.1) hz.1) i
    have hright := congrFun (invariant_cartesian_of_massShell (c := c) (G z.1) hz.2.1) j
    dsimp only [q, lowerClock_slotTerm]
    rw [hu i, hv j]
    unfold invariant at hleft hright
    unfold lowerClock_slotLeft lowerClock_slotRight
    rw [hleft, hright]
    by_cases hD : (total z.2.1).1 ≤ D
    · simp only [lowerClock_cutKernel, hD, ite_true]
    · rcases hzero (lt_of_not_ge hD) with h | h <;> simp [h]
  refine ⟨hsum.congr he, ?_⟩
  simp only [lowerClock_slotForm_apply]
  change (∑ i, ∑ j, ∫ z, q i j z ∂μ) = _
  simp_rw [← integral_finsetSum _ (fun j _ => hq _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j)),
    integral_congr_ae he]
  exact integral_prod _ (hsum.congr he)

private theorem lowerClock_cut_raw_left_zero (p : Packets x) (m l n N : ℕ)
    (B : ℝ) (u : x.H.E) (a : Spins n) :
    ∀ᵐ z ∂lowerClock_slotMeasure p m l n, gateActiveCap c B n < (total z.2.1).1 →
      spectator x (LowerClock.cut x B N u) z.1 a z.2.1 = (0 : Spins (2+m) → ℂ) := by
  let P := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite P
  obtain ⟨hL, _⟩ := ae_shell_projections P (local_marginals P)
  let L := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hL
  have h := ae_all_iff.mpr (fun i : Spins (2+m) =>
    L.ae (cut_append_activeEnergy_support (by omega : 2 ≤ 2+m) B N u (Fin.append i a)))
  filter_upwards [h] with z hz hD
  funext i
  have e := hz i hD
  change x.F.wave (2+m+n) _ (Fin.append (c.hbar⁻¹ • z.2.1) z.1) _ = 0 at e
  simp only [spectator, invariant, e, mul_zero, Pi.zero_apply]

private theorem lowerClock_cut_raw_right_zero (p : Packets x) (m l n N : ℕ)
    (B : ℝ) (v : x.H.E) (a : Spins n) :
    ∀ᵐ z ∂lowerClock_slotMeasure p m l n, gateActiveCap c B n < (total z.2.1).1 →
      spectator x (LowerClock.cut x B N v) z.1 a z.2.2 = (0 : Spins (2+l) → ℂ) := by
  let P := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite P
  obtain ⟨_, hR⟩ := ae_shell_projections P (local_marginals P)
  let R := QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving hR
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae P.1
  have h := ae_all_iff.mpr (fun j : Spins (2+l) =>
    R.ae (cut_append_activeEnergy_support (by omega : 2 ≤ 2+l) B N v (Fin.append j a)))
  filter_upwards [h, hc] with z hz hc hD
  funext j
  have e := hz j (hc.2.2 ▸ hD)
  change x.F.wave (2+l+n) _ (Fin.append (c.hbar⁻¹ • z.2.2) z.1) _ = 0 at e
  simp only [spectator, invariant, e, mul_zero, Pi.zero_apply]

private theorem lowerClock_cut_adjoint (B : ℝ) (N : ℕ) :
    (LowerClock.cut x B N).adjoint = LowerClock.cut x B N := by
  let P := x.F.number.P (Iic (N : ℝ))
  let G := LowerClock.gate x B
  have hP : P.adjoint = P := x.F.number.symm _ measurableSet_Iic
  have hG : G.adjoint = G := (LowerClock.gate_isSelfAdjoint x B).adjoint_eq
  have hcut : LowerClock.cut x B N = G * P :=
    ContinuousLinearMap.ext (LowerClock.cut_apply_eq_gate x B N)
  rw [hcut]
  change star (G * P) = G * P
  rw [star_mul, show star P = P from hP, show star G = G from hG, ← hcut]
  ext u : 1
  apply wave_extensionality x.F
  intro k
  filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic k (G u),
    LowerClock.gate_wave x B k u, LowerClock.cut_wave x B N k u] with z hA hB hC
  change x.F.wave k (P (G u)) z = _
  rw [hA, hB, hC]
  simp only [Finset.mem_Icc, Set.mem_Iic, Nat.cast_le]
  by_cases h₁ : k ≤ N <;> by_cases h₂ : 2 ≤ k <;>
    by_cases h₃ : (freeTotal c.hbar z).1 ∈ LowerClock.energySlice c B k <;>
    simp [h₁, h₂, h₃]

/-- The gated active lift of a single kernel and its untransformed lift
have bounded operator representatives. Both free ends of the active lift
are the signed half phase of the same untransformed lift. -/
theorem lowerClock_cutLift_operators (p : Packets x) {m l : ℕ}
    (K : KernelRS (2+m) (2+l)) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (B : ℝ) (n N : ℕ) (C : Spins (2+m) → Spins (2+l) → ℝ)
    (hK : ∀ i j, LowerClockSlotBound p (lowerClock_cutKernel (gateActiveCap c B n) K) n i j (C i j)) :
    ∃ X Y : Op x.H,
      (∀ u v, ⟪v, X u⟫_ℂ = RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
        (LowerClock.cut x B N u) (LowerClock.cut x B N v)) ∧
      (∀ u v, ⟪v, Y u⟫_ℂ = RadialForms.lifted x (RadialForms.entry p K) n
        (LowerClock.cut x B N u) (LowerClock.cut x B N v)) ∧
      (∀ out u, Tendsto (fun t => delayFreeConjugate x X t u) (times out)
        (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • Y u))) := by
  let D := gateActiveCap c B n
  let P := LowerClock.cut x B N
  let γ : ℂ := RadialForms.coefficient (2+m) (2+l) n
  let M := lowerClock_cutKernel D K
  let X (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotGenerator p M ϑ w a i j (hK i j)
  let Y (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotPair p M ϑ a i j (hK i j)
  let R (T : Spins n → Spins (2+m) → Spins (2+l) → Op x.H) : Op x.H :=
    γ • ∑ a, ∑ i, ∑ j, P.adjoint * T a i j * P
  refine ⟨R X, R Y, ?_, ?_, ?_⟩
  · intro u v
    simp only [R, RadialForms.lifted, _root_.smul_apply, inner_smul_right,
      _root_.sum_apply, inner_sum, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hslot (i j) :
        ⟪P v, X a i j (P u)⟫_ℂ =
        (lowerClock_slotForm p M n i j (hK i j)
          (lowerClock_rawColumn ϑ m n a i (P u)) (lowerClock_conjugateColumn ϑ w l n a j 0 (P v)) -
         lowerClock_slotForm p M n i j (hK i j)
          (lowerClock_conjugateColumn ϑ w m n a i 0 (P u)) (lowerClock_rawColumn ϑ l n a j (P v))) / 4 := by
      simpa only [X, delayFreeConjugate_apply, neg_zero, lowerClock_free_zero, one_apply_eq_self] using
        lowerClock_slotGenerator_free_inner p M ϑ hw a i j (hK i j) 0 (P u) (P v)
    simp only [hslot, ← Finset.sum_div, Finset.sum_sub_distrib, RadialForms.active]
    have hL := lowerClock_cutSlotForm_entry p K D
      (fun k => spectator x (P u) k a) (fun k => transform ϑ (some w) (spectator x (P v) k a))
      (fun i => lowerClock_rawColumn ϑ m n a i (P u))
      (fun j => lowerClock_conjugateColumn ϑ w l n a j 0 (P v)) C hK
          (fun i => lowerClock_rawColumn_ae ϑ m n a i (P u))
          (fun j => lowerClock_pvColumn_ae ϑ hw l n a j (P v))
          ((lowerClock_cut_raw_left_zero p m l n N B u a).mono fun _ h hD => Or.inl (h hD))
    have hR := lowerClock_cutSlotForm_entry p K D
      (fun k => transform ϑ (some w) (spectator x (P u) k a)) (fun k => spectator x (P v) k a)
      (fun i => lowerClock_conjugateColumn ϑ w m n a i 0 (P u))
      (fun j => lowerClock_rawColumn ϑ l n a j (P v)) C hK
          (fun i => lowerClock_pvColumn_ae ϑ hw m n a i (P u))
          (fun j => lowerClock_rawColumn_ae ϑ l n a j (P v))
          ((lowerClock_cut_raw_right_zero p m l n N B v a).mono fun _ h hD => Or.inr (h hD))
    let := conservation_sigmaFinite (p.coarea (2+m) (2+l) (by omega) (by omega))
    rw [hL.2, hR.2, integral_div]
    simp only [RadialForms.entry]
    rw [integral_sub hL.1.integral_prod_left hR.1.integral_prod_left]
  · intro u v
    simp only [R, Y, RadialForms.lifted, _root_.smul_apply, inner_smul_right,
      _root_.sum_apply, inner_sum, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, lowerClock_slotPair_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (lowerClock_cutSlotForm_entry p K D _ _ _ _ C hK
      (fun i => lowerClock_rawColumn_ae ϑ m n a i (P u))
      (fun j => lowerClock_rawColumn_ae ϑ l n a j (P v))
      ((lowerClock_cut_raw_left_zero p m l n N B u a).mono fun _ h hD => Or.inl (h hD))).2
  · intro out u
    have hPadj : P.adjoint = P := lowerClock_cut_adjoint B N
    have hPf (t : ℝ) (q : x.H.E) : P (x.F.free t q) = x.F.free t (P q) :=
      lowerClock_cut_free N t q
    have he (t : ℝ) :
        delayFreeConjugate x (R X) t u =
          γ • ∑ a, ∑ i, ∑ j, P (delayFreeConjugate x (X a i j) t (P u)) := by
      simp only [R, delayFreeConjugate_apply, _root_.smul_apply,
        _root_.sum_apply, mul_apply_eq_comp, hPadj,
        _root_.map_sum, map_smul, hPf]
    simp only [he]
    have h (a i j) := P.continuous.tendsto _ |>.comp
      (lowerClock_slotGenerator_free_tendsto p M ϑ hw a i j (hK i j) out (P u))
    have ht := tendsto_finsetSum Finset.univ (fun a _ =>
      tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finsetSum Finset.univ (fun j _ => h a i j)))
    simpa only [Function.comp_apply, map_smul, ← Finset.smul_sum, ← smul_comm γ,
      R, Y, _root_.smul_apply, _root_.sum_apply,
      mul_apply_eq_comp, hPadj] using ht.const_smul γ

end QG.Scalar.Scattering
