import QG.Scalar.Integration.Charts.RegisteredCausalPhase
import QG.Scalar.Fields.Operators.MarkedInstantaneous
import QG.Scalar.Fields.Peierls.WaitMarkedTangent
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Cutoffs.Flight

/-! The instantaneous word and signed wait comparison on the original registered field. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Integration

open ScalarModel Witness Boson Recognition QG.Approximation QG.Scalar.Geometry
open private realized_wait_zero actualWait_continuous actualWait_symm from
  QG.Scalar.Fields.Operators.OrientedSource

private theorem pulledWait_hasDerivAt {c : Constants} {x : Realized c}
    (L s : ℝ) {v k : x.H.E} (hk : Graph x.D.energy.operator v k) :
    HasDerivAt (fun t => x.wait (L * t) ((x.wait (L * s)).symm v))
      (L • ((-(Complex.I : ℂ) / c.hbar) • k)) s := by
  have hTime : HasDerivAt (fun t : ℝ => L * (t - s)) L s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).sub_const s).const_mul L
  have h := (QG.Cutoffs.waitDerivative hk).scomp_of_eq s hTime (by simp)
  have hOrbit :
      (fun t => x.wait (L * (t - s)) v) =
        fun t => x.wait (L * t) ((x.wait (L * s)).symm v) := by
    funext t
    rw [actualWait_symm]
    change x.D.S.act (.wait (L * (t - s))) v =
      x.D.S.act (.wait (L * t)) (x.D.S.act (.wait (-(L * s))) v)
    rw [x.D.S.wait_add, mul_sub, sub_eq_add_neg]
  rw [← hOrbit]
  exact h

open private regularAppendLeft emptyHistoryVariation from QG.Scalar.Geometry.Flow.Composition
open private L2Limit_congr from QG.Scalar.Geometry.Spacetime.Restart
open private l2Limit_unique tangent_inverse_agrees from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private gaussianWord_congr from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

private theorem instantaneous_historyVariation {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {S : History → Tangent} (hS : Canonical.Linearizes e S)
    (h : History) (hh : Canonical.Regular e h) (hz : ∀ q ∈ h, q.2 = 0) (z : Label) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      historyVariation e h z t =ᵐ[volume] historyVariation e [] z t := by
  induction h using List.reverseRecOn with
  | nil => exact Eventually.of_forall fun _ => EventuallyEq.rfl
  | append_singleton h a ih =>
    obtain ⟨_, _, _, _, ⟨N⟩⟩ := (hS (h ++ [a]) hh z).1 h.length (by simp)
    have hWait : a.2 = 0 := hz a (by simp)
    have hStep (u : ℝ) (hu : u ∈ N.domain) :
        Canonical.follow e (h ++ [a]) (u • energyData c z) =ᵐ[volume]
          Canonical.follow e h (u • energyData c z) + energyData c a.1 := by
      rw [followAppendWait, hWait]
      simpa only [List.take_append_length, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some] using (N.equation u hu).2.2.1.1
    have hZero : Canonical.follow e (h ++ [a]) =ᵐ[volume] Canonical.follow e h + energyData c a.1 := by
      simpa only [zero_smul] using hStep 0 N.centre
    have hNear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ N.domain :=
      nhdsWithin_le_nhds (N.openDomain.mem_nhds N.centre)
    filter_upwards [hNear, ih (regularAppendLeft e hh) (fun q hq => hz q (List.mem_append_left _ hq))]
      with t ht hPrev
    have hDiff := (hStep t ht).sub hZero
    rw [add_sub_add_right_eq_sub] at hDiff
    have hVar : historyVariation e (h ++ [a]) z t =ᵐ[volume] historyVariation e h z t := by
      filter_upwards [hDiff] with k hk
      simpa only [historyVariation, toAmp, weightedAmp, Pi.smul_apply] using
        congrArg (fun v => (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (t⁻¹ • v)) hk
    exact hVar.trans hPrev

/-- At every regular instantaneous history the canonical inverse tangent
fixes each physical amplitude as an element of Lebesgue L². -/
theorem instantaneous_inverse_tangent {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {S : History → Tangent} (hS : Canonical.Linearizes e S)
    {h : History} (hh : Canonical.Regular e h) (hz : ∀ q ∈ h, q.2 = 0)
    {f : Amp} (hf : Amplitude f) :
    (S h).inverse f =ᵐ[volume] f := by
  apply tangent_inverse_agrees (c := c) (B := tangentId) _ hf
  intro z
  have he := L2Limit_congr ((instantaneous_historyVariation e hS h hh hz z).mono fun _ ht => ht.symm)
    EventuallyEq.rfl (emptyHistoryVariation e z)
  exact l2Limit_unique (hS h hh z).2 he

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

set_option maxHeartbeats 900000 in
/-- Measured centering on the original registered field gives the ordered
Gaussian characteristic for every finite instantaneous marked word. -/
theorem registered_instantaneous_characteristic
    (a : List (History × Amp))
    (ha : ∀ b ∈ a, Amplitude b.2 ∧ ∀ q ∈ b.1, q.2 = 0) :
    let x := finalCut F p o
    let w := Fields.field F.finalLaws p o
    Tendsto (fun L => ev x.o (a.map (fluctuation w L)).prod) atTop
      (𝓝 (gaussianWord (a.map Prod.snd))) :=
  Fields.marked_instantaneous_characteristic (Fields.field F.finalLaws p o)
    (lateShear c) completedSectors whiteBasis rfl F.finalLaws.field.1 a ha

set_option maxHeartbeats 900000 in
/-- Each finite instantaneous graph word evaluates to the same column
after measured centering, on the ordered microscopic word domain. -/
theorem registered_instantaneous_word_evaluates
    {L : ℝ} (hL : 0 < L) (a : List (History × Amp))
    (ha : ∀ b ∈ a, Amplitude b.2 ∧ ∀ q ∈ b.1, q.2 = 0)
    {v y : completedHilbert.E}
    (hy : QG.Targets.Evaluates
      (a.map fun b => ((Fields.field F.finalLaws p o).Φ (dilate L b.2)).operator) v y) :
    QG.Targets.Evaluates (a.flatMap (centered (Fields.field F.finalLaws p o) L)) v y :=
  Fields.marked_instantaneous_word_evaluates (Fields.field F.finalLaws p o)
    (lateShear c) completedSectors whiteBasis rfl F.finalLaws.field.1 hL a ha hy

set_option maxHeartbeats 1400000 in
/-- The instantaneous characteristic has the pulled-back labels of the
same Einstein background and tangent used by the trajectory and phase
contracts. -/
theorem registeredBackgroundWithInstantaneousCharacteristic :
    let E := solveEinsteinFlow c
    let x := finalCut F p o
    let w := Fields.field F.finalLaws p o
    ∃ e : Canonical.Background x, e.flow = E.flow ∧ e.lift = E.base.lift ∧
      Canonical.FiniteDependence e ∧ ∃ S : History → Tangent, Canonical.Linearizes e S ∧
        (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
        (Canonical.Trajectories w e S → Canonical.CausalPhase w e) ∧
        ∀ a : List (History × Amp),
          (∀ q ∈ a, Amplitude q.2 ∧ Canonical.Regular e q.1 ∧ ∀ r ∈ q.1, r.2 = 0) →
          Tendsto (fun L => ev x.o (a.map (fluctuation w L)).prod) atTop
            (𝓝 (gaussianWord (a.map fun q => (S q.1).inverse q.2))) := by
  intro E x w
  obtain ⟨e, hFlow, hLift, hFinite, S, hS, hBound, hPhase⟩ :=
    registeredBackgroundWithCausalPhase F p o
  refine ⟨e, hFlow, hLift, hFinite, S, hS, hBound, hPhase, fun a ha => ?_⟩
  have hGaussian :
      gaussianWord (a.map (fun q => (S q.1).inverse q.2)) =
        gaussianWord (a.map Prod.snd) := by
    apply gaussianWord_congr
    induction a with
    | nil => exact .nil
    | cons q a ih =>
      obtain ⟨hf, hh, hz⟩ := ha q List.mem_cons_self
      exact .cons (instantaneous_inverse_tangent e hS hh hz hf)
        (ih fun r hr => ha r (List.mem_cons_of_mem _ hr))
  rw [hGaussian]
  exact registered_instantaneous_characteristic F p o a (fun q hq => ⟨(ha q hq).1, (ha q hq).2.2⟩)

set_option maxHeartbeats 1000000 in
/-- A comparison column started at the registered kicked column has a
signed inverse-transport identity. Its Hilbert norm error is at most the
uniform defect bound times the absolute duration. The unbounded energy
graph is used on the supplied comparison column at each reached date. -/
theorem registered_nonzero_wait_comparison (L : ℝ) (d : History) (i : ℕ)
    (hi : i < d.length) (hτ : waitTime d i ≠ 0)
    (v b k : ℝ → (finalCut F p o).H.E)
    (h0 : v 0 = run (Fields.field F.finalLaws p o) L (atDate d i 0) (finalCut F p o).o)
    (hv : ∀ s ∈ uIcc 0 (waitTime d i), HasDerivAt v (b s) s)
    (hk : ∀ s ∈ uIcc 0 (waitTime d i), Graph (finalCut F p o).D.energy.operator (v s) (k s))
    (hR : ContinuousOn (fun s => b s - L • ((-(Complex.I : ℂ) / c.hbar) • k s))
      (uIcc 0 (waitTime d i))) :
    let x := finalCut F p o
    let w := Fields.field F.finalLaws p o
    let τ := waitTime d i
    let R := fun s => b s - L • ((-(Complex.I : ℂ) / c.hbar) • k s)
    (x.wait (L * τ)).symm (v τ - run w L (atDate d i τ) x.o) =
      (∫ s in (0 : ℝ)..τ, (x.wait (L * s)).symm (R s)) ∧
    ∀ C : ℝ, (∀ s ∈ uIcc 0 τ, ‖R s‖ ≤ C) →
      ‖v τ - run w L (atDate d i τ) x.o‖ ≤ C * |τ| := by
  intro x w τ R
  let U (s : ℝ) := x.wait (L * s)
  let q (s : ℝ) := (U s).symm (v s)
  let defect (s : ℝ) := (U s).symm (R s)
  have hu (u : x.H.E) : Continuous (fun s => U s u) :=
    (actualWait_continuous u).comp (continuous_const.mul continuous_id)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 τ) : HasDerivAt q (defect s) s :=
    Fields.inverse_unitary_column_deriv (fun u => (hu u).continuousAt)
      (pulledWait_hasDerivAt L s (hk s hs)) (hv s hs)
  have hc : ContinuousOn defect (uIcc 0 τ) := by
    intro s hs
    exact unitary_tendsto_apply (fun u => by
      simp only [U, actualWait_symm]
      exact ((actualWait_continuous u).comp
        (continuous_const.mul continuous_id).neg).continuousAt.continuousWithinAt.tendsto)
      (hR s hs)
  have he : EqOn (deriv q) defect (uIcc 0 τ) := fun s hs => (hd s hs).deriv
  have hInt : IntervalIntegrable (deriv q) volume 0 τ := (hc.congr he).intervalIntegrable
  have hFTC : q τ - q 0 = ∫ s in (0 : ℝ)..τ, defect s := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun s hs => (hd s hs).differentiableAt) hInt]
    exact intervalIntegral.integral_congr he
  have hStart : q 0 = v 0 := by
    change (x.wait (L * 0)).symm (v 0) = v 0
    rw [mul_zero, actualWait_symm, neg_zero, realized_wait_zero]
  have hEnd : run w L (atDate d i τ) x.o = U τ (v 0) := by
    rw [Fields.run_atDate_wait w L d i hi hτ, h0]
  have hIdentity : (U τ).symm (v τ - run w L (atDate d i τ) x.o) =
      ∫ s in (0 : ℝ)..τ, defect s := by
    rw [hEnd, map_sub, LinearIsometryEquiv.symm_apply_apply, ← hStart]
    exact hFTC
  refine ⟨hIdentity, fun C hC => ?_⟩
  rw [← (U τ).symm.norm_map, hIdentity]
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := τ) (C := C) (f := defect) (fun s hs => by
      rw [show ‖defect s‖ = ‖R s‖ from LinearIsometryEquiv.norm_map (U s).symm (R s)]
      exact hC s (uIoc_subset_uIcc hs))
  simpa only [sub_zero] using hBound

end QG.Scalar.Integration
