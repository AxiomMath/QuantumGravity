import QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory
import QG.Scalar.Laboratory.Communication.Offers.GateInterval

/-! Fixed pilot displacements commute with the differentiated gate path
and with ordinary writers acting away from the pilot occupations. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Means Ordinary Step)
open private skewODE_unique from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private pilot_gate_local_sum from QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {slots : List (ℝ × ℝ)}
  (C : Circle D S ε y g slots)

private theorem gateDerivative_commute_of_generators {Q : Op x.H}
    (hQ : ∀ k, Commute Q (C.K k)) {G : ℝ → Unitary x.H x.H}
    (hG : GateDerivative C G) {a : ℝ} (hInit : ∀ v, G a v = v) (b : ℝ) :
    Commute Q (unitaryOp (G b)) := by
  let K (u : ℝ) : Op x.H := ∑ k, C.rate k u • C.K k
  let B (u : ℝ) : Op x.H := (-Complex.I) • K u
  have hSelf (u : ℝ) : IsSelfAdjoint (K u) := by
    unfold IsSelfAdjoint K
    simp only [star_sum, star_smul, star_trivial, fun k => (C.gates k).1.star_eq]
  have hSkew (u : ℝ) : (B u).adjoint = -B u := by
    change star ((-Complex.I) • K u) = -((-Complex.I) • K u)
    simp [star_smul, Complex.conj_I, (hSelf u).star_eq]
  have hComm (u : ℝ) : Commute Q (B u) :=
    (Commute.sum_right _ _ _ (fun k _ => (hQ k).smul_right (C.rate k u))).smul_right (-Complex.I)
  apply ContinuousLinearMap.ext
  intro v
  change Q (G b v) = G b (Q v)
  have hLeft (u : ℝ) : HasDerivAt (fun t => Q (G t v)) (B u (Q (G u v))) u := by
    rw [← show Q (B u (G u v)) = B u (Q (G u v)) from DFunLike.congr_fun (hComm u).eq _]
    exact (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hG u v)
  exact congrFun (skewODE_unique hSkew hLeft (fun u => hG u (Q v)) (by rw [hInit, hInit])) b

/-- Commutation with the ordinary steps gives commutation with their
differentiated gate path at every date and for any normalization date. -/
theorem gateDerivative_commute_of_does (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    {Q : Op x.H} (hQ : ∀ (k : Fin g.length) (U : Unitary x.H x.H),
      Canonical.Timing.does D U (g.get k) → Commute Q (unitaryOp U))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    {a : ℝ} (hInit : ∀ v, G a v = v) (b : ℝ) : Commute Q (unitaryOp (G b)) := by
  apply gateDerivative_commute_of_generators C _ hG hInit b
  intro k
  obtain ⟨U, _, hU, hK⟩ := StageParity.drive_generator D S (g.get k) (hSep k)
  rw [(hUse k).1, hK]
  exact ((Commute.one_right _).sub_right (hQ k U hU)).smul_right _

/-- A pilot displacement at a fixed date commutes with the gate path at
every date when the prescribed steps avoid its pilot modes. -/
theorem gateDerivative_commute_pilotShift (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (s : Finset ι) (hSlots : ∀ k : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get k))
    (z : Means ι) (t : ℝ) {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    {a : ℝ} (hInit : ∀ v, G a v = v) (b : ℝ) :
    Commute (unitaryOp (pilotShiftAt A s z t)) (unitaryOp (G b)) :=
  gateDerivative_commute_of_does C hUse hSep
    (fun k _ hU => (pilotShift_does_commute D J hJ s z t hU (hSlots k)).symm) hG hInit b

theorem gateDerivative_commute_datedPilot (hUse : uses C (StageParity.drive D S))
    (hSep : ∀ k : Fin g.length, QG.Scalar.Laboratory.labStepSeparated (g.get k))
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (s : Finset ι) (hSlots : ∀ k : Fin g.length, ∀ i ∈ s, i ∉ gateSlots (g.get k))
    (z : Means ι) (t : ℝ) (hOff : ∀ i ∉ s, z i t = 0)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    {a : ℝ} (hInit : ∀ v, G a v = v) (b : ℝ) :
    Commute (unitaryOp (x.F.D (datedPilotLabel A z t))) (unitaryOp (G b)) := by
  rw [← pilotShiftAt_eq_dated A s z t hOff]
  exact gateDerivative_commute_pilotShift C hUse hSep J hJ s hSlots z t hG hInit b

omit [Fintype ι] in
private theorem occupationUpdate_local_of_changeNumber (s : Finset ι)
    (F : (ι → ℕ) → ι → ℕ)
    (hUpdate : ∀ d i, i ∈ s → ∀ k, F (changeNumber d i k) = changeNumber (F d) i k)
    (d e : ι → ℕ) (he : ∀ i ∉ s, d i = e i) (j : ι) (hj : j ∉ s) :
    F d j = F e j := by
  have h (p : Finset ι) (hp : p ⊆ s) : F (fun i => if i ∈ p then e i else d i) j = F d j := by
    induction p using Finset.induction_on with
    | empty => simp
    | insert i p hi ih =>
      have his : i ∈ s := hp (Finset.mem_insert_self _ _)
      have heq : (fun k => if k ∈ insert i p then e k else d k) =
          changeNumber (fun k => if k ∈ p then e k else d k) i (e i) := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [changeNumber]
        · simp [changeNumber, hk]
      have hji : j ≠ i := by
        intro he
        subst j
        exact hj his
      rw [heq, hUpdate _ i his, changeNumber, Function.update_of_ne hji]
      exact ih (fun k hk => hp (Finset.mem_insert_of_mem hk))
  have hReplace : (fun i => if i ∈ s then e i else d i) = e := by
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, he i hi]
  simpa only [hReplace] using (h s (fun _ hi => hi)).symm

/-- A bounded ordinary writer that leaves the pilot occupations intact
and commutes with changing them also commutes with their displacement. -/
theorem ordinaryWriter_commute_pilotShift (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (s : Finset ι) (z : Means ι) (t : ℝ)
    (R : Op x.H) (F : (ι → ℕ) → ι → ℕ)
    (hWrite : ∀ d v, R (D.V d v) = D.V (F d) v)
    (hFixed : ∀ d i, i ∈ s → F d i = d i)
    (hUpdate : ∀ d i, i ∈ s → ∀ k, F (changeNumber d i k) = changeNumber (F d) i k) :
    Commute R (unitaryOp (pilotShiftAt A s z t)) :=
  pilot_gate_local_sum D J hJ s z t R (κ := Unit) (fun _ => F) (fun _ _ => 1)
    (fun d v => by simpa only [Fintype.sum_unique, one_smul] using hWrite d v)
    (fun _ => hFixed) (fun _ => occupationUpdate_local_of_changeNumber s F hUpdate)
    (fun _ _ _ _ => rfl)

theorem ordinaryWriter_commute_datedPilot (D : Ordinary A) (J : Unitary x.H x.H)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (s : Finset ι) (z : Means ι) (t : ℝ)
    (hOff : ∀ i ∉ s, z i t = 0) (R : Op x.H) (F : (ι → ℕ) → ι → ℕ)
    (hWrite : ∀ d v, R (D.V d v) = D.V (F d) v)
    (hFixed : ∀ d i, i ∈ s → F d i = d i)
    (hUpdate : ∀ d i, i ∈ s → ∀ k, F (changeNumber d i k) = changeNumber (F d) i k) :
    Commute R (unitaryOp (x.F.D (datedPilotLabel A z t))) := by
  rw [← pilotShiftAt_eq_dated A s z t hOff]
  exact ordinaryWriter_commute_pilotShift D J hJ s z t R F hWrite hFixed hUpdate

end QG.Scalar.Measurements.Laboratory
