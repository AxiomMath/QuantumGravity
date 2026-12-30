import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPulse
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperGraph

/-! High assigned heads and the ordinary graph of the installed binding.
Cutting an assigned head by a kinetic event retains its physical shape.
Only these heads require the placement and regularization identities. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges
open QG.Canonical.MovingProduct (Product)
open scoped Topology

namespace QG.Scalar.Binding.BindingUpper

open BindingInstallation (normalized_energy_event)
open BindingVacancyBanks (assignedVacancy)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private head_source unitaryOp_mul_fixed from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {j : ℕ}
  {G : FixedCompression.Inputs p x j}
  {packets : Packets x} {collision : CollisionData}

/-- Kinetic cuts preserve every part of a physical vacancy read, including
the original scalar spin, shapes and number restrictions. -/
theorem reads_cut {I S : Set ℝ} (V : Vacancy x I) (hS : MeasurableSet S)
    {v : x.H.E} (hv : V.reads v) :
    V.reads ((normalizedOrdinaryKinetic x).P S v) := by
  let D := (fun e : ℝ => e / c.mass) ⁻¹' S
  have hD : MeasurableSet D := (measurable_id.div_const c.mass) hS
  rw [normalized_energy_event, x.F.totalEnergy D hD]
  have hpatch {n : ℕ} (P : Patch n) (hp : P.wave x I v) :
      P.wave x I (x.F.charge.P (Prod.fst ⁻¹' D) v) := by
    filter_upwards [x.F.particles (Prod.fst ⁻¹' D) (measurable_fst hD) n v, hp]
      with k hk h σ hn
    apply h σ
    intro hz
    exact hn (by rw [hk]; split <;> first | exact hz | rfl)
  refine ⟨?_, hpatch _ hv.2.1, hpatch _ hv.2.2⟩
  intro n h5 h6
  filter_upwards [x.F.particles (Prod.fst ⁻¹' D) (measurable_fst hD) n v, hv.1 n h5 h6]
    with k hk hz
  simp only [hk, hz, Pi.zero_apply, ite_self]

variable (R : Canonical.RadialProduct.Data packets collision f)

private def upper : Unitary x.H x.H :=
  R.upper.frame.swap.trans (R.upper.insert.run 1)

/-- Both lower operators, both cancelling flows, and the fitted map
drop out on every sufficiently high five/six vacancy. -/
theorem radial :
    ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy x (stripWindow i)) (v : x.H.E), V.reads v →
      f.radial v = R.upper.insert.run 1 (R.upper.frame.swap v) := by
  obtain ⟨l, hl⟩ := exists_nat_ge R.M.B
  filter_upwards [eventually_ge_atTop l, bindingPulse_eventually_fixes_vacancies R.pulse,
    bindingFitted_eventually_fixes_vacancy R.upper.fit] with i hi hp hf V v hv
  have hcut : x.F.energy.P (Ioo 0 (c.mass * R.M.B))ᶜ v = v := by
    apply PhysicalBindingShiftGraph.vacancy_fixes_energy V measurableSet_Ioo.compl _ hv
    intro d hd hu
    have hb : R.M.B ≤ d := hl.trans ((Nat.cast_le.mpr hi).trans hd.1)
    exact hu.2.not_ge (mul_le_mul_of_nonneg_left hb mass_pos.le)
  have hlow := R.lowOutside v
  dsimp only at hlow
  rw [hcut] at hlow
  rw [R.product, hp V v hv, (hf V v hv).2]
  change R.upper.insert.run 1
    (R.upper.frame.swap (R.low.insert.run 1 (R.low.shift.run 1 v))) = _
  rw [hlow.1, hlow.2]

private theorem upper_cell (a : ℕ) (v : x.H.E) :
    let P := (normalizedOrdinaryKinetic x).P (R.M.cell a)
    P (upper R (P v)) = upper R (P v) := by
  let A := normalizedOrdinaryKinetic x
  let P := A.P (R.M.cell a)
  have hP : P = Canonical.RadialDelay.cellProjection x R.M a :=
    normalized_energy_event _
  have hcell : Commute (unitaryOp (upper R)) P := by
    rw [hP]
    exact (R.upper.cells a).mul_left (R.upper.frame.cells a).2.2.2
  have hidem : P * P = P := by
    unfold P
    rw [← A.inter (R.M.cell a) (R.M.cell a) measurableSet_Ico measurableSet_Ico, inter_self]
  change (P * unitaryOp (upper R) * P) v = (unitaryOp (upper R) * P) v
  rw [← hcell.eq, mul_assoc, hidem]

private theorem low_zero {i : ℕ} {m : ℝ} (hi : i < ⌊m / 2⌋₊)
    (V : Vacancy x (stripWindow i)) {v : x.H.E} (hv : V.reads v) :
    (normalizedOrdinaryKinetic x).P (BindingMesh.bandHull (m / 2) (2 * m)) v = 0 := by
  let A := normalizedOrdinaryKinetic x
  let I := BindingMesh.bandHull (m / 2) (2 * m)
  have hstrip : A.P (stripWindow i) v = v := by
    unfold A
    rw [normalized_energy_event]
    exact PhysicalBindingShiftGraph.vacancy_fixes_energy V
      ((measurable_id.div_const c.mass) measurableSet_Ico)
      (fun d hd => by simpa only [stripWindow, mem_preimage, id_eq, mul_div_cancel_left₀ _ (mass_pos (c := c)).ne'] using hd) hv
  have hdisj : I ∩ stripWindow i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hl : (i : ℝ) + 1 ≤ (⌊m / 2⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    exact he.2.2.not_ge (hl.trans he.1.1)
  change A.P I v = 0
  calc
    _ = (A.P I * A.P (stripWindow i)) v := congrArg (A.P I) hstrip.symm
    _ = 0 := by
      rw [← A.inter I (stripWindow i) measurableSet_Ico measurableSet_Ico, hdisj]
      exact (lawZero A MeasurableSet.empty v).mp measure_empty

variable (A : BindingChainAssembly.Inputs G)

private theorem fixed_head_sum (hf : f.binding = BindingChainAssembly.unitary A)
    (v : x.H.E) (hv : G.fixed v = v) :
    HasSum (fun z => A.assigned.level 0 z (f.binding v)) (f.binding v) := by
  have hhead : f.binding v = A.head v := by
    rw [hf, ← unitaryOp_mul_fixed A]
    change _ = BindingChainAssembly.unitary A (G.fixed v)
    rw [hv]
  rw [hhead]
  have hs := BindingChainAssembly.assigned_head_sum A (A.head v)
  change HasSum _ (A.head ((A.head.adjoint * A.head) v)) at hs
  rwa [head_source A, hv] at hs

include R in
/-- Placement and regularization need only fix the actual assigned
shape patches, on level zero. No condition is imposed on other
five/six-particle outputs of the placement. -/
theorem ordinaryDefect (hf : f.binding = BindingChainAssembly.unitary A)
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x i row 0).reads v → f.placement v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x i row 0).reads v → f.regular v = v) :
    BindingTrueGraph.OrdinaryDefect x G.fixed (FixedCompression.spectrum G)
      (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.radial) := by
  let T := (f.placement.trans f.regular).trans f.radial
  let E := normalizedOrdinaryKinetic x
  obtain ⟨i₀, hhigh⟩ := eventually_atTop.mp (hPlace.and (hReg.and (radial R)))
  intro N _
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [comparison R.M E T, rapid N, eventually_ge_atTop (2 * (i₀ : ℝ))]
    with m hcomp hrapid hm
  intro v z hv _ hband hz
  let w := f.binding v
  let Q := E.P (BindingMesh.bandHull (m / 2) (2 * m))
  have hQ : Q w = w := hband
  have hfloor : i₀ ≤ ⌊m / 2⌋₊ := Nat.le_floor (by linarith)
  have hsum := (fixed_head_sum A hf v hv).mapL Q
  rw [hQ] at hsum
  have hcell (a : ℕ) : E.P (R.M.cell a) (T (E.P (R.M.cell a) w)) = T (E.P (R.M.cell a) w) := by
    let P := E.P (R.M.cell a)
    have he : T (P w) = upper R (P w) := by
      have hs := hsum.mapL P
      apply (hs.mapL (unitaryOp T)).unique
      apply (hs.mapL (unitaryOp (upper R))).congr_fun
      rintro ⟨row, i⟩
      let u := A.assigned.level 0 (row, i) w
      let V := assignedVacancy x i row 0
      have hu : V.reads u := assigned_read A row i 0 w
      change T (P (Q u)) = upper R (P (Q u))
      by_cases hi : i₀ ≤ i
      · obtain ⟨hp, hr, hd⟩ := hhigh i hi
        have h : V.reads (P (Q u)) := reads_cut V (S := R.M.cell a) measurableSet_Ico
          (reads_cut V (S := BindingMesh.bandHull (m / 2) (2 * m)) measurableSet_Ico hu)
        change f.radial (f.regular (f.placement (P (Q u)))) = _
        rw [hp row _ h, hr row _ h, hd V _ h]
        rfl
      · have hzero : Q u = 0 := low_zero ((lt_of_not_ge hi).trans_le hfloor) V hu
        rw [hzero, map_zero, map_zero, map_zero]
    change P (T (P w)) = T (P w)
    rw [he]
    exact upper_cell R a w
  obtain ⟨y, hy, hle⟩ := hcomp w z hQ hcell hz
  refine ⟨y, hy, hle.trans ?_⟩
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right hrapid (norm_nonneg _)

end QG.Scalar.Binding.BindingUpper

namespace QG.Scalar.Binding.BindingReserveInputs.Data

open BindingVacancyBanks (assignedVacancy)

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {j : ℕ} {C τ : ℝ}
  {packets : Packets x} {collision : CollisionData}
  (D : Data x p j C τ) (R : Canonical.RadialProduct.Data packets collision f)
  (hBind : f.binding = D.binding D.physicalSymmetries)
  (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
    (assignedVacancy x i row 0).reads v → f.placement v = v)
  (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
    (assignedVacancy x i row 0).reads v → f.regular v = v)

include R hBind hPlace hReg in
/-- The ordinary defect needed by the registered physical heads. -/
theorem ordinaryDefect :
    BindingTrueGraph.OrdinaryDefect x D.fixed.fixed (FixedCompression.spectrum D.fixed)
      (unitaryOp f.binding) ((f.placement.trans f.regular).trans f.radial) :=
  BindingUpper.ordinaryDefect R (BindingPhysicalChains.inputs D.fixed D.physicalSymmetries
    D.headApart) hBind hPlace hReg

include R hBind hPlace hReg in
/-- The same physical binding and the same reserve yield the true
fixed-price graph after installation of the common maps. -/
theorem rapidFixed (hA : Assigned x f)
    (hUnmoved : ∀ v, f.occupied (D.fixed.fixed v) = D.fixed.fixed v ∧
      f.finalMap (D.fixed.fixed v) = f.stopped (D.fixed.fixed v)) :
    RapidFixedPriceGraph x D.fixed.fixed (FixedCompression.spectrum D.fixed) :=
  D.rapid_of_ordinary D.physicalSymmetries hBind hA.2.1 hA.1 hUnmoved
    (D.ordinaryDefect R hBind hPlace hReg)

/-- A single assignment with the selected physical binding and all
moving digits, using the actual radial data for its narrow estimate. -/
def installWithRadial (hA : Assigned x f)
    (hUnmoved : ∀ v, f.occupied (D.fixed.fixed v) = D.fixed.fixed v ∧
      f.finalMap (D.fixed.fixed v) = f.stopped (D.fixed.fixed v))
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048)) :
    let A := BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart
    let K := BindingChainAssembly.completion A hBind hUnmoved
      (D.rapidFixed R hBind hPlace hReg hA hUnmoved)
    let M := FixedCompression.assignment D.fixed K
    Binding M × Product M :=
  D.installed D.physicalSymmetries hBind hUnmoved
    (D.rapidFixed R hBind hPlace hReg hA hUnmoved) hC hτ

end QG.Scalar.Binding.BindingReserveInputs.Data
