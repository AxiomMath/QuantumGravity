import QG.Scalar.Laboratory.Communication.Offers.StageLayout
import QG.Scalar.Measurements.Survey.Apparatus.StationFrame
import QG.Geometry.Constraints.LabelRotation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! One fixed library of placed profiles for the finite laboratory stages. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns
open QG.Scalar.Laboratory
open QG.Geometry QG.Approximation

namespace QG.Scalar.Measurements.Laboratory.StageTemplates

variable {n : ℕ}

abbrev library := MainWorkingRole.library

private def portUse (k : Fin 3) : Use := ![Use.entry, Use.first, Use.second] k

@[simp] private theorem portUse_index (k : Use) : portUse (StageLayout.portIndex k) = k := by
  cases k <;> rfl

@[simp] private theorem portIndex_use (k : Fin 3) : StageLayout.portIndex (portUse k) = k := by
  fin_cases k <;> rfl

/-- Working modes reuse the template of their physical role. A stage at an
endpoint uses that relay's template, and a local direct origin uses its port. -/
def railRole (r : StageRail n) (t b : Bool) : MainWorkingRole n :=
  match r with
  | .inl (.inl i) => .relay i t b
  | .inl (.inr _) => .source t b
  | .inr (_, k) => .port (portUse k) t b

/-- Each installation label belongs to one physical cell. -/
def addressCenter : StageAddress n → StageCenter n
  | .inl (.inl p, _, _) => p
  | .inl (.inr (sender, _), _, _) => .inl (StageLayout.readRelay sender)
  | .inr (.inl (sender, _, _, _)) => .inl (StageLayout.readRelay sender)
  | .inr (.inr (p, _, _)) => p

def templateIndex : StageAddress n → Fin library.count
  | .inl (r, t, b) => (Fintype.equivFin MainWorkingRole.Slot (railRole r t b).slot).natAdd 34
  | .inr (.inl (_, k, b, i)) =>
    (Fintype.equivFin MainWorkingRole.Slot (MainWorkingRole.write (n := n) k b i).slot).natAdd 34
  | .inr (.inr (_, k, j)) => (triplePatternLibrary.pilot k j).castAdd _

def template (a : StageAddress n) : Slice := library.pattern (templateIndex a)

@[simp] theorem template_rail (r : StageRail n) (t b : Bool) :
    template (.inl (r, t, b)) = (railRole r t b).template :=
  (MainWorkingRole.template_mem (railRole r t b)).symm

@[simp] theorem template_writer (sender : Bool) (k b : Bool) (i : Fin 4) :
    template (.inr (.inl (sender, k, b, i)) : StageAddress n) =
      (MainWorkingRole.write (n := n) k b i).template :=
  (MainWorkingRole.template_mem (MainWorkingRole.write (n := n) k b i)).symm

@[simp] theorem template_pilot (p : StageCenter n) (k : Fin 3) (j : Fin 10) :
    template (.inr (.inr (p, k, j))) = triplePatternLibrary.pattern (triplePatternLibrary.pilot k j) :=
  workingRailLibrary_old _ _

theorem template_unit (a : StageAddress n) : flat (template a) (template a) = 1 :=
  library.unit _

theorem template_support (a : StageAddress n) : SliceSupport (template a) (Metric.ball 0 0.4) :=
  library.compact _

private def cellSimilarity (p : Space3) (d : ℝ) (hd : 0 < d) : SpatialSimilarity :=
  ⟨LinearIsometryEquiv.refl ℝ Space3, d, hd, -(d⁻¹ • p)⟩

private theorem cellSimilarity_point (p x : Space3) {d : ℝ} (hd : 0 < d) :
    (cellSimilarity p d hd).point x = d⁻¹ • (x - p) := by
  change d⁻¹ • x + -(d⁻¹ • p) = _
  rw [smul_sub, sub_eq_add_neg]

private theorem cellSimilarity_R (p : Space3) {d : ℝ} (hd : 0 < d) :
    (cellSimilarity p d hd).R = 1 := by
  ext i j
  simp [cellSimilarity, SpatialSimilarity.R, axis, Matrix.one_apply]

/-- A realized Schwartz Cauchy slice, with the TT constraints preserved by the
spatial similarity and the Lebesgue normalization restored by its prefactor. -/
def place (p : Space3) (d : ℝ) (hd : 0 < d) (f : Slice) : Slice :=
  d ^ (-3 / 2 : ℝ) • ((cellSimilarity p d hd).act (f, 0)).1

theorem place_dilated (p : Space3) (d : ℝ) (hd : 0 < d) (f : Slice) :
    Dilated (place p d hd f) f p d := by
  refine ⟨hd, fun x => ⟨?_, fun i j => ?_⟩⟩
  · have h := congrArg (fun u : Fields => u.phi x) ((cellSimilarity p d hd).fields_act (f, 0))
    change (((cellSimilarity p d hd).act (f, 0)).1.2) x = f.2 ((cellSimilarity p d hd).point x) at h
    simp [place, h, cellSimilarity_point]
  · have h := congrArg (fun u : Fields => u.q i j x) ((cellSimilarity p d hd).fields_act (f, 0))
    simp only [SpatialSimilarity.data, SpatialSimilarity.mat,
      cellSimilarity_R, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, fields,
      Matrix.of_apply, cellSimilarity_point] at h
    change d ^ (-3 / 2 : ℝ) * (((cellSimilarity p d hd).act (f, 0)).1.1).val i j x = _
    rw [h]

def shapes (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n) (k : StageIndex n) : Slice :=
  let a := (stageIndex n).symm k
  place (StageLayout.center c S (addressCenter a)) (c.length * cell S n) hd (template a)

theorem shapes_dilated (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n) (a : StageAddress n) :
    Dilated (shapes c S hd (stageIndex n a)) (template a)
      (StageLayout.center c S (addressCenter a)) (c.length * cell S n) := by
  simpa only [shapes, Equiv.symm_apply_apply] using place_dilated _ _ hd (template a)

theorem shapes_support (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n) (a : StageAddress n) :
    SliceSupport (shapes c S hd (stageIndex n a))
      (Metric.ball (StageLayout.center c S (addressCenter a)) (0.4 * (c.length * cell S n))) := by
  simpa [mul_comm (c.length * cell S n)] using dilated_sliceSupport (shapes_dilated c S hd a) (template_support a)

theorem pilot_dilated (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n)
    (p : StageCenter n) (a : Fin 3) (j : Fin 10) :
    Dilated (shapes c S hd (StageLayout.pilot p a j))
      (triplePatternLibrary.pattern (triplePatternLibrary.pilot a j))
      (StageLayout.center c S p) (c.length * cell S n) := by
  have h := shapes_dilated c S hd (.inr (.inr (p, a, j)))
  rw [template_pilot] at h
  exact h

theorem main_pilot_dilated (hn : 4 ≤ n) (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n)
    (s : Program) (v : MainPilotSite n) (j : Fin 10) :
    Dilated (shapes c S hd (StageLayout.mainAddress s (v, j)))
      (triplePatternLibrary.pattern (triplePilotIndex (tripleMainPilotPreset v) j))
      (v.center c s S) (c.length * cell S n) := by
  rw [← StageLayout.center_main (by omega : 0 < n)]
  exact pilot_dilated c S hd _ _ _

theorem trial_entrance_dilated (hn : 4 ≤ n) (c : Constants) (S : ℝ)
    (hd : 0 < c.length * cell S n) (z : QG.Canonical.Timing.Check) (direct : Bool)
    (hAlt : z.alternative direct) (j : Fin 10) :
    Dilated (shapes c S hd (StageLayout.trialAddress hn z (some direct, j)))
      (dualPatternLibrary.pattern (dualPilotIndex 0 j))
      (c.length • z.centre S n direct) (c.length * cell S n) := by
  rw [← StageLayout.center_trialEntrance hn c S z direct hAlt, ← triplePatternLibrary_pilotOld]
  exact pilot_dilated c S hd _ _ _

theorem trial_terminal_dilated (hn : 4 ≤ n) (c : Constants) (S : ℝ)
    (hd : 0 < c.length * cell S n) (z : QG.Canonical.Timing.Check) (j : Fin 10) :
    Dilated (shapes c S hd (StageLayout.trialAddress hn z (none, j)))
      (dualPatternLibrary.pattern (dualPilotIndex 1 j))
      (c.length • z.centre S n true) (c.length * cell S n) := by
  rw [← StageLayout.center_trialTerminal hn c S z, ← triplePatternLibrary_pilotOld]
  exact pilot_dilated c S hd _ _ _

open private rigidMatrix rigidMatrix_skew velocity velocityMultiply velocityMultiply_apply
  testD_velocityMultiply rotationTest transportTest rateTest from QG.Scalar.Laboratory.Controls.RigidPatterns
open private RigidStencil.rows_mem RigidStencil.rateSpace RigidStencil.rates from QG.Scalar.Laboratory.Controls.RigidPatterns

private theorem testD_integral (g : Test) (l : Axis) : (∫ x, testD l g x) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space3)) (v := axis l) (f := fun _ : Space3 => (1 : ℝ)) (g := g)
    (by simp) (by simp only [one_mul]; exact (testD l g).integrable)
    (by simpa only [one_mul] using g.integrable)
    (fun _ _ => differentiableAt_const _) (fun p _ => g.differentiable p)
  simpa [testD_apply, partialD] using h

private theorem transport_square_integral (f : Test) (a : Rigid) (l : Axis) :
    (∫ x, f x * velocityMultiply a l (testD l f) x) = 0 := by
  have hd : rigidMatrix a l l = 0 := by linarith [rigidMatrix_skew a l l]
  let g := velocityMultiply a l (multiplyTest f f)
  have hg (x : Space3) : testD l g x = 2 * (f x * velocityMultiply a l (testD l f) x) := by
    simp only [g, testD_velocityMultiply, hd, zero_smul, zero_add, velocityMultiply_apply]
    have hTest : (multiplyTest f f : Space3 → ℝ) = fun x => f x * f x := rfl
    rw [testD_apply, hTest, partialD_mul (f.differentiable x) (f.differentiable x), ← testD_apply]
    ring
  have h := testD_integral g l
  simp_rw [hg] at h
  rw [integral_const_mul] at h
  linarith

private theorem rotation_square_zero (q : TT) (a : Rigid) (j : Axis) (x : Space3) :
    (∑ i, q.val i j x * rotationTest q a i j x) = 0 := by
  simp only [rotationTest, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  let term := fun i l => q.val i j x * (rigidMatrix a i l * q.val l j x)
  change (∑ i, ∑ l, term i l) = 0
  have h : (∑ i, ∑ l, term i l) = -(∑ i, ∑ l, term i l) := by
    calc
      _ = ∑ i, ∑ l, term l i := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l _
        dsimp [term]
        rw [rigidMatrix_skew a l i]
        ring
  linarith

private theorem transport_integrable (q : TT) (a : Rigid) (i j : Axis) :
    Integrable (fun x => q.val i j x * transportTest q a i j x) :=
  (multiplyTest (q.val i j) (transportTest q a i j)).integrable

private theorem rigidRate_orthogonal (q : TT) (a : Rigid) :
    flat (q, 0) (rigidRateTensor q a, 0) = 0 := by
  have hRotate (x : Space3) :
      (∑ i, ∑ j, q.val i j x * (rotationTest q a i j x + rotationTest q a j i x)) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have h₁ : (∑ i, ∑ j, q.val i j x * rotationTest q a i j x) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun j _ => rotation_square_zero q a j x)
    have h₂ : (∑ i, ∑ j, q.val i j x * rotationTest q a j i x) = 0 := by
      exact Finset.sum_eq_zero (fun i _ => by
        simpa only [(tt_spec q).1 i] using rotation_square_zero q a i x)
    rw [h₁, h₂, add_zero]
  have hPoint (x : Space3) :
      (∑ i, ∑ j, q.val i j x * (rigidRateTensor q a).val i j x) =
        -(∑ i, ∑ j, q.val i j x * transportTest q a i j x) := by
    simp only [rigidRateTensor, rateTest, sub_apply, add_apply, mul_sub, Finset.sum_sub_distrib,
      hRotate, zero_sub]
  simp only [flat, FunLike.coe_zero, Pi.zero_apply, zero_mul, zero_add, hPoint, integral_neg]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => transport_integrable q a i j))]
  have h (i j : Axis) : (∫ x, q.val i j x * transportTest q a i j x) = 0 := by
    simp only [transportTest, sum_apply, Finset.mul_sum]
    have hi (l : Axis) : Integrable (fun x => q.val i j x * velocityMultiply a l (testD l (q.val i j)) x) :=
      (multiplyTest (q.val i j) (velocityMultiply a l (testD l (q.val i j)))).integrable
    rw [integral_finsetSum _ (fun l _ => hi l)]
    exact Finset.sum_eq_zero (fun l _ => transport_square_integral (q.val i j) a l)
  simp only [integral_finsetSum _ (fun j _ => transport_integrable q a _ j), h,
    Finset.sum_const_zero, neg_zero]

/-- The rigid derivative rows lie in the span of infinitesimal norm-preserving
motions, so all six clear the fiducial in the Lebesgue Gram. -/
theorem fiducial_row_orthogonal (S : RigidStencil) (a : Rigid) :
    flat (S.fiducial, 0) (S.rows a, 0) = 0 := by
  have aux (q : TT) (h : q ∈ Submodule.span ℝ (Set.range (RigidStencil.rates S))) :
      flat (S.fiducial, 0) (q, 0) = 0 := by
    induction h using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨a, rfl⟩ := hq
      exact rigidRate_orthogonal S.fiducial a
    | zero => simp [flat]
    | add x y _ _ hx hy =>
      have hxy : ((x + y, 0) : Slice) = (x, 0) + (y, 0) := by simp
      rw [hxy, flat_eq_inner, map_add, inner_add_right, ← flat_eq_inner, ← flat_eq_inner, hx, hy, add_zero]
    | smul t q _ h =>
      have ht : ((t • q, 0) : Slice) = t • (q, 0) := by simp
      rw [ht, flat_eq_inner, map_smul, real_inner_smul_right, ← flat_eq_inner, h, mul_zero]
  exact aux _ (RigidStencil.rows_mem S a)

open private flat_eq_zero_of_disjoint from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private workingRail_pairwise workingRail_support workingRail_in_pocket pocket_clears_head
  from QG.Scalar.Laboratory.Controls.MainWorkingRails

private abbrev pilotTemplate (i : Fin 3) (j : Fin 10) :=
  triplePatternLibrary.pattern (triplePatternLibrary.pilot i j)

private def pilotHead (i : Fin 3) (j : Fin 10) : PilotHead triplePatternLibrary :=
  (i, if hj : j.val < 7 then ⟨0, Or.inl rfl⟩ else ⟨j, Or.inr (by omega)⟩)

private theorem derivative_index {j : Fin 10} (h0 : j ≠ 0) (hj : j.val < 7) :
    ∃ a : Rigid, j = ⟨a.val + 1, by omega⟩ := by
  have hPos : 0 < j.val := by
    by_contra! h
    exact h0 (Fin.ext (by omega))
  refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
  change j.val = j.val - 1 + 1
  omega

private theorem pilotTemplate_support (i : Fin 3) (j : Fin 10) :
    SliceSupport (pilotTemplate i j) (Metric.ball (tripleHeadCenter (pilotHead i j))
      (tripleHeadRadius (pilotHead i j))) := by
  by_cases hj : j.val < 7
  · by_cases h0 : j = 0
    · subst j
      exact (tripleHeadBall (i, ⟨0, Or.inl rfl⟩)).2.2
    · obtain ⟨a, ha⟩ := derivative_index h0 hj
      simp only [pilotHead, dite_eq_left hj]
      rw [ha, pilotTemplate, triplePatternLibrary_pilotRow]
      apply RigidStencil.rows_support
      rw [← triplePatternLibrary_pilotFiducial]
      exact (tripleHeadBall (i, ⟨0, Or.inl rfl⟩)).2.2
  · simpa only [pilotHead, dite_eq_right hj] using (tripleHeadBall (pilotHead i j)).2.2

private theorem flat_symmetry (f g : Slice) : flat f g = flat g f := by
  rw [flat_eq_inner, flat_eq_inner, real_inner_comm]

private theorem pilot_core_orthogonal (i : Fin 3) {j k : Fin 10} (hj : j.val < 7)
    (hk : k.val < 7) (h : j ≠ k) : flat (pilotTemplate i j) (pilotTemplate i k) = 0 := by
  by_cases hj0 : j = 0
  · subst j
    obtain ⟨b, hb⟩ := derivative_index (Ne.symm h) hk
    rw [hb, pilotTemplate, pilotTemplate, triplePatternLibrary_pilotFiducial, triplePatternLibrary_pilotRow]
    exact fiducial_row_orthogonal (triplePilotStencil i) b
  · obtain ⟨a, ha⟩ := derivative_index hj0 hj
    by_cases hk0 : k = 0
    · subst k
      rw [ha, pilotTemplate, pilotTemplate, triplePatternLibrary_pilotRow,
        triplePatternLibrary_pilotFiducial, flat_symmetry]
      exact fiducial_row_orthogonal (triplePilotStencil i) a
    · obtain ⟨b, hb⟩ := derivative_index hk0 hk
      have hab : a ≠ b := fun he => h (ha.trans (Fin.ext (congrArg (fun a : Rigid => a.val + 1) he) |>.trans hb.symm))
      rw [ha, hb, pilotTemplate, pilotTemplate, triplePatternLibrary_pilotRow, triplePatternLibrary_pilotRow,
        RigidStencil.rows_orthonormal, ite_eq_right hab]

private theorem pilotTemplate_orthogonal {i l : Fin 3} {j k : Fin 10} (h : (i, j) ≠ (l, k)) :
    flat (pilotTemplate i j) (pilotTemplate l k) = 0 := by
  by_cases hp : pilotHead i j = pilotHead l k
  · have hi : i = l := congrArg Prod.fst hp
    subst l
    have hjk : j ≠ k := fun he => h (Prod.ext rfl he)
    have he := congrArg (fun a : PilotHead triplePatternLibrary => a.2.val) hp
    change (if hj : j.val < 7 then (⟨0, _⟩ : {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) else ⟨j, _⟩).val =
      (if hk : k.val < 7 then (⟨0, _⟩ : {j : Fin 10 // j = 0 ∨ 7 ≤ j.val}) else ⟨k, _⟩).val at he
    by_cases hj : j.val < 7 <;> by_cases hk : k.val < 7
    · exact pilot_core_orthogonal i hj hk hjk
    · simp only [dite_eq_left hj, dite_eq_right hk] at he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    · simp only [dite_eq_right hj, dite_eq_left hk] at he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    · exact (hjk (by simpa only [dite_eq_right hj, dite_eq_right hk] using he)).elim
  · exact flat_eq_zero_of_disjoint (pilotTemplate_support i j) (pilotTemplate_support l k)
      (tripleHeadBalls_pairwise hp)

private abbrev workingNumber (r : MainWorkingRole n) : Fin (Fintype.card MainWorkingRole.Slot) :=
  Fintype.equivFin MainWorkingRole.Slot r.slot

open private MainWorkingRole.kind from QG.Scalar.Laboratory.Controls.MainWorkingRoles

private theorem workingTemplatePairwise {r q : MainWorkingRole n} (h : r.slot ≠ q.slot) :
    flat r.template q.template = 0 :=
  flat_eq_zero_of_disjoint (workingRail_support _ _ (workingNumber r)) (workingRail_support _ _ (workingNumber q))
    (workingRail_pairwise (fun he => h ((Fintype.equivFin MainWorkingRole.Slot).injective he)))

private theorem workingTemplate_clear_pilot (r : MainWorkingRole n) (i : Fin 3) (j : Fin 10) :
    flat r.template (pilotTemplate i j) = 0 :=
  flat_eq_zero_of_disjoint (workingRail_support _ _ (workingNumber r)) (pilotTemplate_support i j)
    ((pocket_clears_head (pilotHead i j)).mono_left (workingRail_in_pocket (workingNumber r)))

private theorem readRelay_injective (hn : 4 ≤ n) :
    Function.Injective (StageLayout.readRelay (n := n)) := by
  intro b d h
  have he := congrArg Fin.val h
  cases b <;> cases d <;> simp [StageLayout.readRelay] at he ⊢ <;> omega

private def railCenter : StageRail n → StageCenter n
  | .inl p => p
  | .inr (sender, _) => .inl (StageLayout.readRelay sender)

open private MainWorkingRole.portCode from QG.Scalar.Laboratory.Controls.MainWorkingRoles

private def railTag : StageRail n → Fin 6
  | .inl (.inl _) => 1
  | .inl (.inr _) => 0
  | .inr (_, k) => ⟨k.val + 3, by omega⟩

private theorem railRole_slot (r : StageRail n) (t b : Bool) :
    (railRole r t b).slot = .inl (railTag r, t, b) := by
  rcases r with (i | s) | ⟨s, k⟩
  · rfl
  · rfl
  · fin_cases k <;> rfl

private theorem railCenter_tag_injective (hn : 4 ≤ n) {r q : StageRail n}
    (hc : railCenter r = railCenter q) (hs : railTag r = railTag q) : r = q := by
  have ht := congrArg Fin.val hs
  rcases r with (i | b) | ⟨b, k⟩ <;> rcases q with (j | d) | ⟨d, l⟩
  · exact congrArg Sum.inl hc
  · cases hc
  · change 1 = l.val + 3 at ht
    omega
  · cases hc
  · exact congrArg Sum.inl hc
  · change 0 = l.val + 3 at ht
    omega
  · change k.val + 3 = 1 at ht
    omega
  · change k.val + 3 = 0 at ht
    omega
  · have hb := readRelay_injective hn (Sum.inl.inj hc)
    have hk : k = l := Fin.ext (Nat.add_right_cancel ht)
    exact congrArg Sum.inr (Prod.ext hb hk)

private theorem railCenter_eq_addressCenter (r : StageRail n) (t b : Bool) :
    railCenter r = addressCenter (.inl (r, t, b)) := by cases r <;> rfl

private theorem workingAddress_eq (hn : 4 ≤ n) {r q : StageRail n} {t b u d : Bool}
    (hc : addressCenter (.inl (r, t, b)) = addressCenter (.inl (q, u, d)))
    (hs : (railRole r t b).slot = (railRole q u d).slot) : (r, t, b) = (q, u, d) := by
  simp only [← railCenter_eq_addressCenter] at hc
  simp only [railRole_slot, Sum.inl.injEq] at hs
  exact Prod.ext (railCenter_tag_injective hn hc (congrArg Prod.fst hs))
    (congrArg (fun a : Fin 6 × Bool × Bool => a.2) hs)

/-- Distinct installed labels within one cell use orthogonal unit profiles.
The six derivative rows share their fiducial's support and retain its rigid
pose patch, while their Gram entries vanish by the infinitesimal motion law. -/
theorem template_orthogonal (hn : 4 ≤ n) {a b : StageAddress n}
    (hc : addressCenter a = addressCenter b) (h : a ≠ b) : flat (template a) (template b) = 0 := by
  rcases a with ⟨r, t, v⟩ | (⟨s, w, t, i⟩ | ⟨p, i, j⟩) <;>
    rcases b with ⟨q, u, d⟩ | (⟨s', w', t', i'⟩ | ⟨p', i', j'⟩) <;>
    simp only [template_rail, template_writer, template_pilot]
  · exact workingTemplatePairwise (fun he => h (congrArg Sum.inl (workingAddress_eq hn hc he)))
  · apply workingTemplatePairwise
    rw [railRole_slot]
    intro he
    cases he
  · exact workingTemplate_clear_pilot _ _ _
  · rw [flat_symmetry]
    apply workingTemplatePairwise
    rw [railRole_slot]
    intro he
    cases he
  · apply workingTemplatePairwise
    intro he
    have hs := readRelay_injective hn (Sum.inl.inj hc)
    have ht := Sum.inr.inj he
    exact h (congrArg (Sum.inr ∘ Sum.inl) (Prod.ext hs ht))
  · exact workingTemplate_clear_pilot _ _ _
  · rw [flat_symmetry]
    exact workingTemplate_clear_pilot _ _ _
  · rw [flat_symmetry]
    exact workingTemplate_clear_pilot _ _ _
  · exact pilotTemplate_orthogonal (fun he => h (congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hc he)))

/-- The full physical family is orthonormal in the Lebesgue Cauchy pairing,
including all slots shared between the main and supplementary settings. -/
theorem shapes_orthonormal (hn : 4 ≤ n) (c : Constants) (S : ℝ) (hd : 0 < c.length * cell S n)
    (k l : StageIndex n) : flat (shapes c S hd k) (shapes c S hd l) = if k = l then 1 else 0 := by
  obtain ⟨a, rfl⟩ := (stageIndex n).surjective k
  obtain ⟨b, rfl⟩ := (stageIndex n).surjective l
  by_cases he : a = b
  · subst b
    rw [ite_eq_left rfl, flat_of_dilated (shapes_dilated c S hd a) (shapes_dilated c S hd a), template_unit]
  · rw [ite_eq_right (fun h => he ((stageIndex n).injective h))]
    by_cases hc : addressCenter a = addressCenter b
    · have hb := shapes_dilated c S hd b
      rw [← hc] at hb
      rw [flat_of_dilated (shapes_dilated c S hd a) hb, template_orthogonal hn hc he]
    · have hgap := StageLayout.center_separated hn c S hd hc
      exact flat_eq_zero_of_disjoint (shapes_support c S hd a) (shapes_support c S hd b)
        (Metric.ball_disjoint_ball (by linarith))

end QG.Scalar.Measurements.Laboratory.StageTemplates
