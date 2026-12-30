import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCoarea
import QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates
import QG.Scalar.Scattering.Collision.Angular.AngularOperator
import QG.Scalar.Scattering.Collision.Angular.MixedChartPackets

/-! The marked 2→3 kernel in the scalar-first pair and unit-rest triple coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The outgoing unit-rest shape and the three spin slots. -/
abbrev MarkedRestIndex := RestShapes 1 × Spins 3

/-- The outgoing measure is the exact unit-rest measure and counting measure
on the spin slots. The physical triple measure supplies a separate mass
squared when converting back to a fixed laboratory total. -/
def markedRestPhase : Measure MarkedRestIndex :=
  (restShapeVolume 1).prod Measure.count

instance : IsFiniteMeasure markedRestPhase := by
  unfold markedRestPhase
  infer_instance

/-- The exact added zero-spectator 2→3 matrix entry, in the chart of the
mixed input and the unit-rest chart of the output. -/
def markedRestKernel (A : CollisionData) (c : Constants) (P : Four)
    (u : AngularIndex) (v : MarkedRestIndex) : ℂ :=
  marked A c true (boostedRestPair P u.1) (restShellAt (P, v.1)) ![sc, Sum.inl u.2] v.2 -
    marked A c false (boostedRestPair P u.1) (restShellAt (P, v.1)) ![sc, Sum.inl u.2] v.2

/-- The original marked entry vanishes on the scalar-first mixed input. -/
theorem marked_false_scalarFirst_eq_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Hel) (j : Spins 3) :
    marked A c false p q ![sc, Sum.inl i] j = 0 := by
  have hi : ¬ allScalar ![sc, Sum.inl i] := by
    intro h
    have h₁ := h 1
    simp [sc] at h₁
  unfold marked
  apply Finset.sum_eq_zero
  intro a _
  rcases j a with _ | _
  · simp [hi]
  · rfl

theorem markedRestKernel_eq_full (A : CollisionData) (c : Constants) (P : Four)
    (u : AngularIndex) (v : MarkedRestIndex) :
    markedRestKernel A c P u v =
      marked A c true (boostedRestPair P u.1) (restShellAt (P, v.1)) ![sc, Sum.inl u.2] v.2 := by
  simp only [markedRestKernel, marked_false_scalarFirst_eq_zero, sub_zero]

theorem measurable_markedRestKernel (A : CollisionData) (c : Constants) :
    Measurable (fun z : Four × (AngularIndex × MarkedRestIndex) =>
      markedRestKernel A c z.1 z.2.1 z.2.2) := by
  let e (z : Four × (AngularIndex × MarkedRestIndex)) :
      (Shell 2 × Shell 3) × (Hel × Spins 3) :=
    ((boostedRestPair z.1 z.2.1.1, restShellAt (z.1, z.2.2.1)), (z.2.1.2, z.2.2.2))
  have he : Measurable e :=
    ((measurable_boostedRestPair.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
      ((measurable_restShellAt 1).comp (measurable_fst.prodMk measurable_snd.snd.fst))).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
  let f (z : (Shell 2 × Shell 3) × (Hel × Spins 3)) :=
    marked A c true z.1.1 z.1.2 ![sc, Sum.inl z.2.1] z.2.2
  have hf : Measurable f :=
    measurable_from_prod_countable_left fun b => measurable_marked A c true ![sc, Sum.inl b.1] b.2
  simpa only [markedRestKernel_eq_full, Function.comp_def, f, e] using hf.comp he

/-- A pointwise bound for the full added rest kernel at a fixed positive
total, uniform over the shape and spin inputs. The angular and radial
cutoff bounds make every nonzero soft energy uniformly positive. -/
theorem exists_markedRestKernel_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (P : Four),
      A.Rs ≤ 1/2 → P ∈ futureCone → c.vertex * invariantMass P < 1 →
      let m := invariantMass P
      let z := c.vertex * m
      ∀ u v, ‖markedRestKernel A c P u v‖ ≤
        3 * (C * m^3 * (1 + Real.log (1/z))^b / (m * z^6)) := by
  obtain ⟨C, hC, b, hpoint⟩ := exists_markedWindow_tree_boosted_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A P hA hP hz m z u v
  let p := boostedRestPair P u.1
  let q := restShellAt (P, v.1)
  let i : Spins 2 := ![sc, Sum.inl u.2]
  let j := v.2
  let B := C * m^3 * (1 + Real.log (1/z))^b
  have hp : total p = P := total_boostedRestPair _ hP _
  have hq : total q = P := total_restShellAt hP
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  have hz₀ : 0 < z := mul_pos (vertex_pos c) hm
  have hlo : 0 < m * z^6 := mul_pos hm (pow_pos hz₀ _)
  have hB : 0 ≤ B := by
    have hlog : 0 ≤ Real.log (1/z) :=
      Real.log_nonneg ((le_div_iff₀ hz₀).2 (by simpa only [one_mul] using hz.le))
    dsimp only [B]
    positivity
  have hslot (a : Fin 3) : ‖addedMarkSlot A c p q a i j‖ ≤ B / (m * z^6) := by
    by_cases h : markedWindow A c p q a = 0
    · rw [addedMarkSlot_eq_zero_of_window_zero A c p q a i j h, norm_zero]
      exact div_nonneg hB hlo.le
    have hcut := (markedWindow_cuts A c p q a (hp.symm ▸ hm) h).softLower
    rw [markedZ, markedRho_eq_restSoftEnergy, hp] at hcut
    have he : m * z^6 < restSoftEnergy P (q a) := by
      simpa only [mul_comm m] using (lt_div_iff₀ hm).1 hcut
    have hb := hpoint A p q a i j hA (hp.symm ▸ hz) (hp.trans hq.symm)
      (hp.symm ▸ hP) (hp.symm ▸ hlo.trans he)
    have hb' : ‖(markedWindow A c p q a : ℂ) * treeEntry c p q i j‖ ≤
        B / restSoftEnergy P (q a) := by simpa only [hp] using hb
    exact (norm_addedMarkSlot_le A c p q a i j).trans
      (hb'.trans (div_le_div_of_nonneg_left hB hlo he.le))
  change ‖marked A c true p q i j - marked A c false p q i j‖ ≤ 3 * (B / (m * z^6))
  rw [marked_true_sub_false_eq_sum_addedMarkSlot]
  calc
    _ ≤ ∑ a, ‖addedMarkSlot A c p q a i j‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin 3, B / (m * z^6) := Finset.sum_le_sum fun a _ => hslot a
    _ = _ := by simp [nsmul_eq_mul]

end QG.Scalar.Scattering
