import QG.Canonical.InstalledSupply
import QG.Spectral.Continuous
import QG.Recognition.NecessaryContinuity

/-! Projection onto the installed zero-clock range inside an original
sharp energy cut, with the exact energy tail and range defect. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Recognition Canonical.InstalledSupply ContinuousLinearMap
open private boundedAdd from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {r : ℕ}

/-- The closed intersection of the installed zero-clock range and the
fixed subspace of the original inner sharp energy cut. -/
def zeroClockCapSpace (T : Columns x.H (Clock r → ℕ)) (d : ℝ) : Submodule ℂ x.H.E :=
  (T.V 0).toLinearMap.range ⊓
    (x.F.energy.P (Iic d) - ContinuousLinearMap.id ℂ x.H.E).toLinearMap.ker

theorem mem_zeroClockCapSpace_iff (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E) :
    v ∈ zeroClockCapSpace T d ↔
      v ∈ range (T.V 0) ∧ x.F.energy.P (Iic d) v = v := by
  change (_ ∧ x.F.energy.P (Iic d) v - v = 0) ↔ _
  rw [sub_eq_zero]
  rfl

theorem zeroClockCapSpace_isClosed (T : Columns x.H (Clock r → ℕ)) (d : ℝ) :
    IsClosed (zeroClockCapSpace T d : Set x.H.E) := by
  have hRange : IsClosed (range (T.V 0)) :=
    (T.V 0).isometry.antilipschitzWith.isClosed_range (T.V 0).isometry.uniformContinuous
  change IsClosed {v | v ∈ zeroClockCapSpace T d}
  simp only [mem_zeroClockCapSpace_iff]
  exact hRange.inter (isClosed_eq (x.F.energy.P (Iic d)).continuous continuous_id)

instance (T : Columns x.H (Clock r → ℕ)) (d : ℝ) :
    CompleteSpace (zeroClockCapSpace T d) :=
  (zeroClockCapSpace_isClosed T d).completeSpace_coe

/-- The nearest vector in the original sharp-cut zero-clock space. -/
def zeroClockCapProjection (T : Columns x.H (Clock r → ℕ)) (d : ℝ) : Op x.H :=
  (zeroClockCapSpace T d).starProjection

theorem zeroClockCapProjection_mem (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E) :
    zeroClockCapProjection T d v ∈ range (T.V 0) ∧
      x.F.energy.P (Iic d) (zeroClockCapProjection T d v) = zeroClockCapProjection T d v :=
  (mem_zeroClockCapSpace_iff T d _).mp
    ((zeroClockCapSpace T d).starProjection_apply_mem v)

/-- The projection attains the Hilbert distance to the closed intersection. -/
theorem zeroClockCapProjection_dist (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E) :
    ‖v - zeroClockCapProjection T d v‖ =
      Metric.infDist v (zeroClockCapSpace T d : Set x.H.E) := by
  simpa only [dist_eq_norm, zeroClockCapProjection] using (zeroClockCapSpace T d).dist_starProjection_eq_infDist v

private theorem capEnergy_idem (d : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic d) (x.F.energy.P (Iic d) v) = x.F.energy.P (Iic d) v := by
  rw [← mul_apply_eq_comp, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
    inter_self]

private theorem capEnergy_inner (d : ℝ) (v w : x.H.E) :
    ⟪x.F.energy.P (Iic d) v, w⟫_ℂ = ⟪v, x.F.energy.P (Iic d) w⟫_ℂ := by
  have h := (adjoint_inner_right (x.F.energy.P (Iic d)) v w).symm
  have hAdj : (x.F.energy.P (Iic d)).adjoint = x.F.energy.P (Iic d) :=
    (x.F.energy.symm _ measurableSet_Iic).star_eq
  rwa [hAdj] at h

private theorem capEnergy_sub_eq_tail (d : ℝ) (v : x.H.E) :
    v - x.F.energy.P (Iic d) v = x.F.energy.P (Ioi d) v := by
  have hInd : ind (Iic d) + ind (Iic d)ᶜ = (1 : ℝ → ℂ) := by
    funext e
    by_cases he : e ≤ d
    · simp [ind, he, not_lt.mpr he]
    · simp [ind, he, lt_of_not_ge he]
  have h : x.F.energy.P (Iic d) v + x.F.energy.P (Iic d)ᶜ v = v := by
    rw [← boundedInd x.F.energy measurableSet_Iic, ← boundedInd x.F.energy measurableSet_Iic.compl,
      ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Iic.compl), hInd, boundedOne]
  calc
    _ = x.F.energy.P (Iic d) v + x.F.energy.P (Iic d)ᶜ v -
        x.F.energy.P (Iic d) v := congrArg (fun w => w - x.F.energy.P (Iic d) v) h.symm
    _ = _ := by rw [compl_Iic]; abel

/-- The squared distance consists of the exact above-cap mass and the
squared distance from the energy-projected vector to the intersection. -/
theorem zeroClockCapProjection_error_sq (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E) :
    ‖v - zeroClockCapProjection T d v‖ ^ 2 =
      (x.F.energy.law v).real (Ioi d) +
        ‖x.F.energy.P (Iic d) v - zeroClockCapProjection T d v‖ ^ 2 := by
  let E := x.F.energy.P (Iic d)
  let q := zeroClockCapProjection T d v
  have hq : E q = q := (zeroClockCapProjection_mem T d v).2
  have hOrtho : ⟪v - E v, E v - q⟫_ℂ = 0 := by
    rw [inner_sub_left, capEnergy_inner]
    change ⟪v, E v - q⟫_ℂ - ⟪v, E (E v - q)⟫_ℂ = 0
    rw [map_sub, capEnergy_idem, hq, sub_self]
  have hSq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - E v) (E v - q) hOrtho
  rw [sub_add_sub_cancel, ← pow_two, ← pow_two, ← pow_two] at hSq
  change ‖v - q‖ ^ 2 = ‖v - x.F.energy.P (Iic d) v‖ ^ 2 + ‖E v - q‖ ^ 2 at hSq
  rw [capEnergy_sub_eq_tail, ← x.F.energy.mass _ _ measurableSet_Ioi] at hSq
  exact hSq

private theorem capProjection_projection_mem_orthogonal
    (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic d) v - zeroClockCapProjection T d v ∈ (zeroClockCapSpace T d)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro z hz
  have h := (zeroClockCapSpace T d).starProjection_inner_eq_zero v z hz
  have hzE := ((mem_zeroClockCapSpace_iff T d z).mp hz).2
  simp only [inner_sub_left, capEnergy_inner d v z, hzE]
  simpa only [zeroClockCapProjection, inner_sub_left] using h

/-- The inner energy-projected vector is itself the nearest capped
zero-clock vector exactly when it belongs to the installed range. -/
theorem zeroClockCapProjection_eq_energy_iff (T : Columns x.H (Clock r → ℕ))
    (d : ℝ) (v : x.H.E) :
    zeroClockCapProjection T d v = x.F.energy.P (Iic d) v ↔
      x.F.energy.P (Iic d) v ∈ range (T.V 0) := by
  constructor
  · intro h
    rw [← h]
    exact (zeroClockCapProjection_mem T d v).1
  · intro h
    apply Submodule.eq_starProjection_of_mem_orthogonal
      ((mem_zeroClockCapSpace_iff T d _).mpr ⟨h, capEnergy_idem d v⟩)
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro w hw
    rw [inner_sub_left, capEnergy_inner, ((mem_zeroClockCapSpace_iff T d _).mp hw).2,
      sub_self]

/-- Preserving the installed range on the given column gives exactly
the original spectral tail, with no change in the constant. -/
theorem zeroClockCapProjection_error_sq_of_preserved
    (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E)
    (h : x.F.energy.P (Iic d) v ∈ range (T.V 0)) :
    ‖v - zeroClockCapProjection T d v‖ ^ 2 = (x.F.energy.law v).real (Ioi d) := by
  rw [zeroClockCapProjection_error_sq, (zeroClockCapProjection_eq_energy_iff T d v).mpr h,
    sub_self, norm_zero, zero_pow (by decide), add_zero]

private theorem projector_fixed_of_zeroClock (T : Columns x.H (Clock r → ℕ)) {v : x.H.E}
    (hv : v ∈ range (T.V 0)) : projector (T.V 0) v = v := by
  obtain ⟨u, rfl⟩ := hv
  change T.V 0 ((T.V 0).toContinuousLinearMap.adjoint (T.V 0 u)) = _
  rw [adjointIso]

/-- Commutation with the actual zero-clock projector suffices for
preservation of the range by the sharp energy cut. -/
theorem zeroClockCapProjection_error_sq_of_commute
    (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E)
    (hv : v ∈ range (T.V 0))
    (hComm : x.F.energy.P (Iic d) * projector (T.V 0) =
      projector (T.V 0) * x.F.energy.P (Iic d)) :
    ‖v - zeroClockCapProjection T d v‖ ^ 2 = (x.F.energy.law v).real (Ioi d) := by
  apply zeroClockCapProjection_error_sq_of_preserved T d v
  have h := congrArg (fun A : Op x.H => A v) hComm
  simp only [mul_apply_eq_comp, projector_fixed_of_zeroClock T hv] at h
  exact ⟨(T.V 0).toContinuousLinearMap.adjoint (x.F.energy.P (Iic d) v), h.symm⟩

/-- A lower bound for the range defect on the orthogonal complement of
the intersection within the energy-cut space controls the extra error.
The commutator here acts on the original physical column. -/
theorem zeroClockCapProjection_error_sq_le_of_defect_bound
    (T : Columns x.H (Clock r → ℕ)) (d : ℝ) (v : x.H.E)
    (hv : v ∈ range (T.V 0)) {C : ℝ} (hC : 0 ≤ C)
    (hDefect : ∀ w ∈ (zeroClockCapSpace T d)ᗮ,
      x.F.energy.P (Iic d) w = w →
      ‖w‖ ≤ C * ‖w - projector (T.V 0) w‖) :
    ‖v - zeroClockCapProjection T d v‖ ^ 2 ≤
      (x.F.energy.law v).real (Ioi d) + C ^ 2 *
        ‖(x.F.energy.P (Iic d) * projector (T.V 0) -
          projector (T.V 0) * x.F.energy.P (Iic d)) v‖ ^ 2 := by
  let E := x.F.energy.P (Iic d)
  let P := projector (T.V 0)
  let q := zeroClockCapProjection T d v
  let w := E v - q
  have hw : E w = w := by
    dsimp [w]
    rw [map_sub, capEnergy_idem, (zeroClockCapProjection_mem T d v).2]
  have hPq : P q = q := projector_fixed_of_zeroClock T (zeroClockCapProjection_mem T d v).1
  have hdef : w - P w = (E * P - P * E) v := by
    change E v - q - P (E v - q) = (E * P - P * E) v
    rw [map_sub, hPq, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      projector_fixed_of_zeroClock T hv]
    abel
  have hb := hDefect w (capProjection_projection_mem_orthogonal T d v) hw
  rw [hdef] at hb
  have hs := (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hC (norm_nonneg _))).mpr hb
  rw [mul_pow] at hs
  rw [zeroClockCapProjection_error_sq]
  exact add_le_add_right hs _

end QG.Scalar.Laboratory
