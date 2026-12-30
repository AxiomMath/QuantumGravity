import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound

/-! The signed generator and normalized pair estimate supply the upper-cell group. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay LogMass Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData} {full : Bool} {width : ℕ → Option ℝ}

private theorem boundedEnergy_generator (g : GeneratorLaw p A full) {D : ℝ} {v w : x.H.E}
    (hv : boundedEnergy x D v) (hw : Graph x.K.operator v w) : boundedEnergy x D w := by
  have h := generator_charge g (measurable_fst (t := Set.Iic D) measurableSet_Iic) hw
  rw [← x.F.totalEnergy _ measurableSet_Iic, hv] at h
  exact QG.Spectral.graphUnique h hw

private theorem realized_generator_norm_of_form (g : GeneratorLaw p A full) (D C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ N (v w : collisionCoreSubmodule x),
      boundedEnergy x D v → boundedEnergy x D w → finiteCount x N v →
        ‖collisionCoreElement p (prescribedBlock A c full) v w‖ ≤ C * ((N : ℝ) + 1) * ‖v‖ * ‖w‖)
    (n : ℕ) {v w : x.H.E} (hv : boundedEnergy x D v) (hn : finiteCount x n v)
    (hw : Graph x.K.operator v w) : ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖ := by
  let P := x.F.energy.P (Set.Iic D)
  let B := C * ((n : ℝ) + 1) * ‖v‖
  have hB : 0 ≤ B := by positivity
  have hPw : P w = w := boundedEnergy_generator g hv hw
  have hP : P.adjoint = P := (x.F.energy.symm _ measurableSet_Iic).adjoint_eq
  have htest : ∀ z ∈ collisionCore x, ‖⟪z, w⟫_ℂ‖ ≤ B * ‖z‖ := by
    intro z hz
    obtain ⟨m, E, hE, hm⟩ := hz
    let L := max n m
    have hPz : boundedEnergy x D (P z) := by
      have h : P * P = P := by
        dsimp [P]
        rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
      exact congrArg (fun R : Op x.H => R z) h
    have hPzn : finiteCount x m (P z) := by
      dsimp [P]
      rw [x.F.totalEnergy _ measurableSet_Iic]
      exact charge_cut_count (measurable_fst measurableSet_Iic) hm
    have hnv : finiteCount x L v := (finiteCount_iff L v).mpr fun k hk =>
      (finiteCount_iff n v).mp hn k ((le_max_left n m).trans_lt hk)
    have hnz : finiteCount x L (P z) := (finiteCount_iff L (P z)).mpr fun k hk =>
      (finiteCount_iff m (P z)).mp hPzn k ((le_max_right n m).trans_lt hk)
    let u : collisionCoreSubmodule x := ⟨v, n, D, hv, hn⟩
    let a : collisionCoreSubmodule x := ⟨P z, m, D, hPz, hPzn⟩
    have he := ContinuousLinearMap.adjoint_inner_left P w z
    rw [hP, hPw] at he
    rw [← he, g.2.1 L D v (P z) w hv hPz hnv hnz hw, ← collisionCoreElement_eq p _ u a hnv hnz]
    exact (hbound n u a hv hPz hn).trans
      (mul_le_mul_of_nonneg_left ((fromSpectral x.F.energy).toEvents.contract measurableSet_Iic z) hB)
  have hall : ∀ z, ‖⟪z, w⟫_ℂ‖ ≤ B * ‖z‖ :=
    (dense_collisionCore x).induction htest (isClosed_le (by fun_prop) (by fun_prop))
  have hnorm := hall w
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), pow_two] at hnorm
  by_cases hz : ‖w‖ = 0
  · simpa [hz] using hB
  · exact le_of_mul_le_mul_right hnorm (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz))

/-- The signed bounded forms give both actual graph bounds needed by the finite-cell generator. -/
def collisionCellBound_of_signedLiftCountBound (g : GeneratorLaw p A false)
    (hb : CollisionLiftCountBound p (prescribedBlock A c false)) (j : ℕ) :
    CollisionCellBound x M j where
  C := (hb (c.mass * M.edge (j+1))).choose
  nonneg := (hb (c.mass * M.edge (j+1))).choose_spec.1
  bound := fun n {_ _} hv hE hw =>
    ⟨signed_graph_finiteCount_succ g hE hv hw,
      realized_generator_norm_of_form g _ _ (hb _).choose_spec.1 (hb _).choose_spec.2 n hE hv hw⟩

/-- The fixed-width carrier in the upper-clock data is skew by uniqueness of the canonical realization. -/
theorem carrier_star_eq_neg (T : Carrier x ϑ width) : star T.op = -T.op := by
  rw [T.op_unique (occupationRadialCarrier x ϑ width T.widthValid)]
  exact occupationRadialCarrier_adjoint x ϑ width T.widthValid

/-- The signed pair energy Schur estimate and original-mark bound provide the cell group. -/
def upperCellGroup_of_signed_pairSchur (g : GeneratorLaw p A false)
    (hA : A.ratio = ratio)
    (hSchur : ∀ D, PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c false)) D)
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ (fun n => some (d.d n))) (j : ℕ) (t : ℝ) : Unitary x.H x.H :=
  (upperCellFiniteCountAction g F hc T (carrier_star_eq_neg T) j
    (collisionCellBound_of_signedLiftCountBound g
      (signed_count_bound_of_pair_energy_schur p A hA hSchur) j)).unitaryGroup t

end QG.Canonical.UpperClock
