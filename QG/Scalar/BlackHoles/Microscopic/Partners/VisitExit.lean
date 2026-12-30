import QG.Scalar.BlackHoles.Microscopic.Partners.VisitHilbert

/-! Strong exit for the stationary walk from finite-input escape and the
free evolution of the empty body after the final incident slot. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Microscopic

variable {K H : Hilbert} (U : Unitary K K) (S : Unitary H H) (E : Iso H K)

private abbrev extraction : K.E →L[ℂ] H.E := E.toContinuousLinearMap.adjoint

private theorem extraction_insert (v : H.E) : extraction E (E v) = v := by
  have h := E.toContinuousLinearMap.isometry_iff_adjoint_comp_self.mp E.isometry
  exact DFunLike.congr_fun h v

/-- The exact integer-time extraction appearing in `Walk.exitWave`. -/
def visitExitAt (n : ℕ) : K.E →L[ℂ] H.E :=
  ((unitaryOp S.symm) ^ n).comp ((extraction E).comp ((unitaryOp U) ^ n))

private theorem unitaryOp_pow_apply (n : ℕ) (v : K.E) :
    (unitaryOp U ^ n) v = U^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
    rfl

@[simp] theorem visitExitAt_apply (n : ℕ) (v : K.E) :
    visitExitAt U S E n v = S.symm^[n] (extraction E (U^[n] v)) := by
  simp only [visitExitAt, ContinuousLinearMap.comp_apply, unitaryOp_pow_apply]

private theorem extraction_norm_le (v : K.E) : ‖extraction E v‖ ≤ ‖v‖ := by
  calc
    _ ≤ ‖extraction E‖ * ‖v‖ := (extraction E).le_opNorm v
    _ ≤ ‖v‖ := by
      rw [show ‖extraction E‖ = ‖E.toContinuousLinearMap‖ from ContinuousLinearMap.adjoint.norm_map _]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right E.norm_toContinuousLinearMap_le (norm_nonneg v)

private theorem iterate_unitary_norm (n : ℕ) (v : K.E) : ‖U^[n] v‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]

private theorem visitExitAt_norm_le (n : ℕ) (v : K.E) : ‖visitExitAt U S E n v‖ ≤ ‖v‖ := by
  rw [visitExitAt_apply, iterate_unitary_norm]
  exact (extraction_norm_le E _).trans (le_of_eq (iterate_unitary_norm U n v))

private theorem iterate_unitary_isometry (n : ℕ) : Isometry ((U : K.E → K.E)^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => simpa only [Function.iterate_succ'] using U.isometry.comp ih

private theorem iterate_unitary_cancel {K : Hilbert} (U : Unitary K K) (n : ℕ) (v : K.E) :
    U.symm^[n] (U^[n] v) = v :=
  (show Function.LeftInverse U.symm U from U.symm_apply_apply).iterate n v

/-- The reached component orthogonal to the empty body at a visit. -/
def liveResidual (v : K.E) : K.E := v - E (extraction E v)

private theorem visitExitAt_step_le (v : K.E) (n k : ℕ)
    (h : U^[k] (E (extraction E (U^[n] v))) = E (S^[k] (extraction E (U^[n] v)))) :
    dist (visitExitAt U S E (k + n) v) (visitExitAt U S E n v) ≤ ‖liveResidual E (U^[n] v)‖ := by
  let u := U^[n] v
  let w := extraction E u
  have hfree : visitExitAt U S E k (E w) = w := by
    rw [visitExitAt_apply, h, extraction_insert, iterate_unitary_cancel]
  have ha : visitExitAt U S E (k + n) v = S.symm^[n] (visitExitAt U S E k u) := by
    rw [visitExitAt_apply, Function.iterate_add_apply U, ← Nat.add_comm,
      Function.iterate_add_apply S.symm, visitExitAt_apply]
  rw [ha, show visitExitAt U S E n v = S.symm^[n] w from visitExitAt_apply U S E n v]
  change dist (S.symm^[n] (visitExitAt U S E k u)) (S.symm^[n] w) ≤ _
  have hiso := iterate_unitary_isometry S.symm n
  rw [hiso.dist_eq, ← hfree, dist_eq_norm, ← map_sub]
  exact visitExitAt_norm_le U S E k _

private theorem visitExitAt_norm_difference (v : K.E) (n : ℕ) :
    |‖visitExitAt U S E n v‖ - ‖v‖| ≤ ‖liveResidual E (U^[n] v)‖ := by
  have he : ‖visitExitAt U S E n v‖ = ‖E (extraction E (U^[n] v))‖ := by
    rw [visitExitAt_apply, E.norm_map, iterate_unitary_norm]
  rw [he, ← iterate_unitary_norm U n v]
  exact (abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)

private theorem visitExitAt_cauchy_on (v : K.E)
    (hescape : Tendsto (fun n : ℕ => ‖liveResidual E (U^[n] v)‖) atTop (𝓝 0))
    (hfree : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      U^[k] (E (extraction E (U^[n] v))) = E (S^[k] (extraction E (U^[n] v)))) :
    CauchySeq (fun n : ℕ => visitExitAt U S E n v) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hfree.and (hescape.eventually (gt_mem_nhds hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [show n = (n - N) + N by omega]
  exact (visitExitAt_step_le U S E v N (n - N) ((hN N le_rfl).1 _)).trans_lt (hN N le_rfl).2

private theorem visitExitAt_cauchy (D : Set K.E) (hD : Dense D)
    (hc : ∀ v ∈ D, CauchySeq (fun n : ℕ => visitExitAt U S E n v))
    (v : K.E) : CauchySeq (fun n : ℕ => visitExitAt U S E n v) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨w, hw, hwd⟩ := Metric.dense_iff.mp hD v (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc w hwd) (ε / 3) (by linarith)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hn' : dist (visitExitAt U S E n v) (visitExitAt U S E n w) ≤ dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact visitExitAt_norm_le U S E n _
  have hm' : dist (visitExitAt U S E m w) (visitExitAt U S E m v) ≤ dist w v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact visitExitAt_norm_le U S E m _
  calc
    _ ≤ dist (visitExitAt U S E n v) (visitExitAt U S E n w) +
        dist (visitExitAt U S E n w) (visitExitAt U S E m w) +
        dist (visitExitAt U S E m w) (visitExitAt U S E m v) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm w v] at hm'
      have hvw : dist v w < ε / 3 := by simpa only [dist_comm v w] using Metric.mem_ball.mp hw
      linarith [hN n hn m hm]

/-- Construct the actual strong-limit unitary from the microscopic
escape law. The first dense set consists of finite inputs with eventual
vacuum incidence. The second consists of finite outgoing states, which
become purely outgoing after sufficiently many free shifts. -/
theorem visitExit_exists (D : Set K.E) (hD : Dense D) (G : Set H.E) (hG : Dense G)
    (hescape : ∀ v ∈ D, Tendsto (fun n : ℕ => ‖liveResidual E (U^[n] v)‖) atTop (𝓝 0))
    (hfree : ∀ v ∈ D, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      U^[k] (E (extraction E (U^[n] v))) = E (S^[k] (extraction E (U^[n] v))))
    (hGfree : ∀ w ∈ G, ∃ n : ℕ, ∀ k : ℕ, U^[k] (E (S^[n] w)) = E (S^[k + n] w)) :
    ∃ out : Unitary K H, ∀ v, Tendsto (fun n : ℕ => visitExitAt U S E n v) atTop (𝓝 (out v)) := by
  have hlimits (v : K.E) : ∃ y : H.E, Tendsto (fun n : ℕ => visitExitAt U S E n v) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (visitExitAt_cauchy U S E D hD
      (fun w hw => visitExitAt_cauchy_on U S E w (hescape w hw) (hfree w hw)) v)
  let out v := (hlimits v).choose
  have hlimit (v : K.E) : Tendsto (fun n : ℕ => visitExitAt U S E n v) atTop (𝓝 (out v)) :=
    (hlimits v).choose_spec
  let L : K.E →ₗ[ℂ] H.E :=
    { toFun := out
      map_add' := fun u v => tendsto_nhds_unique (hlimit (u + v)) (by
        simpa only [map_add] using (hlimit u).add (hlimit v))
      map_smul' := fun a v => tendsto_nhds_unique (hlimit (a • v)) (by
        simpa only [map_smul, RingHom.id_apply] using (hlimit v).const_smul a) }
  have hcontract (v : K.E) : ‖L v‖ ≤ ‖v‖ :=
    le_of_tendsto (hlimit v).norm (Eventually.of_forall (fun n => visitExitAt_norm_le U S E n v))
  have hlip : LipschitzWith 1 L := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hcontract _
  have hnorm (v : K.E) : ‖L v‖ = ‖v‖ := by
    have hclosed : IsClosed {w : K.E | ‖L w‖ = ‖w‖} :=
      isClosed_eq (continuous_norm.comp hlip.continuous) continuous_norm
    have hv : v ∈ closure D := hD v
    refine closure_minimal (fun w hw => ?_) hclosed hv
    change ‖out w‖ = ‖w‖
    have hd : Tendsto (fun n => |‖visitExitAt U S E n w‖ - ‖w‖|) atTop (𝓝 |‖out w‖ - ‖w‖|) :=
      ((hlimit w).norm.sub tendsto_const_nhds).abs
    have hz := le_of_tendsto_of_tendsto hd (hescape w hw)
      (Eventually.of_forall (visitExitAt_norm_difference U S E w))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  let W : Iso K H := ⟨L, hnorm⟩
  have hsubset : G ⊆ range W := by
    intro w hw
    obtain ⟨n, hn⟩ := hGfree w hw
    let v := U.symm^[n] (E (S^[n] w))
    have he : ∀ᶠ m : ℕ in atTop, visitExitAt U S E m v = w := by
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [visitExitAt_apply, show m = (m - n) + n by omega, Function.iterate_add_apply U]
      have hvinv : U^[n] v = E (S^[n] w) := by
        exact iterate_unitary_cancel U.symm n _
      rw [hvinv, hn, extraction_insert, iterate_unitary_cancel]
    have he' : (fun m : ℕ => visitExitAt U S E m v) =ᶠ[atTop] (fun _ => w) := he
    exact ⟨v, tendsto_nhds_unique (hlimit v) (tendsto_const_nhds.congr' he'.symm)⟩
  have honto : Function.Surjective W := by
    intro w
    exact closure_minimal hsubset (W.isometry.antilipschitzWith.isClosed_range W.isometry.uniformContinuous) (hG w)
  exact ⟨LinearIsometryEquiv.ofSurjective W honto, hlimit⟩

end QG.Scalar.Microscopic
