import QG.Scalar.Measurements.NullFaces.Operators.FaceCommonAlgebra
import QG.Witness.MatrixEntries

/-! The commutant half of the finite-compression comparison. -/

noncomputable section
open Filter NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness

variable {H K : Hilbert} {ι : Type} {l : Filter ι}

private theorem face_unitaryAdjoint (U : Unitary H H) :
    (unitaryOp U).adjoint = unitaryOp U.symm := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  change ⟪U.symm v, u⟫_ℂ = ⟪v, U u⟫_ℂ
  rw [← U.inner_map_map (U.symm v) u, U.apply_symm_apply]

/-- Strong convergence of the commutant unitaries gives strong convergence
of their adjoints because the limiting operator is also unitary. -/
theorem face_unitary_adjoint_tendsto {U : ι → Unitary H H} {B : Unitary H H}
    (hU : ∀ v, Tendsto (fun i => U i v) l (𝓝 (B v))) (v : H.E) :
    Tendsto (fun i => (unitaryOp (U i)).adjoint v) l (𝓝 ((unitaryOp B).adjoint v)) := by
  simp only [face_unitaryAdjoint]
  change Tendsto (fun i => (U i).symm v) l (𝓝 (B.symm v))
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := tendsto_iff_dist_tendsto_zero.mp (hU (B.symm v))
  simp only [B.apply_symm_apply] at h
  apply h.congr
  intro i
  calc
    dist (U i (B.symm v)) v = dist (U i (B.symm v)) (U i ((U i).symm v)) := by
      rw [(U i).apply_symm_apply]
    _ = _ := by rw [(U i).isometry.dist_eq, dist_comm]

private theorem entry_mul_right {T : ι → Op H} {A : Op H}
    (hT : ∀ u v, Tendsto (fun i => ⟪u,T i v⟫_ℂ) l (𝓝 ⟪u,A v⟫_ℂ))
    (hNorm : ∀ᶠ i in l, ‖T i‖ ≤ 1) {v : ι → H.E} {v₀ : H.E}
    (hv : Tendsto v l (𝓝 v₀)) (u : H.E) :
    Tendsto (fun i => ⟪u,T i (v i)⟫_ℂ) l (𝓝 ⟪u,A v₀⟫_ℂ) := by
  apply (hT u v₀).congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [sub_self, norm_zero, mul_zero] using (hv.sub_const v₀).norm.const_mul ‖u‖)
  filter_upwards [hNorm] with i hi
  rw [dist_comm, dist_eq_norm, ← inner_sub_right, ← map_sub]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((T i).le_of_opNorm_le hi _ |>.trans_eq (one_mul _)) (norm_nonneg _))

private theorem entry_mul_left {T : ι → Op H} {A : Op H}
    (hT : ∀ u v, Tendsto (fun i => ⟪u,T i v⟫_ℂ) l (𝓝 ⟪u,A v⟫_ℂ))
    (hNorm : ∀ᶠ i in l, ‖T i‖ ≤ 1) {u : ι → H.E} {u₀ : H.E}
    (hu : Tendsto u l (𝓝 u₀)) (v : H.E) :
    Tendsto (fun i => ⟪u i,T i v⟫_ℂ) l (𝓝 ⟪u₀,A v⟫_ℂ) := by
  apply (hT u₀ v).congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [sub_self, norm_zero, zero_mul] using (hu.sub_const u₀).norm.mul_const ‖v‖)
  filter_upwards [hNorm] with i hi
  rw [dist_comm, dist_eq_norm, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((T i).le_of_opNorm_le hi _ |>.trans_eq (one_mul _)) (norm_nonneg _))

/-- A weak limit of contractions retains commutation with any strong-star
limit of their commutants. -/
theorem face_commutes_of_weak_limit [l.NeBot] {T U : ι → Op H} {A B : Op H}
    (hT : ∀ u v, Tendsto (fun i => ⟪u,T i v⟫_ℂ) l (𝓝 ⟪u,A v⟫_ℂ))
    (hNorm : ∀ᶠ i in l, ‖T i‖ ≤ 1)
    (hU : ∀ v, Tendsto (fun i => U i v) l (𝓝 (B v)))
    (hAdj : ∀ u, Tendsto (fun i => (U i).adjoint u) l (𝓝 (B.adjoint u)))
    (hComm : ∀ᶠ i in l, Commute (T i) (U i)) : Commute A B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,A (B v)⟫_ℂ = ⟪u,B (A v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left B (A v) u]
  refine tendsto_nhds_unique (entry_mul_right hT hNorm (hU v) u)
    ((entry_mul_left hT hNorm (hAdj u) v).congr' ?_)
  filter_upwards [hComm] with i hi
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (congrArg (fun S : Op H => ⟪u,S v⟫_ℂ) hi.eq).symm

/-- On operator contractions, a normal operation preserves convergence of
matrix coefficients. The dominated sum is over the normal representation
of the tested vector state. -/
theorem face_normal_pull_weak_limit {T : ι → Op H} {A : Op H}
    (hT : ∀ u v, Tendsto (fun i => ⟪u,T i v⟫_ℂ) l (𝓝 ⟪u,A v⟫_ℂ))
    (hNorm : ∀ᶠ i in l, ‖T i‖ ≤ 1) (F : Operation K H) (u v : K.E) :
    Tendsto (fun i => ⟪u,F.pull (T i) v⟫_ℂ) l (𝓝 ⟪u,F.pull A v⟫_ℂ) := by
  have hDiag (x : K.E) : Tendsto (fun i => ⟪x,F.pull (T i) x⟫_ℂ) l
      (𝓝 ⟪x,F.pull A x⟫_ℂ) := by
    obtain ⟨w, hw, _, hRead⟩ := vectorNormal F x
    simp only [hRead]
    exact tendsto_tsum_of_dominated_convergence hw (fun j => hT (w j) (w j))
      (hNorm.mono fun i hi j => by simpa only [one_mul] using diagonalBound hi (w j))
  have hPolar (B : Op K) := polarPair u v (B u) (B v)
  simp only [← map_add, ← map_sub, ← map_smul] at hPolar
  simp_rw [hPolar]
  exact (((hDiag _).sub (hDiag _)).sub (((hDiag _).sub (hDiag _)).const_mul _)).div_const _

private theorem face_weak_ultralimit (l : Ultrafilter ι) (T : ι → Op H)
    (hT : ∀ᶠ i in (l : Filter ι), ‖T i‖ ≤ 1) :
    ∃ A : Op H, ‖A‖ ≤ 1 ∧
      ∀ u v, Tendsto (fun i => ⟪u,T i v⟫_ℂ) (l : Filter ι) (𝓝 ⟪u,A v⟫_ℂ) := by
  have hEntry (u v : H.E) : ∃ z : ℂ, ‖z‖ ≤ ‖u‖ * ‖v‖ ∧
      Tendsto (fun i => ⟪u,T i v⟫_ℂ) (l : Filter ι) (𝓝 z) := by
    let f := fun i => ⟪u,T i v⟫_ℂ
    have hBall : Metric.closedBall (0 : ℂ) (‖u‖ * ‖v‖) ∈ l.map f := by
      rw [Ultrafilter.mem_map]
      exact hT.mono fun i hi => by
        change dist (f i) 0 ≤ _
        rw [dist_zero_right]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((T i).le_of_opNorm_le hi _ |>.trans_eq (one_mul _)) (norm_nonneg _))
    obtain ⟨z, hz, hLim⟩ := (isCompact_closedBall (0 : ℂ) (‖u‖ * ‖v‖)).ultrafilter_le_nhds' _ hBall
    exact ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, hLim⟩
  choose q hBound hLim using hEntry
  let Q : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) q
      (fun u v w => tendsto_nhds_unique (hLim _ _) (((hLim u w).add (hLim v w)).congr
        fun _ => (inner_add_left ..).symm))
      (fun a v w => tendsto_nhds_unique (hLim _ _) (((hLim v w).const_mul (conj a)).congr
        fun _ => (inner_smul_left ..).symm))
      (fun u v w => tendsto_nhds_unique (hLim _ _) (((hLim u v).add (hLim u w)).congr
        fun _ => by rw [map_add, inner_add_right]))
      (fun a u v => tendsto_nhds_unique (hLim _ _) (((hLim u v).const_mul a).congr
        fun _ => by rw [map_smul, inner_smul_right]))
  let A := (InnerProductSpace.continuousLinearMapOfBilin
    (Q.mkContinuous₂ 1 (fun u v => by simp only [one_mul]; exact hBound u v))).adjoint
  have hA (u v : H.E) : ⟪u,A v⟫_ℂ = q u v := by
    unfold A
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v
  refine ⟨A, A.opNorm_le_bound zero_le_one fun v => ?_, fun u v => hA u v ▸ hLim u v⟩
  by_cases hv : A v = 0
  · simp [hv]
  have h := hBound (A v) v
  rw [← hA, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), _root_.sq] at h
  simpa only [one_mul] using le_of_mul_le_mul_left h (norm_pos_iff.mpr hv)

/-- The fixed approximation to the common algebra also approximates every
contraction of the varying algebra on the retained vectors. The stronger
commutant hypothesis is required only for the operators defining the
common algebra by commutation. -/
theorem compressedFaceAccess_of_commutant_limits {n : ℕ} (I : Iso (Dits n) H)
    (S : Algebra H) (N : ι → Algebra H) (F : Channel H H) {ε δ : ℝ} (hδ : ε < δ)
    (hRange : Accessible (commutant S) F.pull)
    (hApprox : ∀ (i j : Fin n) (T : Op H), T ∈ commutant S → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (F.pull T - T) (I (ket j))⟫_ℂ‖ ≤ ε)
    (hComm : ∀ B ∈ S, ∃ U : ι → Op H,
      (∀ᶠ a in l, U a ∈ commutant (N a)) ∧
      (∀ v, Tendsto (fun a => U a v) l (𝓝 (B v))) ∧
      (∀ v, Tendsto (fun a => (U a).adjoint v) l (𝓝 (B.adjoint v)))) :
    ∀ᶠ a in l, CompressedFaceAccess I (commutant S) (N a) δ := by
  classical
  suffices h : ∀ i j : Fin n, ∀ᶠ a in l, ∀ T ∈ N a, ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (F.pull T - T) (I (ket j))⟫_ℂ‖ ≤ δ by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with a ha
    exact ⟨F, fun T _ => hRange T, fun i j T hT hNorm => ha i j T hT hNorm⟩
  intro i j
  let u := I (ket i)
  let v := I (ket j)
  let bad := fun a (T : Op H) => T ∈ N a ∧ ‖T‖ ≤ 1 ∧ δ < ‖⟪u, (F.pull T - T) v⟫_ℂ‖
  by_contra h
  have hBad : ∃ᶠ a in l, ∃ T, bad a T := (not_eventually.mp h).mono fun a ha => by
    push Not at ha
    exact ha
  let l' := l ⊓ 𝓟 {a | ∃ T, bad a T}
  let : l'.NeBot := frequently_iff_neBot.mp hBad
  let U := Ultrafilter.of l'
  have hUl : (U : Filter ι) ≤ l := (Ultrafilter.of_le l').trans inf_le_left
  have hEx : ∀ᶠ a in (U : Filter ι), ∃ T, bad a T := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le l')
    exact eventually_inf_principal.mpr (.of_forall fun _ ha => ha)
  have hChoice (a : ι) : ∃ T, (∃ Q, bad a Q) → bad a T := by
    by_cases ha : ∃ Q, bad a Q
    · obtain ⟨T, hT⟩ := ha
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => False.elim (ha h)⟩
  choose T hT using hChoice
  have hBadT : ∀ᶠ a in (U : Filter ι), bad a (T a) := hEx.mono hT
  have hNorm := hBadT.mono fun _ ha => ha.2.1
  obtain ⟨A, hA, hLim⟩ := face_weak_ultralimit U T hNorm
  have hAS : A ∈ commutant S := by
    intro B hB
    obtain ⟨V, hV, hStrong, hAdj⟩ := hComm B hB
    apply face_commutes_of_weak_limit hLim hNorm (fun v => (hStrong v).mono_left hUl)
      (fun v => (hAdj v).mono_left hUl)
    filter_upwards [hV.filter_mono hUl, hBadT] with a ha ha'
    exact (ha (T a) ha'.1).symm
  have hGap : Tendsto (fun a => ‖⟪u, (F.pull (T a) - T a) v⟫_ℂ‖) (U : Filter ι)
      (𝓝 ‖⟪u, (F.pull A - A) v⟫_ℂ‖) := by
    simpa only [sub_apply, inner_sub_right] using
      ((face_normal_pull_weak_limit hLim hNorm F.toOperation u v).sub (hLim u v)).norm
  have hLow := ge_of_tendsto hGap (hBadT.mono fun a ha => ha.2.2.le)
  exact hδ.not_ge (hLow.trans (hApprox i j A hAS hA))

end QG.Scalar.Laboratory
