import QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstallation

/-! The Cartesian TT columns use the existing dyadic screen projector. -/

noncomputable section
open MeasureTheory Set
open scoped Classical Matrix Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 2048

private theorem project_eq_matrix (k : Space3) :
    Project k = 1 - (‖k‖ ^ 2)⁻¹ • Matrix.vecMulVec k k := by
  ext i j
  simp [Project, kr, Matrix.one_apply, Matrix.vecMulVec_apply, div_eq_mul_inv, mul_comm]

private theorem project_symm (k : Space3) : (Project k)ᵀ = Project k := by
  ext i j
  simp [Project, kr, eq_comm, mul_comm]

private theorem dot_self (k : Space3) : (fun i : Axis => k i) ⬝ᵥ (fun i => k i) = ‖k‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

private theorem project_square {k : Space3} (hk : k ≠ 0) :
    Project k * Project k = Project k := by
  let N : Mat3 := (‖k‖ ^ 2)⁻¹ • Matrix.vecMulVec k k
  have hn : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  have hN : N * N = N := by
    simp only [N, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, dot_self]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.smul_apply]
    field_simp
  rw [project_eq_matrix]
  change (1 - N) * (1 - N) = 1 - N
  noncomm_ring [hN]

private theorem project_trace {k : Space3} (hk : k ≠ 0) : (Project k).trace = 2 := by
  have hn : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
  rw [project_eq_matrix, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_vecMulVec, dot_self, smul_eq_mul, inv_mul_cancel₀ hn]
  norm_num [Axis]

private theorem project_vecMul {k : Space3} (hk : k ≠ 0) :
    (fun i : Axis => k i) ᵥ* Project k = 0 := by
  rw [project_eq_matrix, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul,
    Matrix.vecMul_vecMulVec, dot_self, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)),
    one_smul, sub_self]

private theorem ttproject_symm_of_symm (k : Space3) {A : Mat3} (hA : Aᵀ = A) :
    (TTproject k A)ᵀ = TTproject k A := by
  simp only [TTproject, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    project_symm, hA, Matrix.mul_assoc]

private theorem ttproject_trace {k : Space3} (hk : k ≠ 0) (A : Mat3) :
    (TTproject k A).trace = 0 := by
  simp only [TTproject, Matrix.trace_sub, Matrix.trace_smul, project_trace hk, smul_eq_mul]
  rw [Matrix.trace_mul_cycle, project_square hk]
  ring

private theorem ttproject_transverse {k : Space3} (hk : k ≠ 0) (A : Mat3) :
    (fun i : Axis => k i) ᵥ* TTproject k A = 0 := by
  simp only [TTproject, Matrix.vecMul_sub, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul,
    project_vecMul hk, Matrix.zero_vecMul, smul_zero, sub_self]

private theorem polarTensor_screen {k : Space3} (hk : k ≠ 0) (b : Axis × Axis) :
    Screen k (fun c => (DS.polar (.inl b) k c : ℂ)) := by
  let A : Mat3 := Matrix.of fun l j => (kr l b.1 * kr j b.2 + kr l b.2 * kr j b.1) / 2
  have hA : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hS := ttproject_symm_of_symm k hA
  have hT := ttproject_trace hk A
  have hV := ttproject_transverse hk A
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · exact congrArg Complex.ofReal (congrFun (congrFun hS j) i)
  · change ∑ i, (TTproject k A i i : ℂ) = 0
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hT
  · change ∑ i, (k i : ℂ) * (TTproject k A i j : ℂ) = 0
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (congrFun hV j)

variable {s : ScalarModel.BH.Schedule} {j : ℕ}

abbrev NativeRadialMeshTTIndex (s : ScalarModel.BH.Schedule) (j : ℕ) :=
  (Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) × (Axis × Axis)

/-- The normalized window mode compressed by the existing Cartesian
TT projector on each tensor column. -/
def nativeRadialMeshTTMode (q : NativeRadialMeshTTIndex s j) : Amp :=
  fun k c => (nativeRadialMeshWindows s j).mode q.1 k sc * (DS.polar (.inl q.2) k c : ℂ)

theorem nativeRadialMeshTTMode_scalar (q : NativeRadialMeshTTIndex s j) (k : Space3) :
    nativeRadialMeshTTMode q k sc = 0 := by
  simp [nativeRadialMeshTTMode, DS.polar, sc]

theorem nativeRadialMeshTTMode_zero (q : NativeRadialMeshTTIndex s j) {k : Space3}
    (hk : 2 * s.band j < ‖k‖) : nativeRadialMeshTTMode q k = 0 := by
  funext c
  simp [nativeRadialMeshTTMode, nativeRadialMeshWindowMode_zero q.1 hk]



private theorem ttproject_continuousOn (A : Mat3) (i j : Axis) :
    ContinuousOn (fun k : Space3 => TTproject k A i j) ({(0 : Space3)}ᶜ : Set Space3) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := ({(0 : Space3)}ᶜ : Set Space3)
  have hCoord (i : Axis) : Continuous (fun k : D => k.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_subtype_val
  have hP (i j : Axis) : Continuous (fun k : D => Project k.val i j) :=
    continuous_const.sub (((hCoord i).mul (hCoord j)).div (continuous_subtype_val.norm.pow 2)
      (fun k => pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp k.property))))
  have hPA (i j : Axis) : Continuous (fun k : D => (Project k.val * A) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun a _ => (hP i a).mul continuous_const
  have hPAP (i j : Axis) : Continuous (fun k : D => (Project k.val * A * Project k.val) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun a _ => (hPA i a).mul (hP a j)
  have hTrace : Continuous (fun k : D => (Project k.val * A).trace) :=
    continuous_finsetSum _ fun i _ => hPA i i
  exact (hPAP i j).sub ((hTrace.div_const 2).mul (hP i j))

private theorem nativeRadialMeshWindowMode_zero_of_small
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff)
    {k : Space3} (hk : ‖k‖ < radialMeshRadius ((nativeRadialMeshWindows s j).left q.1)) :
    (nativeRadialMeshWindows s j).mode q k = 0 := by
  let W := nativeRadialMeshWindows s j
  have hmem : k ∉ radialMeshBand (W.left q.1) W.period := fun h => hk.not_ge h.1.le
  funext c
  simp [RadialMeshWindows.mode, radialMeshWindowMode, W.supported q.1 k hmem, W]

theorem nativeRadialMeshTTMode_continuous (q : NativeRadialMeshTTIndex s j) :
    Continuous (nativeRadialMeshTTMode q) := by
  apply continuous_pi
  intro c
  rw [continuous_iff_continuousAt]
  intro k
  by_cases hk : k = 0
  · subst k
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space3)
      (radialMeshRadius_pos ((nativeRadialMeshWindows s j).left q.1.1))] with k hk
    have hn : ‖k‖ < radialMeshRadius ((nativeRadialMeshWindows s j).left q.1.1) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hk
    simp [nativeRadialMeshTTMode, nativeRadialMeshWindowMode_zero_of_small q.1 hn]
  · have hU := isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hk)
    have hscalar : ContinuousAt (fun p => (nativeRadialMeshWindows s j).mode q.1 p sc) k :=
      ((continuous_apply sc).comp (nativeRadialMeshWindowMode_continuous q.1)).continuousAt
    rcases c with ⟨i, j'⟩ | u
    · apply hscalar.mul
      apply Complex.continuous_ofReal.continuousAt.comp'
      let A : Mat3 := Matrix.of fun l j =>
        (kr l q.2.1 * kr j q.2.2 + kr l q.2.2 * kr j q.2.1) / 2
      exact (ttproject_continuousOn A i j').continuousAt hU
    · cases u
      change ContinuousAt (fun p => nativeRadialMeshTTMode q p sc) k
      simpa only [nativeRadialMeshTTMode_scalar] using
        (continuousAt_const (x := k) (y := (0 : ℂ)))

theorem nativeRadialMeshTTMode_amplitude (q : NativeRadialMeshTTIndex s j) :
    Amplitude (nativeRadialMeshTTMode q) := by
  constructor
  · intro c
    have hC : Continuous (fun k => nativeRadialMeshTTMode q k c) :=
      (continuous_apply c).comp (nativeRadialMeshTTMode_continuous q)
    apply hC.memLp_of_hasCompactSupport
    apply (isCompact_closedBall (0 : Space3) (2 * s.band j)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro k hk
    by_contra h
    have hn : 2 * s.band j < ‖k‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)
    exact hk (congrFun (nativeRadialMeshTTMode_zero q hn) c)
  · exact .of_forall fun k => by
      by_cases hk : k = 0
      · subst k
        have hn : ‖(0 : Space3)‖ < radialMeshRadius ((nativeRadialMeshWindows s j).left q.1.1) :=
          by simpa only [norm_zero] using radialMeshRadius_pos _
        have hz : nativeRadialMeshTTMode q 0 = 0 := by
          funext c
          simp [nativeRadialMeshTTMode, nativeRadialMeshWindowMode_zero_of_small q.1 hn]
        rw [hz]
        exact screen_zero 0
      · exact screen_smul _ (polarTensor_screen hk q.2)

/-- The full Cartesian scalar and TT compression in orthonormal
coordinates of the actual retained amplitudes. -/
def nativeRadialMeshCoordinates (s : ScalarModel.BH.Schedule) (j : ℕ) :=
  nativeRadialMeshCoordinatesWithTT s j (nativeRadialMeshTTMode (s := s) (j := j))
    nativeRadialMeshTTMode_amplitude nativeRadialMeshTTMode_continuous

/-- The native matrix obtained from those coordinates. -/
def nativeRadialMeshGram (s : ScalarModel.BH.Schedule) (j : ℕ) :
    Matrix (Fin (nativeRadialMeshCoordinates s j).modes.d) (Fin (nativeRadialMeshCoordinates s j).modes.d) ℂ :=
  radialMeshGram (nativeRadialMeshCoordinates s j).coordinate

theorem nativeRadialMeshGram_hermitian (s : ScalarModel.BH.Schedule) (j : ℕ) :
    (nativeRadialMeshGram s j).IsHermitian :=
  radialMeshGram_hermitian _

theorem nativeRadialMeshCoordinates_band (s : ScalarModel.BH.Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshCoordinates s j).modes.d) :
    tsupport ((nativeRadialMeshCoordinates s j).modes.b i) ⊆ {k : Space3 | ‖k‖ ≤ 2 * s.band j} :=
  nativeRadialMeshCoordinatesWithTT_band s j _ nativeRadialMeshTTMode_amplitude
    nativeRadialMeshTTMode_continuous (fun q _ hk => nativeRadialMeshTTMode_zero q hk) i



open QG.Canonical.BH.FractionSymbol

/-- Use the concrete Cartesian TT family for scalar reconstruction on
the physical stage once its basis and matrix equal the native data. -/
theorem nativeRadialMesh_stage_scalar (S : Stage s j)
    (hBasis : (nativeRadialMeshCoordinates s j).modes = S.modes)
    (hGram : S.mesh = radialMeshGram ((nativeRadialMeshCoordinates s j).inModes hBasis))
    {z : Amp} (hz : Amplitude z) :
    let W := nativeRadialMeshWindows s j
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    (fun k => S.project z k sc) = fun k => ∑ i, W.window i k •
      radialMeshLocalReconstruction W.period (W.left i)
        (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • z p sc) k :=
  nativeRadialMesh_identify_stage S nativeRadialMeshTTMode nativeRadialMeshTTMode_amplitude
    nativeRadialMeshTTMode_continuous nativeRadialMeshTTMode_scalar hBasis hGram hz

end QG.Scalar.Geometry
