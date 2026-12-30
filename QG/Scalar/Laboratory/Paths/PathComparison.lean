import QG.Scalar.Laboratory.Paths.PathChannels

/-! Complete comparison of the signed path wait on the common reset output. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.PathComparison
open QG.ScalarModel QG.Recognition QG.Witness
open QG.ScalarModel.Paths hiding flight reading
open QG.Canonical.Paths (flight reading)
open QG.Scalar.Laboratory.PathChannels QG.Scalar.Laboratory.PathTrials

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
  {w : Field x} {R : Paths.Reset l r c} {s : Canonical.Paths.Stored w R L} {Y : Hilbert}

private def discardDensity (Y : Hilbert) : Channel (joint Y ℕ) Y where
  toOperation := dilation (H := joint Y ℕ) (K := Y) (ContinuousLinearMap.id ℂ (Idle Y ℕ))
    ContinuousLinearMap.norm_id_le
  total := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext n
    change ((ContinuousLinearMap.id ℂ (Idle Y ℕ)).adjoint
      (amplify ℕ (1 : Op Y) v)) n = v n
    rw [ContinuousLinearMap.adjoint_id]
    exact one_apply_eq_self _

private theorem discard_pull (T : Op Y) : (discardDensity Y).pull T = amplify ℕ T := by
  apply ContinuousLinearMap.ext
  intro v
  change (ContinuousLinearMap.id ℂ (Idle Y ℕ)).adjoint (amplify ℕ T v) = _
  rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

private def liftTarget (ports : Split Out s.H Y) (τ : ℝ) : Iso Input (joint Y ℕ) :=
  let V := stack (fun n => pairWith ports (s.blank.vec n))
    (fun u => (blankSum ports s.blank u).summable)
    (fun u => (blankSum ports s.blank u).tsum_eq.le)
  let I : Iso Out (joint Y ℕ) :=
    { V.toLinearMap with
      norm_map' := fun u => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        exact (idleSquare (V u)).unique (blankSum ports s.blank u) }
  I.comp (targetIsometry x l r τ)

private theorem discard_flight (ports : Split Out s.H Y) {h : Path → Test} {wait : ℝ}
    (hn : Normalized s h wait) (T : Op Y) :
    (flightChannel ports hn).pull T = (process (discardDensity Y) (flightIsometry ports hn)).pull T := by
  simp only [process, ContinuousLinearMap.comp_apply, discard_pull]
  rfl

private theorem discard_target (ports : Split Out s.H Y) (τ : ℝ) (T : Op Y) :
    (targetChannel ports τ).pull T = (process (discardDensity Y) (liftTarget ports τ)).pull T := by
  apply operatorDiag
  intro u
  simp only [process, ContinuousLinearMap.comp_apply, discard_pull]
  let v := targetIsometry x l r τ u
  have ha := blankRead ports s.blank T v v
  have hb := lp.hasSum_inner (𝕜 := ℂ) (liftTarget ports τ u)
    (amplify ℕ T (liftTarget ports τ u))
  simp only [amplifyApply] at hb
  have hc := ha.unique hb
  change ⟪u, (targetChannel ports τ).pull T u⟫_ℂ = _
  simp only [targetChannel, process, ContinuousLinearMap.comp_apply]
  exact (sandwichEntry (targetIsometry x l r τ).toContinuousLinearMap
    ((partialExpectation ports s.blank).pull T) u u).trans
    (hc.trans (sandwichEntry (liftTarget ports τ).toContinuousLinearMap (amplify ℕ T) u u).symm)

private theorem path_norm_le {K : Hilbert} (D : Between Input K) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : ∀ i : Path, ‖D (ket i)‖ ≤ ζ) : ‖D‖ ≤ 2 * ζ := by
  let e : Path ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  let b := (EuclideanSpace.basisFun Path ℂ).reindex e
  have hb (j : Fin 4) : b j = ket (e.symm j) := by
    simp [b, ket]
  apply (norm_le_columns b D).trans
  unfold columnNorm
  have hs : (∑ j, ‖D (b j)‖ ^ 2) ≤ (2 * ζ) ^ 2 := calc
    _ ≤ ∑ _ : Fin 4, ζ ^ 2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hb j ▸ h (e.symm j)) 2
    _ = _ := by simp; ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩

/-- A bound on all four purified branch errors yields the complete channel
bound with every outcome and the same retained blank. -/
theorem error_of_columns (ports : Split Out s.H Y) {h : Path → Test} {wait ζ : ℝ}
    (hn : Normalized s h wait) (τ : ℝ) (hζ : 0 ≤ ζ)
    (columns : ∀ i : Path,
      (∑' n, ‖flightColumn ports h wait n (ket i) -
        ports.pair (target x l r τ i) (s.blank.vec n)‖ ^ 2) ≤ ζ ^ 2) :
    ErrorLE (flightChannel ports hn).pull (targetChannel ports τ).pull (4 * ζ) := by
  let A := flightIsometry ports hn
  let B := liftTarget ports τ
  have hbranch (i : Path) : ‖A (ket i) - B (ket i)‖ ≤ ζ := by
    apply (sq_le_sq₀ (norm_nonneg _) hζ).mp
    rw [← (idleSquare (A (ket i) - B (ket i))).tsum_eq]
    change (∑' n, ‖flightColumn ports h wait n (ket i) -
      ports.pair (targetIsometry x l r τ (ket i)) (s.blank.vec n)‖ ^ 2) ≤ ζ ^ 2
    rw [target_isometry_ket]
    exact columns i
  have hnorm : ‖A.toContinuousLinearMap - B.toContinuousLinearMap‖ ≤ 2 * ζ :=
    path_norm_le _ hζ hbranch
  refine ⟨process (discardDensity Y) A, process (discardDensity Y) B,
    fun T => ⟨discard_flight ports hn T, discard_target ports τ T⟩, ?_⟩
  exact (processedDistance _ _ _ _).trans
    ((mul_le_mul_of_nonneg_left hnorm zero_le_two).trans_eq (by ring))

private theorem left_mul (s : Canonical.Paths.Stored w R L) (A B : Op x.H) :
    s.J.left.pull (A * B) = s.J.left.pull A * s.J.left.pull B := by
  apply ContinuousLinearMap.ext_on s.J.full
  rintro _ ⟨u, v, rfl⟩
  simp only [mul_apply_eq_comp, s.J.first]

private def pulledExport (s : Canonical.Paths.Stored w R L) (a : Outcome) : Op s.H :=
  s.J.left.pull (exportOp w R L 1 1 a)

private theorem export_square (s : Canonical.Paths.Stored w R L) (u : s.H.E) :
    (∑ a, ‖pulledExport s a u‖ ^ 2) = ‖u‖ ^ 2 := by
  have he : (∑ a, (pulledExport s a).adjoint * pulledExport s a) = 1 := by
    simp only [pulledExport, ← pullAdjoint s.J.left.toOperation, ← left_mul, ← map_sum,
      export_total, s.J.left.total]
  have hv := congrArg (fun T : Op s.H => ⟪u, T u⟫_ℂ) he
  simpa only [sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hv

private def flagPair (ports : Split Out s.H Y) (a : Outcome) : s.H.E →ₗ[ℂ] Y.E where
  toFun v := ports.pair (ket a) v
  map_add' v u := by
    apply eqByTotal (pairTotal ports)
    intro p
    simp only [ports.inner, inner_add_right, mul_add]
  map_smul' α v := by
    apply eqByTotal (pairTotal ports)
    intro p
    simp only [RingHom.id_apply, ports.inner, inner_smul_right, mul_left_comm]

private theorem flag_square (ports : Split Out s.H Y) (z : Outcome → s.H.E) :
    ‖∑ a, flagPair ports a (z a)‖ ^ 2 = ∑ a, ‖z a‖ ^ 2 := by
  have he : ⟪∑ a, flagPair ports a (z a), ∑ a, flagPair ports a (z a)⟫_ℂ =
      ∑ a, ⟪z a, z a⟫_ℂ := by
    simp only [sum_inner, inner_sum, flagPair, LinearMap.coe_mk, AddHom.coe_mk, ports.inner,
      ket, EuclideanSpace.basisFun_inner]
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_mul]
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re he

private theorem flight_on_ket (ports : Split Out s.H Y) (h : Path → Test)
    (wait : ℝ) (i : Path) (n : ℕ) :
    flightColumn ports h wait n (ket i) = ∑ a, flagPair ports a (flight s h wait i a (s.blank.vec n)) := by
  change (∑ j : Path, outer (∑ a : Outcome, ports.pair (ket a)
      (flight s h wait j a (s.blank.vec n))) (ket j)) (ket i) = _
  simp only [sum_apply, outer, InnerProductSpace.rankOne_apply, ket,
    EuclideanSpace.basisFun_inner]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_smul, flagPair, ket]

/-- Full export at zero wait exactly translates back the noiseless load and
retains the reached blank in the successful outcome. -/
def ExportOnLoads (s : Canonical.Paths.Stored w R L) : Prop :=
  ∀ (i : Path) (a : Outcome) (n : ℕ),
    s.J.left.pull (exportOp w R L 1 1 a * unitaryOp (load w l r L 0 i)) (s.blank.vec n) =
      if a = (some i.1, some i.2) then s.blank.vec n else 0

/-- Residual before export after comparing the actual signed wait against
the target phase multiplying the noiseless loaded branch. -/
def waitResidual (s : Canonical.Paths.Stored w R L) (h : Path → Test) (wait τ : ℝ) (i : Path) :
    Op s.H :=
  s.J.left.pull (unitaryOp (x.wait wait) * unitaryOp (load w l r L h i)) -
    forward c.hbar τ (energy x l r i) • s.J.left.pull (unitaryOp (load w l r L 0 i))

private theorem column_residual (ports : Split Out s.H Y) (ready : ExportOnLoads s)
    (h : Path → Test) (wait τ : ℝ) (i : Path) (n : ℕ) :
    ‖flightColumn ports h wait n (ket i) - ports.pair (target x l r τ i) (s.blank.vec n)‖ ^ 2 =
      ‖waitResidual s h wait τ i (s.blank.vec n)‖ ^ 2 := by
  let u := s.J.left.pull (unitaryOp (x.wait wait) * unitaryOp (load w l r L h i)) (s.blank.vec n)
  let v := s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec n)
  let θ := forward c.hbar τ (energy x l r i)
  have hu (a : Outcome) : flight s h wait i a (s.blank.vec n) = pulledExport s a u := by
    simp only [flight, reading, pulledExport, u, mul_assoc, left_mul, mul_apply_eq_comp]
  have hv (a : Outcome) : pulledExport s a v =
      if a = (some i.1, some i.2) then s.blank.vec n else 0 := by
    simpa only [left_mul, pulledExport, v, mul_apply_eq_comp] using ready i a n
  have htarget : ports.pair (target x l r τ i) (s.blank.vec n) =
      ∑ a, flagPair ports a (θ • pulledExport s a v) := by
    rw [Finset.sum_eq_single (some i.1, some i.2)]
    · rw [hv, ite_eq_left rfl, map_smul]
      change pairWith ports (s.blank.vec n) (θ • ket (some i.1, some i.2)) =
        θ • pairWith ports (s.blank.vec n) (ket (some i.1, some i.2))
      rw [map_smul]
    · intro a _ ha
      rw [hv, ite_eq_right ha, smul_zero, map_zero]
    · simp
  rw [flight_on_ket, htarget, ← Finset.sum_sub_distrib]
  simp only [hu, ← map_sub, ← map_smul]
  rw [flag_square, export_square]
  rfl

/-- The reached wait residual supplies the full error, including erasures,
when the exact unwaited export is available on the same blank. -/
theorem error_of_wait_residual (ports : Split Out s.H Y) {h : Path → Test} {wait ζ : ℝ}
    (hn : Normalized s h wait) (ready : ExportOnLoads s) (τ : ℝ) (hζ : 0 ≤ ζ)
    (residual : ∀ i : Path,
      (∑' n, ‖waitResidual s h wait τ i (s.blank.vec n)‖ ^ 2) ≤ ζ ^ 2) :
    ErrorLE (flightChannel ports hn).pull (targetChannel ports τ).pull (4 * ζ) := by
  apply error_of_columns ports hn τ hζ
  intro i
  simpa only [column_residual ports ready] using residual i

/-- The actual and ideal comparisons on one output split, at the signed wait
used in the charged path trial. -/
theorem exists_comparison_of_wait_residual (s : Canonical.Paths.Stored w R L) {h : Path → Test}
    {b τ ζ : ℝ} (hn : Normalized s h (τ / L + b)) (ready : ExportOnLoads s) (hζ : 0 ≤ ζ)
    (residual : ∀ i : Path,
      (∑' n, ‖waitResidual s h (τ / L + b) τ i (s.blank.vec n)‖ ^ 2) ≤ ζ ^ 2) :
    ∃ (Y : Hilbert) (ports : Split Out s.H Y) (actual ideal : Channel Input Y),
      FlightLaw ports actual.pull h (τ / L + b) ∧ TargetLaw ports ideal.pull τ ∧
        ErrorLE actual.pull ideal.pull (4 * ζ) := by
  obtain ⟨Y, ⟨ports⟩⟩ := hasSplit Out s.H
  exact ⟨Y, ports, flightChannel ports hn, targetChannel ports τ,
    flight_channel_law ports hn, target_channel_law ports τ,
    error_of_wait_residual ports hn ready τ hζ residual⟩

end QG.Scalar.Laboratory.PathComparison
