import QG.Canonical.StoredPaths

/-! Memory reset by independent Weyl rotations on the four paths. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Canonical.Gate
open QG.ScalarModel

variable {c : Constants} {x : Realized c} {l : Paths.Layout} {r L : ℝ}
variable {w : Field x} {R : Paths.Reset l r c}

private theorem resetVacuumNorm : ‖x.o‖ = 1 := by
  have h := congrArg Complex.re x.D.S.normalized
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
  change ‖x.o‖ ^ 2 = 1 at h
  nlinarith [norm_nonneg x.o]

def resetVacuum (x : Realized c) : State x.H :=
  Density.pure x.o resetVacuumNorm

def resetAngles : Set (Paths.Slot → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Icc (0 : ℝ) (Real.pi / 2)}

def resetEndpoint : Paths.Slot → ℝ := fun _ => Real.pi / 2

private theorem resetEndpoint_mem : resetEndpoint ∈ resetAngles := by
  intro i
  change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
  exact ⟨by positivity, le_rfl⟩

def RegularMemoryWeyl (s : Paths.Stored w R L) : Prop :=
  s.old 0 0 = LinearIsometryEquiv.refl ℂ s.memory.E ∧
  (∀ a b a' b',
    unitaryOp (s.old a b) * unitaryOp (s.old a' b') =
      QG.phase c.hbar (c.hbar * ∑ i, (b i * a' i - a i * b' i)) •
        unitaryOp (s.old (a + a') (b + b'))) ∧
  ∀ v : s.memory.E, Continuous fun p : (Paths.Slot → ℝ) × (Paths.Slot → ℝ) =>
    s.old p.1 p.2 v

def pairedWeyl (s : Paths.Stored w R L) (a b u v : Paths.Slot → ℝ) : Op s.H :=
  s.J.left.pull (unitaryOp (Paths.displacement w R L a b)) *
    s.J.right.pull (unitaryOp (s.old u v))

def RotatesResetWeyl (s : Paths.Stored w R L) (U : (Paths.Slot → ℝ) → Unitary s.H s.H) : Prop :=
  ∀ θ ∈ resetAngles, ∀ a b u v,
    pullOp (U θ) (pairedWeyl s a b u v) =
      pairedWeyl s
        (fun i => Real.cos (θ i) * a i + Real.sin (θ i) * u i)
        (fun i => Real.cos (θ i) * b i + Real.sin (θ i) * v i)
        (fun i => Real.cos (θ i) * u i - Real.sin (θ i) * a i)
        (fun i => Real.cos (θ i) * v i - Real.sin (θ i) * b i)

def FixesResetCommutant (s : Paths.Stored w R L) (U : (Paths.Slot → ℝ) → Unitary s.H s.H) :
    Prop :=
  ∀ θ ∈ resetAngles, ∀ C : Op x.H,
    (∀ a b, Commute C (unitaryOp (Paths.displacement w R L a b))) →
      pullOp (U θ) (s.J.left.pull C) = s.J.left.pull C

/-- Prepare the blank state from a vacuum field and fresh memory, charging the
unconditional field marginal at every choice of the four rotation angles. -/
def MemoryReset (s : Paths.Stored w R L) (B : ℝ) : Prop :=
  RegularMemoryWeyl s ∧
  ∃ (fresh : State s.memory) (start : State s.H) (U : (Paths.Slot → ℝ) → Unitary s.H s.H),
    (∀ a b, fresh.read (unitaryOp (s.old a b)) = Paths.resetValue R a b) ∧
    productState s.J (resetVacuum x) fresh start ∧
    (∀ v : s.H.E, ContinuousOn (fun θ => U θ v) resetAngles) ∧
    U 0 = LinearIsometryEquiv.refl ℂ s.H.E ∧
    FixesResetCommutant s U ∧ RotatesResetWeyl s U ∧
    Reduced (pullOp (U resetEndpoint)) start s.blank ∧
    ∀ θ ∈ resetAngles, ∃ ρ : State x.H,
      Reduced (pullOp (U θ) ∘ s.J.left.pull) start ρ ∧ MeanBound ρ x.D.energy (B / L)

private theorem displacementZero : unitaryOp (Paths.displacement w R L 0 0) = 1 := by
  have hdilate : dilate L (amplitude c.hbar 0) = amplitude c.hbar 0 := by
    funext k i
    cases i <;> simp [dilate, amplitude, fourierSlice, transform]
  unfold Paths.displacement
  simp only [Pi.zero_apply, zero_smul, add_zero, Finset.sum_const_zero]
  rw [hdilate, w.extend]
  apply ContinuousLinearMap.ext
  intro v
  exact x.C.zeroLabel v

private theorem resetVacuum_read (A : Op x.H) : (resetVacuum x).read A = ev x.o A := by
  classical
  simp [resetVacuum, Density.pure, Density.read, ev, apply_ite]

private theorem resetState_read_one {H : Hilbert} (ρ : State H) : ρ.read 1 = 1 := by
  have h : HasSum (fun j => ((‖ρ.vec j‖ ^ 2 : ℝ) : ℂ)) 1 := by
    simpa only [Complex.ofReal_one] using Complex.hasSum_ofReal.mpr ρ.trace_one
  simpa [Density.read, inner_self_eq_norm_sq_to_K] using h.tsum_eq

/-- At a full rotation, the memory reads the original field Weyl operators with positive sign. -/
theorem memoryReset_transfers (s : Paths.Stored w R L) {B : ℝ} (h : MemoryReset s B) :
    ∃ (start : State s.H) (U : (Paths.Slot → ℝ) → Unitary s.H s.H),
      Reduced (pullOp (U resetEndpoint)) start s.blank ∧
      ∀ a b, pullOp (U resetEndpoint) (s.J.right.pull (unitaryOp (s.old a b))) =
          s.J.left.pull (unitaryOp (Paths.displacement w R L a b)) ∧
        s.blank.read (s.J.right.pull (unitaryOp (s.old a b))) =
          ev x.o (unitaryOp (Paths.displacement w R L a b)) := by
  obtain ⟨hregular, fresh, start, U, _, hproduct, _, _, _, hrotation, hblank, _⟩ := h
  have hold : unitaryOp (s.old 0 0) = 1 := by
    rw [hregular.1]
    rfl
  refine ⟨start, U, hblank, fun a b => ?_⟩
  have hswap : pullOp (U resetEndpoint) (pairedWeyl s 0 0 a b) = pairedWeyl s a b 0 0 := by
    simpa [resetEndpoint, Pi.zero_def] using hrotation resetEndpoint resetEndpoint_mem 0 0 a b
  have hmemory : pullOp (U resetEndpoint) (s.J.right.pull (unitaryOp (s.old a b))) =
      s.J.left.pull (unitaryOp (Paths.displacement w R L a b)) := by
    simpa only [pairedWeyl, displacementZero, hold, s.J.left.total, s.J.right.total, one_mul,
      mul_one] using hswap
  refine ⟨hmemory, ?_⟩
  rw [hblank, hmemory]
  simpa [s.J.right.total, resetState_read_one fresh, resetVacuum_read] using
    hproduct (unitaryOp (Paths.displacement w R L a b)) (1 : Op s.memory)

end QG.Canonical.Gate
