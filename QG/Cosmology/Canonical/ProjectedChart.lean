import QG.Cosmology.Model.PlanarMeters

/-! The small elliptic branch on projected inputs. A sharp dyadic truncation uses the
Sobolev chart of Volume VI. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

def chartDeviation (f : Function3) :=
  MemLp f 6 volume ∧ ∀ i (r : List Axis), r.length ≤ 2 →
    MemLp (spatialDerivative (partialD f i) r) 2 volume

def auxiliaryBranch (f : ℝ → Function3) (s : ℝ) :=
  chartDeviation (f s) ∧ ∀ y, AnalyticAt ℝ (fun t => f t y) s

/-- These are representatives of the solved fields themselves. In
particular the Lie derivative of the shift and divergence of the speed
are spatial derivatives on the full radial branch. -/
structure SpatialAux (z : ScalarModel.DS.Aux) : Prop where
  factor : ∀ n : ℕ, ContDiff ℝ n z.ψ
  lapse : ∀ n : ℕ, ContDiff ℝ n z.lapse
  longitudinal : ∀ i (n : ℕ), ContDiff ℝ n (z.Y i)
  shift : ∀ i (n : ℕ), ContDiff ℝ n (z.V i)
  coefficient : ∀ i j (n : ℕ), ContDiff ℝ n (fun y => z.C y i j)
  speed : ∀ i j (n : ℕ), ContDiff ℝ n (fun y => z.speed y i j)

def smallSolution (e : ScalarModel.DS.Chart) (q v : Row) :=
  let z := fun s : ℝ => e.solve (s • q) (s • v)
  (z 0).ψ = 1 ∧ (z 0).lapse = 1 ∧ (z 0).Y = 0 ∧ (z 0).V = 0 ∧
  ∀ s ∈ Set.Icc (0:ℝ) 1,
    Solve (s • q) (s • v) (z s) ∧ SpatialAux (z s) ∧
    auxiliaryBranch (fun t => (z t).ψ - 1) s ∧
    auxiliaryBranch (fun t => (z t).lapse - 1) s ∧
    ∀ i, auxiliaryBranch (fun t => (z t).Y i) s ∧ auxiliaryBranch (fun t => (z t).V i) s

theorem smallSolution.solved {e : ScalarModel.DS.Chart} {q v : Row} (h : smallSolution e q v) :
    Solve q v (e.solve q v) := by
  simpa only [one_smul] using (h.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).1

theorem smallSolution.spatial {e : ScalarModel.DS.Chart} {q v : Row} (h : smallSolution e q v) :
    SpatialAux (e.solve q v) := by
  simpa only [one_smul] using (h.2.2.2.2 1 ⟨zero_le_one, le_rfl⟩).2.1

/-- The smooth homogeneous configuration domain. The first spatial
derivatives have two further derivatives in L². -/
def projectedConfiguration (q : Row) : Prop :=
  smooth q ∧ reduced q ∧ ∀ b, chartDeviation (q b)

/-- The smooth momentum domain of the same small elliptic chart. -/
def projectedMomentum (w : Row) : Prop :=
  smooth w ∧ reduced w ∧ ∀ b (r : List Axis), r.length ≤ 2 →
    MemLp (spatialDerivative (w b) r) 2 volume

theorem projectedConfiguration.integrableGradient {q : Row} (h : projectedConfiguration q) :
    Integrable (fun y => ∑ b, ∑ i, (partialD (q b) i y) ^ 2) := by
  refine integrable_finsetSum Finset.univ fun b _ =>
    integrable_finsetSum Finset.univ fun i _ => ?_
  have hd := (h.2.2 b).2 i [] (by simp)
  simpa only [spatialDerivative, List.foldr_nil] using hd.integrable_sq

theorem projectedMomentum.integrableSquare {w : Row} (h : projectedMomentum w) :
    Integrable (fun y => ∑ b, w b y * w b y) := by
  refine integrable_finsetSum Finset.univ fun b _ => ?_
  have hd := h.2.2 b [] (by simp)
  simpa only [spatialDerivative, List.foldr_nil, pow_two] using hd.integrable_sq

/-- The two sides of the weak Fourier identity are genuine pairings. -/
structure ProjectedAxis (f : Amp) (q : Row) : Prop where
  fourier : dualPair f q false
  pairing : ∀ b (h : Test), Integrable (fun y => h y * q b y)

structure ProjectedEnergy (e : ScalarModel.DS.Chart) (q w : Row) : Prop where
  configuration : projectedConfiguration q
  momentum : projectedMomentum w
  small : smallSolution e q w
  integral : Integrable (fun y =>
    kinetic q w (e.solve q w) y / (e.solve q w).ψ y ^ 7 -
      curvature q y * (e.solve q w).ψ y)

/-- Genuine directional derivatives of the energy and the solved
geometric fields. The perturbed energies use the same small branch. -/
structure ProjectedEnergyVariations (e : ScalarModel.DS.Chart) (q w : Row) : Prop where
  energy : ProjectedEnergy e q w
  configurationDerivative : derivativeRow (fun r => E e r w) q (e.dq q w)
  momentumDerivative : derivativeRow (E e q) w (e.dw q w)
  configurationPairing : ∀ h, test h → Integrable (fun y => ∑ b, h b y * e.dq q w b y)
  momentumPairing : ∀ k, test k → Integrable (fun y => ∑ b, k b y * e.dw q w b y)
  perturbations : ∀ h k, test h → test k →
    ∀ᶠ r in 𝓝 (0:ℝ), ProjectedEnergy e (q + r • h) (w + r • k)
  firstVariations : ∀ h k, test h → test k →
    let solvedAt := fun r : ℝ => e.solve (q + r • h) (w + r • k)
    ∀ y,
      (∀ i j, DifferentiableAt ℝ (fun r => spatial (q + r • h) (solvedAt r) y i j) 0 ∧
        DifferentiableAt ℝ (fun r => momentum (solvedAt r) y i j) 0) ∧
      DifferentiableAt ℝ (fun r => (solvedAt r).lapse y) 0 ∧
      ∀ i, DifferentiableAt ℝ (fun r => (solvedAt r).V i y) 0

/-- The shear primitive is evaluated on the static small chart, including
the low passes of the configurations used in its derivative. -/
structure ProjectedPrimitive (e : ScalarModel.DS.Chart) (b : ℝ) (q : Row) : Prop where
  staticEnergy : ProjectedEnergyVariations e q 0
  lowPass : ∀ l ∈ Set.uIcc 1 b, ProjectedEnergy e (e.f.pass l q) 0
  integral : IntervalIntegrable (fun l => e.f.ζ l * V e (e.f.pass l q)) volume 1 b
  perturbations : ∀ h, test h → ∀ᶠ r in 𝓝 (0:ℝ),
    let qr := q + r • h
    (∀ l ∈ Set.uIcc 1 b, ProjectedEnergy e (e.f.pass l qr) 0) ∧
      IntervalIntegrable (fun l => e.f.ζ l * V e (e.f.pass l qr)) volume 1 b
  pairing : ∀ h, test h → Integrable (fun y => ∑ i, h i y * (b • e.shear b q) i y)
  derivative : derivativeRow (ScalarModel.DS.primitive e b) q (b • e.shear b q)

/-- The sharp projected input uses the actual Fourier axes, full energy
and static small branch of one chart, with the physical shear of Q. -/
structure ProjectedPair (e : ScalarModel.DS.Chart) (u : ℝ) (v : Amp) : Prop where
  amplitude : Amplitude v
  frameEnergyIntegral : Integrable (fun k => ‖k‖ * sq v k)
  configuration : ProjectedAxis (framed e.f u v).1 (Q e u v)
  rawMomentum : ProjectedAxis (framed e.f u v).2 (Sigma e u v)
  rawMomentumDomain : projectedMomentum (Sigma e u v)
  fullEnergy : ProjectedEnergyVariations e (Q e u v) (W e u v)
  primitiveData : ProjectedPrimitive e (1-u)⁻¹ (Q e u v)

theorem ProjectedPair.solved {e : ScalarModel.DS.Chart} {u : ℝ} {v : Amp}
    (h : ProjectedPair e u v) : Solve (Q e u v) (W e u v) (ScalarModel.DS.solved e u v) :=
  h.fullEnergy.energy.small.solved

theorem ProjectedPair.shear {e : ScalarModel.DS.Chart} {u : ℝ} {v : Amp}
    (h : ProjectedPair e u v) :
    derivativeRow (ScalarModel.DS.primitive e (1-u)⁻¹) (Q e u v)
      (((1-u)⁻¹ : ℝ) • e.shear (1-u)⁻¹ (Q e u v)) :=
  h.primitiveData.derivative

theorem ProjectedPrimitive.shear_pair_at_one {e : ScalarModel.DS.Chart} {q h : Row}
    (chart : ProjectedPrimitive e 1 q) (testRow : test h) : pair h (e.shear 1 q) = 0 := by
  have trueDerivative : HasDerivAt (fun r : ℝ => ScalarModel.DS.primitive e 1 (q + r • h)) 0 0 := by
    simpa only [ScalarModel.DS.primitive, intervalIntegral.integral_same] using (hasDerivAt_const (0:ℝ) (0:ℝ))
  simpa only [one_smul] using (chart.derivative.2 h testRow).unique trueDerivative

theorem ProjectedPair.shear_pair_at_zero {e : ScalarModel.DS.Chart} {v : Amp} {h : Row}
    (chart : ProjectedPair e 0 v) (testRow : test h) :
    pair h (e.shear 1 (Q e 0 v)) = 0 := by
  have static : ProjectedPrimitive e 1 (Q e 0 v) := by
    simpa only [sub_zero, inv_one] using chart.primitiveData
  exact static.shear_pair_at_one testRow

end QG.Canonical.DS
