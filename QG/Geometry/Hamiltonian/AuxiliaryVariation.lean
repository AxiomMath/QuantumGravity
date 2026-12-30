import QG.Geometry.Hamiltonian.GraphAction
import QG.Geometry.Hamiltonian.AmbientGenerator
import QG.Geometry.Hamiltonian.ReducedGenerator
import QG.Geometry.Hamiltonian.LongitudinalVariation

/-! Joint variation of (u,Y,n,V) at fixed TT data before imposing
the constraints or the gauge equations. All variations are in the
weighted spaces, with lapse ending at one. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

/-- Independent weighted variations in all four auxiliary fields. -/
def auxiliaryAction (c : Constants) {s : ℕ} (Z : FreeData s) (w : Unknown s × Unknown s) :=
  firstAction c (readData Z) (readPotential w.1) (readPotential w.2)

def solvedAuxiliary (c : Constants) (Z : FreeData 5) : Unknown 5 × Unknown 5 :=
  ((einsteinGerm c 5).solve Z, (einsteinGauge c 5).correction Z)

theorem auxiliary_analytic (c : Constants) (s : ℕ) :
    AnalyticAt ℝ (fun y : FreeData s × Unknown s × Unknown s =>
      auxiliaryAction c y.1 y.2) 0 ∧
    AnalyticAt ℝ (fun y : FreeData s × Unknown s × Unknown s =>
      potential c (readData y.1) (readPotential y.2.1) (readPotential y.2.2)) 0 := by
  let Z : FreeData s × Unknown s × Unknown s → FreeData s := Prod.fst
  let P := fun y : FreeData s × Unknown s × Unknown s => y.2.1
  let M := fun y : FreeData s × Unknown s × Unknown s => y.2.2
  have h := fieldBounds_of_analytic (Z := Z) (P := P) rfl rfl analyticAt_fst
    (analyticAt_fst.comp analyticAt_snd)
  have g := fieldBounds_of_analytic (Z := Z) (P := M) rfl rfl analyticAt_fst
    (analyticAt_snd.comp analyticAt_snd)
  have h₁ := firstDensity_decay h c (m := readPotential ∘ M) g.u g.Y
  have h₂ := h.hamiltonian_decay c (m := readPotential ∘ M) g.u.decay (fun i => (g.Y i).decay)
  exact ⟨(h₁.integral (by decide)).2, (h₂.integral (by decide)).2⟩

theorem readPotential_affine {s : ℕ} (p v : Unknown s) (t : ℝ) :
    readPotential (p + t • v) =
      ⟨(readPotential p).u + t • (readPotential v).u, (readPotential p).Y + t • (readPotential v).Y⟩ := by
  simp only [readPotential, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rfl

/-- The potential part of the first variation is minus this pairing.
The vector slot has a factor two from the symmetric gradient. -/
def gaugeDensity (c : Constants) (z : Fields) (p m v : Potentials) (x : Space3) : ℝ :=
  v.u x * gaugeTrace c z p (1 + m.u) m.Y x +
    2 * ∑ i, v.Y i x * gaugeShift c z p (1 + m.u) m.Y i x

structure ResidualBounds (c : Constants) (z : Fields) (p m : Potentials) : Prop where
  scalar : Falls 11 (SpatialSimilarity.scalarResidual c z p)
  vector (i : Axis) : Falls 11 (fun x => SpatialSimilarity.momentumResidual c z p x i)
  trace : Falls 11 (gaugeTrace c z p (1 + m.u) m.Y)
  shift (i : Axis) : Falls 11 (gaugeShift c z p (1 + m.u) m.Y i)
  velocity : RegularVelocity (generator c z p (1 + m.u) m.Y)

variable {c : Constants} {z : Fields} {p m : Potentials}

theorem ResidualBounds.local_integrable (h : ResidualBounds c z p m) (w : Unknown 5) :
    Integrable (localDensity c z p (readPotential w)) :=
  (((end_sob w.1).field.mul h.scalar).add
    (Falls.sum Finset.univ fun i _ => (end_sob (w.2 i)).field.mul (h.vector i))).integrable
      (by decide)

theorem ResidualBounds.multiplier_line {u : Unknown 5}
    (h : ResidualBounds c z p (readPotential u))
    (hi : Integrable (z.hamiltonianDensity c p (readPotential u))) (w : Unknown 5) :
    HasDerivAt (fun t : ℝ => potential c z p (readPotential (u + t • w)))
      (∫ x, localDensity c z p (readPotential w) x) 0 := by
  let A := z.hamiltonianDensity c p (readPotential u)
  let L := localDensity c z p (readPotential w)
  have hd : HasDerivAt (fun t : ℝ => (∫ x, A x) + t * ∫ x, L x) (∫ x, L x) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, L x)).const_add (∫ x, A x))
  apply hd.congr_of_eventuallyEq
  refine .of_forall fun t => ?_
  change (∫ x, z.hamiltonianDensity c p (readPotential (u + t • w)) x) =
    (∫ x, A x) + t * ∫ x, L x
  rw [← integral_const_mul, ← integral_add hi ((h.local_integrable w).const_mul t)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [readPotential_affine, Fields.hamiltonianDensity, localDensity, shiftDensity,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc t,
    ← Finset.mul_sum]
  ring

private theorem potential_pairing (c : Constants) (Z : FreeData 5) (p w : Unknown 5)
    (x : Space3) (X : Direction) :
    let d := direction c (fun _ => readData Z) (fun t : ℝ => readPotential (p + t • w)) x
    pairing X d = dot3 X.metric (longitudinalAt (readPotential w).Y x) -
      (readPotential w).u x * X.momentum.trace := by
  intro d
  have e : freeDirection c (readData (0 : FreeData 5)) x = ⟨0,0,0,0⟩ := by
    have h : (Matrix.of fun _ _ : Axis => (0 : ℝ)) = 0 := rfl
    simp [freeDirection, readData, h]
  have h := data_direction c (hasDerivAt_const (0 : ℝ) Z) (pair_derivative p w) x
  dsimp only [Function.comp_def] at h
  rw [e] at h
  dsimp only [d]
  have hz : dot3 X.momentum ((readPotential w).u x • (1 : Mat3)) =
      (readPotential w).u x * X.momentum.trace := by
    rw [dot3_comm, dot3_scale, dot3_comm, trace_pair]
  rw [pairing, h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [zero_add, hz, mul_zero, add_zero, sub_zero]

theorem ResidualBounds.potential_integral {Z : FreeData 5} {u : Unknown 5}
    (h : ResidualBounds c (readData Z) (readPotential u) m)
    (hs : Symmetric c (readData Z) (readPotential u)) (v : Unknown 5) :
    let z := readData Z
    let p := readPotential u
    let X := generator c z p (1 + m.u) m.Y
    let d := direction c (fun _ => z) (fun t : ℝ => readPotential (u + t • v))
    Integrable (gaugeDensity c z p m (readPotential v)) ∧
      (∫ x, pairing (X x) (d x)) = -(∫ x, gaugeDensity c z p m (readPotential v) x) := by
  intro z p X d
  have hd (i : Axis) : Falls 11 (fun x => ∑ j,
      partialD (fun y => traceFree (X y).metric i j) j x) := by
    simp only [X, metric_div]
    exact h.shift i
  obtain ⟨hL, hV, he⟩ := longitudinal_ibp h.velocity (velocity_symmetric hs _ _) hd
    (Y := (readPotential v).Y) (fun i => end_sob (v.2 i))
  have ht : Integrable (fun x => (readPotential v).u x * gaugeTrace c z p (1 + m.u) m.Y x) :=
    ((end_sob v.1).field.mul h.trace).integrable (by decide)
  simp only [metric_div] at hV he
  refine ⟨ht.fun_add (hV.const_mul 2), ?_⟩
  have hp (x : Space3) : pairing (X x) (d x) =
      dot3 (X x).metric (longitudinalAt (readPotential v).Y x) -
        (readPotential v).u x * gaugeTrace c z p (1 + m.u) m.Y x := by
    rw [potential_pairing c Z u v x (X x), show (X x).momentum.trace = _ from momentum_trace ..]
  rw [funext hp, integral_sub hL ht, he]
  unfold gaugeDensity
  rw [integral_add ht (hV.const_mul 2), integral_const_mul]
  ring

end QG.Geometry.Hamiltonian
