import QG.Scalar.Measurements.Area.Traces.Evolution
import QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight

/-! Extend the marked free variation of FlatMarkFlight from label data to every smooth
energy ray. Use the local equality of the canonical lift with the analytic Einstein
stationary graph along this ray. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Area.Sky
open ScalarModel Boson
open QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

open private spatialValue assembledSlice_apply freeAssembledTangent_hasDerivAt from
  QG.Scalar.Fields.Slices.PhysicalSliceDual

open private canonical_ray_stationary_slab from QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalMetric
open private flat_freeMetric_eq from QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight

variable {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)

private theorem flight_parameters {v : Amp} (hv : SmoothEnergy v) (t : ℝ) :
    let f := fun a : ℝ => e.flow (a • v) t
    f 0 =ᵐ[volume] 0 ∧ SmoothEnergy (f 0) ∧
      (∀ᶠ a : ℝ in 𝓝 0, SmoothEnergy (f a)) ∧
      HasDerivAt (coordinates 2 ∘ f) (coordinates 2 (freeFlight t v)) 0 := by
  let δ := min e.small (e.time / (1 + |t|))
  have hden : 0 < 1 + |t| := by positivity
  have hδ : δ ∈ Ioc (0 : ℝ) e.small :=
    ⟨lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hden), min_le_left _ _⟩
  have ht : |t| ≤ e.time / δ := by
    have hg := (le_div_iff₀ hden).mp (min_le_right e.small (e.time / (1 + |t|)))
    exact (le_div_iff₀ hδ.1).mpr (by nlinarith only [hg, hδ.1])
  have hz : xNorm 6 ((0 : ℝ) • v) ≤ δ := by simpa using hδ.1.le
  obtain ⟨N⟩ := familyBuffer e isOpen_univ (mem_univ (0 : ℝ)) (smoothFamily_ray hv) hz hδ
  have hfirst : HasDerivAt (coordinates 2 ∘ fun a : ℝ => a • v) (coordinates 2 v) 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates 2 v))
    simp only [one_smul] at hd
    exact hd.congr_of_eventuallyEq (.of_forall fun a => (coordinates_smul a (hv 2)))
  have hzero : e.flow ((0 : ℝ) • v) t =ᵐ[volume] 0 :=
    ((e.evolution (0 • v) δ (fun m => x_smul 0 (hv m)) hz hδ).2.1 _
      (zero_development e (by simp) _) _ ht).symm
  have hsmooth {a : ℝ} (ha : a ∈ N.domain) : SmoothEnergy (e.flow (a • v) t) :=
    ((N.equation a ha).2.2.1.2 t (Ioo_subset_Icc_self (N.publicTime ht))).2.1
  have hnear : ∀ᶠ a : ℝ in 𝓝 0, SmoothEnergy (e.flow (a • v) t) :=
    (show ∀ᶠ a : ℝ in 𝓝 0, a ∈ N.domain from N.openDomain.mem_nhds N.centre).mono
      fun _ ha => hsmooth ha
  have h := buffered_wait_first e N hδ hz (by simp) (hv 2) hfirst ht
  exact ⟨hzero,hsmooth N.centre,hnear,h⟩

/-- The derivative of the actual scalar field at an arbitrary signed date
is the scalar slot of the same free energy flight. -/
theorem scalar_deriv {v : Amp} (hv : SmoothEnergy v) (p : Four) :
    HasDerivAt (fun a : ℝ => scalarPath (e.flow (a • v)) p)
      (position (freeFlight p.1 v) sc p.2) 0 := by
  obtain ⟨_, _, hnear, hd⟩ := flight_parameters e hv p.1
  have hv := freeFlight_X p.1 (hv 2)
  let P := positionEvaluation 2 sc p.2
  have h := P.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [positionEvaluation_eq le_rfl hv] at h
  apply h.congr_of_eventuallyEq
  exact hnear.mono fun a ha => (positionEvaluation_eq le_rfl (ha 2) sc p.2).symm

/-- On the actual stationary Einstein lift the constrained directions
have zero first variation at vacuum. The remaining derivative is the
literal spatial TT free flight, with the original normalization. -/
theorem metric_deriv {v : Amp} (hv : SmoothEnergy v) (p : Four) :
    HasDerivAt (fun a : ℝ => metricPath c e.lift (e.flow (a • v)) p)
      (Fin.cases (fun _ => 0)
        (fun i => Fin.cases 0 fun j => c.kappa * position (freeFlight p.1 v)
          (tt i j) p.2) |> Matrix.of) 0 := by
  let B := einsteinStationary c
  let w := freeFlight p.1 v
  have hw : SmoothEnergy w := fun m => freeFlight_X p.1 (hv m)
  obtain ⟨A,hA,h₀,_,hB⟩ := canonical_ray_stationary_slab e hv
    (M := |p.1| + 1) (by positivity)
  have hp : p.1 ∈ Ioo (-(|p.1|+1)) (|p.1|+1) :=
    abs_lt.mp (lt_add_of_pos_right _ zero_lt_one)
  let f := fun a : ℝ => e.flow (a • v) p.1
  let P := coordinates 2 ∘ f
  let U : FieldInput := (coordinates 2 w,0)
  let X : ℝ → FieldInput := fun a => (P a, B.w (P a))
  obtain ⟨hzero, hzeroS, hnear, hd⟩ := flight_parameters e hv p.1
  have hP₀ : P 0 = 0 :=
    (QG.Canonical.SmallBranch.coordinates_congr (hzeroS 2) (x_zero 2) hzero).trans
      (coordinates_zero 2)
  have hgraph : HasFDerivAt B.w (0 : Phase →L[ℝ] Auxiliary 2) (P 0) := by
    rw [hP₀]
    exact B.graph_flat
  have hX : HasDerivAt X U 0 := by
    exact hd.prodMk (by simpa only [Function.comp_def, zero_apply] using
      hgraph.comp_hasDerivAt 0 hd)
  have hX₀ : X 0 = 0 := by simp [X, hP₀, B.graph_zero]
  have hmetric (i j : Index) :
      HasDerivAt (fun a => assembledSlice c (X a) i j)
        (freeAssembledTangent c 0 U.1 i j) 0 := by
    have hA : DifferentiableAt ℝ (fun w => assembledSlice c w i j) (X 0) :=
      ((assembledSlice_contDiff c i j).differentiable (by simp)) _
    have hM := hA.hasFDerivAt.comp_hasDerivAt 0 hX
    rw [hX₀] at hM
    have hL : HasDerivAt (fun a : ℝ => a • U) U 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const U
    have hA₀ : DifferentiableAt ℝ (fun w => assembledSlice c w i j) ((0 : ℝ) • U) := by
      exact ((assembledSlice_contDiff c i j).differentiable (by simp)) _
    have hD := hA₀.hasFDerivAt.comp_hasDerivAt 0 hL
    simp only [zero_smul] at hD
    rw [hD.unique (by simpa only [zero_add, Function.comp_def, U] using
      freeAssembledTangent_hasDerivAt c 0 U.1 i j)]
      at hM
    exact hM
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let E := BoundedContinuousFunction.evalCLM ℝ p.2 (α := Space3) (β := ℝ)
  have h := E.hasFDerivAt.comp_hasDerivAt 0 (hmetric i j)
  have hfree : E (freeAssembledTangent c 0 U.1 i j) =
      Fin.cases (fun _ => (0 : ℝ))
        (fun i => Fin.cases 0 fun j => c.kappa * position w (tt i j) p.2) i j := by
    have hvac (j : Axis) : sliceShift (0 : FieldInput) j = 0 :=
      (spatialValue (shiftInput j)).map_zero
    have hb (i : Axis) : freeShiftTangent c 0 U.1 i = 0 := by
      simp [freeShiftTangent, hvac]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [freeAssembledTangent, hb, E, U, flat_freeMetric_eq w hw]
  rw [hfree] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hnear,hA.mem_nhds h₀] with a ha hA'
  change liftMetric c (f a) (e.lift (f a)) p.2 i j = assembledSlice c (X a) i j p.2
  rw [assembledSlice_apply]
  have heval : fieldValues c (X a) p.2 =
      baseDensityValues c (f a) (realizeAux (B.w (P a))) p.2 :=
    fieldValues_eq_baseDensityValues c ha _ _
  have hLift : B.lift (f a) = e.lift (f a) := (hB (a,p.1) ⟨hA',hp⟩).2
  rw [heval, ← hLift]
  rfl

end QG.Scalar.Measurements.Area.Sky
