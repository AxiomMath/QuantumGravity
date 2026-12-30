import QG.Scalar.Integration.Placement.RegisteredFixedCopy

/-! One fixed-body estimate for every later moving reserve. The
threshold and graph constant are independent of the assignment,
the binding chains, both operating records and both cut plans. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Binding (radiusCalibration)
open private fixedRows_decompose fixedHead_idempotent from
  QG.Scalar.Fields.Probes.Moments.ResponseFixedHeadInversePrice
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants} {j : ℕ} {K : ℝ} {axes : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws axes m}
    {o : OperatingData completedHilbert} {C τ : ℝ}
    {R : RegisteredMovingReserve F p o j C τ}

/-- First select the lower index on the pre-fit Fock space. Each
installed reserve at or above that index already includes the other
floor required for carrier separation. -/
def Floor (c : Constants) (j : ℕ) (K : ℝ) : Prop :=
  ∀ {axes : WeightedAxes} {m : ℕ → ℕ} {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert} {C τ : ℝ}
    {R : RegisteredMovingReserve F p o j C τ} (D : R.BindingData) {u y : completedHilbert.E},
    Graph ((completedSectors.fock c.hbar).energy.power (23/15)) u y →
    Mixed c (D.marker.fixed (F.binding.map.symm u)) (K * ‖y‖)

/-- Sum the two orthogonal row copies with the uniform pre-installation price. -/
theorem floor_of_binding (hK : 1 ≤ K) (hRows : Rows c j K)
    (M : Body.Assignment (registeredFactors F p o) radiusCalibration) (b : Binding M)
    (hf : max 1024 j ≤ M.first)
    (hEnclosure : QG.Scalar.Binding.GlobalRowSpans.SectionEnergyEnclosure radiusCalibration (finalCut F p o)
      (radiusCalibration.κ ^ (-8 / 3 : ℝ)) j)
    {u y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) u y) :
    Mixed c (M.fixed (F.binding.map.symm u)) (4*K*(4/c.mass)^(23/15 : ℝ)*‖y‖) := by
  let B := (4/c.mass) ^ (23/15 : ℝ)
  let v : completedHilbert.E := M.fixed (F.binding.map.symm u)
  let A := b.compression
  let w (b : Bool) (i : ℕ) : completedHilbert.E := A.row i b (A.fixed i v)
  obtain ⟨hs, hp⟩ := copy_of_binding hK hRows M b hf hEnclosure false hy
  obtain ⟨ht, hq⟩ := copy_of_binding hK hRows M b hf hEnclosure true hy
  change Summable (w false) at hs
  change Summable (w true) at ht
  have hv : M.fixed v = v := fixedHead_idempotent (M := M) (F.binding.map.symm u)
  have hsum : (∑' i, w false i) + (∑' i, w true i) = v := by
    rw [← hs.tsum_add ht]
    have he (i : ℕ) : w false i + w true i = A.fixed i v := fixedRows_decompose A i v
    simp_rw [he]
    exact (A.fixedSum v).tsum_eq.trans hv
  have hboth : Mixed c ((∑' i, w false i) + (∑' i, w true i))
      (2*K*(B*‖y‖) + 2*K*(B*‖y‖)) := hp.add hq
  rw [hsum] at hboth
  exact hboth.mono (le_of_eq (by ring))

theorem eventually_floor (c : Constants) :
    ∃ K > (0 : ℝ), ∀ᶠ j in atTop, Floor c j K := by
  obtain ⟨L, hL, h⟩ := rows c
  let B := (4/c.mass) ^ (23/15 : ℝ)
  have hB : 0 < B := by unfold B; positivity [mass_pos c]
  have hl := zero_lt_one.trans_le hL
  refine ⟨4*L*B, by positivity, h.mono ?_⟩
  intro j hj axes m F p o C τ R D u y hy
  exact floor_of_binding hL hj D.marker D.binding le_rfl R.enclosure hy

private theorem fixes {x : Realized c} {f : Factors x} {b : Radius} {d : Body.Calibration b}
    (M : Body.Assignment f d) (v : x.H.E) :
    f.emission.symm (f.occupied.symm (f.clockRotation (M.fixed v))) = M.fixed v := by
  obtain ⟨ho, he⟩ := M.unmoved v
  have h : f.clockRotation.symm (f.occupied (f.emission (M.fixed v))) = f.occupied (M.fixed v) :=
    f.binding.injective (f.placement.injective (f.regular.injective (f.particle.injective he)))
  rw [ho] at h
  rw [← f.clockRotation.symm_apply_eq.mp h, f.occupied.symm_apply_apply, f.emission.symm_apply_apply]

/-- The actual fixed component bypasses the three terminal factors.
The residual keeps their order and the sign of the clock. -/
theorem split_of_marker (M : Body.Assignment (registeredFactors F p o) radiusCalibration)
    (u : completedHilbert.E) :
    let a : completedHilbert.E := F.binding.map.symm (F.placement.map.symm
      (F.regular.map.symm (F.particle.map.symm u)))
    let v : completedHilbert.E := M.fixed a
    let rest : completedHilbert.E := F.emission.map.symm
      (F.occupied.map.symm (F.clockRotation.map (a-v)))
    (finalCut F p o).J.symm u = v + rest := by
  intro a v rest
  let U : Unitary completedHilbert completedHilbert :=
    (F.clockRotation.map.trans F.occupied.map.symm).trans F.emission.map.symm
  have h : U v = v := fixes M a
  change U a = v + U (a-v)
  rw [map_sub, h, add_sub_cancel]

theorem split (D : R.BindingData) (u : completedHilbert.E) :
    let a : completedHilbert.E := F.binding.map.symm (F.placement.map.symm
      (F.regular.map.symm (F.particle.map.symm u)))
    let v : completedHilbert.E := D.marker.fixed a
    let rest : completedHilbert.E := F.emission.map.symm
      (F.occupied.map.symm (F.clockRotation.map (a-v)))
    (finalCut F p o).J.symm u = v + rest :=
  split_of_marker D.marker u

end QG.Scalar.Integration.RegisteredHead
