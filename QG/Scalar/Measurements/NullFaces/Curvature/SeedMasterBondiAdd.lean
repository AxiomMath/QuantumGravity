import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterProjectionAdd

/-! The action-normalized fields are additive on regular positive spheres,
before choosing a Green pair or its Bondi displacement. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null
open private seedMaster_project_add projected_regular
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterProjectionAdd
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

private theorem projection_radial_add {f g h : QuotientPoint → ℝ}
    (he : f =ᶠ[𝓝 a] g+h) (hg : DifferentiableAt ℝ g a) (hh : DifferentiableAt ℝ h a) :
    radialSliceDeriv f a = radialSliceDeriv g a + radialSliceDeriv h a := by
  rw [seedMasterReduced_radial_congr he]
  have ht : DifferentiableAt ℝ (fun r : ℝ => (a.1,r)) a.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact deriv_add (hg.comp a.2 ht) (hh.comp a.2 ht)

private theorem evenColumn_add (P : SeedDiamondRawInputs e z τ b) (positive : Bool)
    (j : ModeIndex) {f g h : SeedMasterAmplitude}
    (hx : f.shear a = g.shear a + h.shear a)
    (hψ : f.scalar a = g.scalar a + h.scalar a)
    (hU : f.shift a = g.shift a + h.shift a)
    (hℓ : f.lapse a = g.lapse a + h.lapse a)
    (hw : f.clock a = g.clock a + h.clock a)
    (hd : radialSliceDeriv f.shift a = radialSliceDeriv g.shift a + radialSliceDeriv h.shift a) :
    f.evenColumn P positive j a = g.evenColumn P positive j a + h.evenColumn P positive j a := by
  let X (v : SeedMasterAmplitude) := seedMasterReducedH c (angular j) v.shear v.scalar
  let N (v : SeedMasterAmplitude) := seedMasterReducedMomentum P (angular j)
    v.shear v.scalar v.shift v.lapse v.clock
  have hX : X f a = X g a + X h a := by
    funext i
    fin_cases i <;> simp [X,seedMasterReducedH,hx,hψ,mul_add]
  have hN : N f a = N g a + N h a := by
    funext i
    fin_cases i <;>
      simp [N,seedMasterReducedMomentum,seedMasterReducedH,seedMasterReducedQ,hx,hψ,hℓ,hw,hU,hd] <;>
      ring
  unfold SeedMasterAmplitude.evenColumn
  split
  · funext i
    fin_cases i <;> simp [hψ,mul_add]
  split
  · funext i
    fin_cases i <;> simp [seedMasterMonopoleMomentum,hψ,hℓ,hw]
    ring
  change seedMasterTransform P (angular j) (X f) (N f) a =
    seedMasterTransform P (angular j) (X g) (N g) a + seedMasterTransform P (angular j) (X h) (N h) a
  simp only [seedMasterTransform,seedMasterOrbit,hX,hN,Matrix.mulVec_add]
  abel

/-- The derivative of the projected shift uses regularity on the whole
sphere and equality of the projected germs on nearby spheres. -/
theorem seedMasterBondiWave_add (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) (H : Harmonics) (j : ModeIndex) :
    let d := P.realize hχ hz
    a ∈ d.patch → seedMasterRegularSphere d v a → seedMasterRegularSphere d w a →
    seedMasterBondiWave P hχ hz positive H (v+w) j a =
      seedMasterBondiWave P hχ hz positive H v j a + seedMasterBondiWave P hχ hz positive H w j a := by
  intro d ha hv hw
  let u := SeedMasterAmplitude.project d H j
  let o (m : Source) := seedMasterReadOddShift d H j m.1
  have hNear : ∀ᶠ q in 𝓝 a,
      (u (v+w)).shift q = (u v).shift q + (u w).shift q ∧ o (v+w) q = o v q + o w q := by
    filter_upwards [d.chart.1.mem_nhds ha,hv.eventually ha,hw.eventually ha] with q hq hvq hwq
    obtain ⟨_,_,he,_,_,ho⟩ := seedMaster_project_add P hχ hz H j hq hvq hwq
    exact ⟨he,ho⟩
  obtain ⟨_,_,_,_,_,_,hU,hO⟩ := projected_regular P hχ hz H j ha hv
  obtain ⟨_,_,_,_,_,_,kU,kO⟩ := projected_regular P hχ hz H j ha hw
  unfold seedMasterBondiWave
  split
  · have he : o (v+w) =ᶠ[𝓝 a] o v + o w := hNear.mono fun _ h => h.2
    have hd := projection_radial_add he hO kO
    dsimp only [o,d] at hd
    simp only [seedMasterOddField,seedMasterOddQ,hd]
    ring
  obtain ⟨hx,hψ,he,hℓ,hw',_⟩ := seedMaster_project_add P hχ hz H j ha hv hw
  have hEq : (u (v+w)).shift =ᶠ[𝓝 a] (u v).shift + (u w).shift := hNear.mono fun _ h => h.1
  have hCol := evenColumn_add P positive j hx hψ he hℓ hw' (projection_radial_add hEq hU kU)
  dsimp only
  rw [hCol,Pi.add_apply,add_div]

end QG.Scalar.Measurements.Stations
