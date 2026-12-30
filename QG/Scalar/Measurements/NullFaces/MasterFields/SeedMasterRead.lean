import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedSphere
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative

/-! Projection of the on-chart scalar equation for the moved signed Green pair. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative
open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Scalar harmonic read at an arbitrary point of the quotient chart. -/
def seedMasterReadScalar (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (ψ : Function4) (a : QuotientPoint) : ℝ :=
  readScalar H j (fun n => seedSphereScalar D ψ (a,n))

/-- Clock harmonic read at an arbitrary point of the quotient chart. -/
def seedMasterReadClock (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (a : QuotientPoint) : ℝ :=
  readScalar H j (fun n => seedRicciClock D v (a,n))

/-- Normalized longitudinal shift read at an arbitrary point of the quotient chart. -/
def seedMasterReadShift (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, seedSphereShiftRead D H j v (a,n.val) ∂solid) / (a.2^2 * angular j)

theorem seedMasterReadScalar_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (ψ : Function4) (r : ℝ) :
    seedMasterReadScalar D H j ψ (0,r) = seedProjectedScalar D H j ψ r := rfl

theorem seedMasterReadClock_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0) (hk : D.k (0,r) ≠ 0)
    (hL : ∀ n : Angle, ContinuousAt (fun n => seedRicciLapse D v ((0,r),n)) n.val)
    (hW : ∀ n : Angle, ContinuousAt (fun n => seedRicciClock D v ((0,r),n)) n.val) :
    seedMasterReadClock D H j v (0,r) = seedProjectedClock D H j v r := by
  let a : QuotientPoint := (0,r)
  let k := D.k a
  let V := D.V a
  let L (n : Space3) := seedRicciLapse D v (a,n)
  let W (n : Space3) := seedRicciClock D v (a,n)
  let C (n : Space3) := metricPair (v (radialMap D.q a n))
    (polarFrame D.q a n (1,0) 0) (polarFrame D.q a n (1,0) 0)
  have hClock : W = fun n => (-r/k)*C n + (-V)*L n := by
    funext n
    simp only [W,seedRicciClock,C,L,V,k,a]
    ring
  have hRaw : C = fun n => (W n + V*L n)/(-r/k) := by
    funext n
    rw [hClock]
    dsimp only
    field_simp [hr,hk,k,a]
    ring
  have hC (n : Angle) : ContinuousAt C n.val := by
    rw [hRaw]
    exact ((hW n).add ((hL n).const_mul V)).div_const _
  change readScalar H j W = _
  rw [hClock, flatRicci_readScalar_linear H j hC hL]
  change (-r/k)*readScalar H j C + (-V)*readScalar H j L =
    -r*readScalar H j C/k - V*readScalar H j L
  ring

theorem seedMasterReadShift_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) :
    seedMasterReadShift D H j v (0,r) = seedProjectedShift D H j v r :=
  (seedProjectedShift_eq D H j v r).symm

private def seedMasterRead_project (H : Harmonics) (j : ModeIndex)
    (F : QuotientPoint × Space3 → ℝ) (q : QuotientPoint) : ℝ :=
  readScalar H j (fun n => F (q,n))

private def seedMasterRead_jet (F : QuotientPoint × Space3 → ℝ) (d : QuotientPoint)
    (p : QuotientPoint × Space3) : ℝ :=
  fderiv ℝ F p (d,0)

private theorem seedMasterRead_ray_hasDerivAt {F : QuotientPoint × Space3 → ℝ}
    {n : Space3} {line : ℝ → QuotientPoint} {t : ℝ} {d : QuotientPoint}
    (hF : DifferentiableAt ℝ F (line t,n)) (hLine : HasDerivAt line d t) :
    HasDerivAt (fun s => F (line s,n)) (seedMasterRead_jet F d (line t,n)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t (hLine.prodMk (hasDerivAt_const t n))

private theorem seedMasterRead_project_deriv (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {line : ℝ → QuotientPoint} {t : ℝ}
    {d : QuotientPoint} (hLine : HasDerivAt line d t)
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (line t,n.val)) :
    deriv (fun s => seedMasterRead_project H j F (line s)) t =
      seedMasterRead_project H j (seedMasterRead_jet F d) (line t) := by
  let G (p : QuotientPoint × Space3) := F p * H.atMode j p.2
  let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let L (n : Angle) := (fderiv ℝ G (line t,n.val)).comp J
  have hG (n : Angle) : ContDiffAt ℝ 1 G (line t,n.val) :=
    (hF n).mul ((H.smooth j.degree j.component 1).contDiffAt.comp _ contDiffAt_snd)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have hC : Continuous L := continuous_iff_continuousAt.mpr fun n => by
    have hAt : ContinuousAt (fun p => (fderiv ℝ G p).comp J) (line t,n.val) :=
      (((hG n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const).continuousAt
    exact hAt.comp (f := fun w : Angle => (line t,w.val))
      (continuous_const.prodMk continuous_subtype_val).continuousAt
  have hI : Integrable L solid :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ((flatFaceSolid_hasFDerivAt hG).comp_hasDerivAt t hLine).deriv
  change deriv (fun s => seedMasterRead_project H j F (line s)) t =
      (∫ n : Angle, L n ∂solid) d at h
  rw [h,ContinuousLinearMap.integral_apply hI]
  refine integral_congr_ae (.of_forall fun n => ?_)
  exact (seedMasterRead_ray_hasDerivAt (hG n).differentiableAt_one hLine).unique
    ((seedMasterRead_ray_hasDerivAt (hF n).differentiableAt_one hLine).mul_const (H.atMode j n.val))

private theorem seedMasterRead_project_radial (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {q : QuotientPoint}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (q,n.val)) :
    radialSliceDeriv (seedMasterRead_project H j F) q =
      seedMasterRead_project H j (seedMasterRead_jet F (0,1)) q :=
  seedMasterRead_project_deriv H j
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)) hF

private theorem seedMasterRead_project_angular (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {q : QuotientPoint}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (q,n.val)) :
    angularSliceDeriv (seedMasterRead_project H j F) q =
      seedMasterRead_project H j (seedMasterRead_jet F (1,0)) q :=
  seedMasterRead_project_deriv H j
    ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)) hF

private theorem seedMasterRead_project_mul (H : Harmonics) (j : ModeIndex)
    (g : QuotientPoint → ℝ) (F : QuotientPoint × Space3 → ℝ) (q : QuotientPoint) :
    seedMasterRead_project H j (fun p => g p.1 * F p) q =
      g q * seedMasterRead_project H j F q := by
  unfold seedMasterRead_project readScalar
  simp only [mul_assoc, integral_const_mul]

private theorem seedMasterRead_radial_ray_germ {F G : QuotientPoint × Space3 → ℝ}
    {a : QuotientPoint} {n : Space3} {U : Set QuotientPoint} (hU : U ∈ 𝓝 a)
    (hG : ContDiffAt ℝ 1 G (a,n))
    (hRay : ∀ q ∈ U, F (q,n) = G (q,n)) :
    radialSliceDeriv (fun q => F (q,n)) a = seedMasterRead_jet G (0,1) (a,n) := by
  have hNear : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU
  have hEq : (fun s => F ((a.1,s),n)) =ᶠ[𝓝 a.2] fun s => G ((a.1,s),n) :=
    hNear.mono fun s hs => hRay (a.1,s) hs
  exact hEq.deriv_eq.trans
    (seedMasterRead_ray_hasDerivAt hG.differentiableAt_one
      ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))).deriv

private theorem seedMasterRead_radial_germ (H : Harmonics) (j : ModeIndex)
    {G : QuotientPoint × Space3 → ℝ} {f : QuotientPoint → ℝ}
    {a : QuotientPoint} {U : Set QuotientPoint} (hU : U ∈ 𝓝 a)
    (hG : ∀ n : Angle, ContDiffAt ℝ 1 G (a,n.val))
    (hRead : ∀ q ∈ U, f q = seedMasterRead_project H j G q) :
    radialSliceDeriv f a = seedMasterRead_project H j (seedMasterRead_jet G (0,1)) a := by
  have hNear : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU
  have hEq : (fun s => f (a.1,s)) =ᶠ[𝓝 a.2]
      fun s => seedMasterRead_project H j G (a.1,s) :=
    hNear.mono fun s hs => hRead (a.1,s) hs
  exact hEq.deriv_eq.trans (seedMasterRead_project_radial H j hG)

/-- The unprojected scalar equation implies the equation for every scalar harmonic
on the same signed Green pair and at the same point of the quotient chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterRead
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {a : QuotientPoint}, a ∈ D.patch →
        (∀ {n : Space3}, ‖n‖ = 1 →
          let ψ (q : QuotientPoint) := v.2 (radialMap D.q q n)
          let w (q : QuotientPoint) := seedRicciClock D v.1 (q,n)
          let ψSphere (y : Space3) := v.2 (radialMap D.q a y)
          let m (i : Axis) (y : Space3) := seedSphereShift D v.1 i (a,y)
          2 * a.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) a =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv ψ q) a +
            D.k a * flatFaceSphereDiv (fun i => flatFaceSpherePartial ψSphere i) n +
            radialSliceDeriv (fun q => q.2 * w q * radialSliceDeriv D.φ q) a -
            radialSliceDeriv D.φ a * flatFaceSphereDiv m n) →
        ∀ (H : Harmonics) (j : ModeIndex),
          let ψ := seedMasterReadScalar D H j v.2
          let w := seedMasterReadClock D H j v.1
          let U := seedMasterReadShift D H j v.1
          2 * a.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) a =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv ψ q) a -
            angular j * D.k a * ψ a +
            radialSliceDeriv (fun q => q.2 * w q * radialSliceDeriv D.φ q) a +
            angular j * a.2^2 * U a * radialSliceDeriv D.φ a := by
  intro D J R A hR hA ξ v hGauge _hBondi a ha hScalar H j Ψ W Shift
  let ψ := seedSphereScalar D v.2
  let w := seedRicciClock D v.1
  let ψSphere (n : Space3) := ψ (a,n)
  let m (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  let φr := radialSliceDeriv D.φ
  let F (p : QuotientPoint × Space3) := p.1.2 * ψ p
  let T := seedMasterRead_jet F (1,0)
  let B (p : QuotientPoint × Space3) := (p.1.2 * D.V p.1) * seedMasterRead_jet ψ (0,1) p
  let C (p : QuotientPoint × Space3) := (p.1.2 * φr p.1) * w p
  have hU := D.chart.1.mem_nhds ha
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :=
    P.seedSphere_signed_regular hχ hz hR hA hGauge q hq n.val (hUnit n) k
  have hψ (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :
      ContDiffAt ℝ k ψ (q,n.val) :=
    seedSphere_scalar_contDiffAt D v.2 (p := (q,n.val)) hq (hReg q hq n k).2.1
  have hFields (n : Angle) (k : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha (hReg a ha n k).1
      (P.seedSphere_V_contDiffAt hχ hz a ha k)
  have hRadius {p : QuotientPoint × Space3} {k : ℕ} :
      ContDiffAt ℝ k (fun p : QuotientPoint × Space3 => p.1.2) p :=
    contDiffAt_snd.comp p contDiffAt_fst
  have hF (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :
      ContDiffAt ℝ k F (q,n.val) := hRadius.mul (hψ q hq n k)
  have hT (n : Angle) : ContDiffAt ℝ 1 T (a,n.val) :=
    ((hF a ha n 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hB (n : Angle) : ContDiffAt ℝ 1 B (a,n.val) :=
    (hRadius.mul ((P.seedSphere_V_contDiffAt hχ hz a ha 1).comp _ contDiffAt_fst)).mul
      (((hψ a ha n 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hφ : ContDiffAt ℝ 2 D.φ a := (D.chart.2.2.1 2).2.2.contDiffAt hU
  have hφr : ContDiffAt ℝ (1 : ℕ) φr a :=
    radialSliceDeriv_contDiffAt (m := 1) hφ
  have hClockWeight : ContDiffAt ℝ 1 (fun q : QuotientPoint => q.2 * φr q) a :=
    contDiffAt_snd.mul hφr
  have hC (n : Angle) : ContDiffAt ℝ 1 C (a,n.val) := by
    have hWeight : ContDiffAt ℝ 1 (fun p : QuotientPoint × Space3 => p.1.2 * φr p.1)
        (a,n.val) := hClockWeight.comp (a,n.val) contDiffAt_fst
    exact hWeight.mul (hFields n 1).2.1
  have hT_ray (n : Angle) :
      radialSliceDeriv (angularSliceDeriv (fun q => F (q,n.val))) a =
        seedMasterRead_jet T (0,1) (a,n.val) := by
    refine seedMasterRead_radial_ray_germ (F := fun p =>
      angularSliceDeriv (fun q => F (q,p.2)) p.1) hU (hT n) ?_
    intro q hq
    exact (seedMasterRead_ray_hasDerivAt (hF q hq n 1).differentiableAt_one
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hB_ray (n : Angle) :
      radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv (fun q => ψ (q,n.val)) q) a =
        seedMasterRead_jet B (0,1) (a,n.val) := by
    refine seedMasterRead_radial_ray_germ (F := fun p =>
      p.1.2 * D.V p.1 * radialSliceDeriv (fun q => ψ (q,p.2)) p.1) hU (hB n) ?_
    intro q hq
    exact congrArg (q.2 * D.V q * ·)
      (seedMasterRead_ray_hasDerivAt (hψ q hq n 1).differentiableAt_one
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv
  have hC_ray (n : Angle) :
      radialSliceDeriv (fun q => q.2 * w (q,n.val) * φr q) a =
        seedMasterRead_jet C (0,1) (a,n.val) := by
    refine seedMasterRead_radial_ray_germ (F := fun p => p.1.2 * w p * φr p.1)
      hU (hC n) ?_
    intro q _
    dsimp [C]
    ring
  have hT_read :
      radialSliceDeriv (angularSliceDeriv (fun q => q.2 * Ψ q)) a =
        seedMasterRead_project H j (seedMasterRead_jet T (0,1)) a := by
    refine seedMasterRead_radial_germ H j hU hT fun q hq => ?_
    have hRead : (fun q => q.2 * Ψ q) = seedMasterRead_project H j F :=
      funext fun q => (seedMasterRead_project_mul H j Prod.snd ψ q).symm
    rw [hRead, seedMasterRead_project_angular H j (fun n => hF q hq n 1)]
  have hB_read :
      radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv Ψ q) a =
        seedMasterRead_project H j (seedMasterRead_jet B (0,1)) a := by
    refine seedMasterRead_radial_germ H j hU hB fun q hq => ?_
    change q.2 * D.V q * radialSliceDeriv (seedMasterRead_project H j ψ) q = _
    rw [seedMasterRead_project_radial H j (fun n => hψ q hq n 1)]
    exact (seedMasterRead_project_mul H j (fun q => q.2 * D.V q) _ q).symm
  have hC_read :
      radialSliceDeriv (fun q => q.2 * W q * φr q) a =
        seedMasterRead_project H j (seedMasterRead_jet C (0,1)) a := by
    refine seedMasterRead_radial_germ H j hU hC fun q _ => ?_
    change q.2 * W q * φr q = seedMasterRead_project H j
      (fun p => (p.1.2 * φr p.1) * w p) q
    rw [seedMasterRead_project_mul H j (fun q => q.2 * φr q) w q]
    change q.2 * W q * φr q = (q.2 * φr q) * W q
    ring
  let Lap := flatFaceSphereDiv (flatFaceSpherePartial ψSphere)
  let Div := flatFaceSphereDiv m
  let Uψ := {n : Space3 | ContDiffAt ℝ 2 ψSphere n}
  let Um := ⋂ i : Axis, {n : Space3 | ContDiffAt ℝ 1 (m i) n}
  have hOpenψ : IsOpen Uψ := isOpen_iff_mem_nhds.mpr fun n hn =>
    (show ContDiffAt ℝ 2 ψSphere n from hn).eventually (by simp)
  have hOpenm : IsOpen Um := isOpen_iInter_of_finite fun i =>
    isOpen_iff_mem_nhds.mpr fun n hn =>
      (show ContDiffAt ℝ 1 (m i) n from hn).eventually (by simp)
  have hLine (n : Space3) {k : ℕ} : ContDiffAt ℝ k (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hSphereψ : sphere (0 : Space3) 1 ⊆ Uψ := fun n hn =>
    (hψ a ha ⟨n,hn⟩ 2).comp n (hLine n)
  have hSpherem : sphere (0 : Space3) 1 ⊆ Um := fun n hn =>
    mem_iInter.mpr fun i => ((hFields ⟨n,hn⟩ 1).2.2 i).comp n (hLine n)
  have hSphereF : ContDiffOn ℝ 2 ψSphere Uψ := fun _ hn =>
    (show ContDiffAt ℝ 2 ψSphere _ from hn).contDiffWithinAt
  have hSpherem' (i : Axis) : ContDiffOn ℝ 1 (m i) Um := fun _ hn =>
    (show ContDiffAt ℝ 1 (m i) _ from mem_iInter.mp hn i).contDiffWithinAt
  have hLap : readScalar H j Lap = -(angular j * Ψ a) :=
    seedSphere_laplacian_read hOpenψ hSphereψ H j hSphereF
  have hDiv : readScalar H j Div = -(a.2^2 * angular j) * Shift a := by
    unfold Div
    rw [seedSphere_div_read hOpenm hSpherem H j hSpherem']
    by_cases hj : angular j = 0
    · have hdegree : j.degree = 0 := by
        rcases mul_eq_zero.mp (show (j.degree : ℝ) * (j.degree + 1) = 0 from hj) with h | h
        · exact_mod_cast h
        · linarith [Nat.cast_nonneg (α := ℝ) j.degree]
      simp [seedSphere_zero_gradient H j hdegree, hj]
    · have hr : a.2 ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
      change -(∫ n : Angle, seedSphereShiftRead D H j v.1 (a,n.val) ∂solid) =
        -(a.2^2 * angular j) *
          ((∫ n : Angle, seedSphereShiftRead D H j v.1 (a,n.val) ∂solid) /
            (a.2^2 * angular j))
      field_simp [hr,hj]
  have hLapC (n : Angle) : ContinuousAt Lap n.val :=
    ((flatFaceSphereDiv_smoothOn hOpenψ (k := 0)
      (fun i => flatFaceSpherePartial_smoothOn hOpenψ (m := 1) hSphereF i)).contDiffAt
      (hOpenψ.mem_nhds (hSphereψ n.property))).continuousAt
  have hDivC (n : Angle) : ContinuousAt Div n.val :=
    ((flatFaceSphereDiv_smoothOn hOpenm (k := 0) hSpherem').contDiffAt
      (hOpenm.mem_nhds (hSpherem n.property))).continuousAt
  let t (n : Space3) := seedMasterRead_jet T (0,1) (a,n)
  let d (n : Space3) := seedMasterRead_jet B (0,1) (a,n)
  let s (n : Space3) := seedMasterRead_jet C (0,1) (a,n)
  have hPoint (n : Angle) :
      2 * a.2 * t n.val = d n.val + D.k a * Lap n.val + s n.val - φr a * Div n.val := by
    rw [show t n.val = _ from (hT_ray n).symm,
      show d n.val = _ from (hB_ray n).symm, show s n.val = _ from (hC_ray n).symm]
    exact hScalar (hUnit n)
  have hJetC {G : QuotientPoint × Space3 → ℝ} (hG : ∀ n : Angle, ContDiffAt ℝ 1 G (a,n.val))
      (n : Angle) : ContinuousAt (fun y : Space3 => seedMasterRead_jet G (0,1) (a,y)) n.val :=
    (((hG n).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.comp
      (hLine n.val (k := 0)).continuousAt
  let g (F : Space3 → ℝ) (n : Angle) := F n.val * H.atMode j n.val
  have hInt {F : Space3 → ℝ} (hF : ∀ n : Angle, ContinuousAt F n.val) :
      Integrable (g F) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (hF n).mul (H.smooth j.degree j.component 0).continuous.continuousAt
  have hId : Integrable (g d) solid := hInt (hJetC hB)
  have hIl : Integrable (fun n => D.k a * g Lap n) solid := (hInt hLapC).const_mul (D.k a)
  have hIs : Integrable (g s) solid := hInt (hJetC hC)
  have hIm : Integrable (fun n => φr a * g Div n) solid := (hInt hDivC).const_mul (φr a)
  have hProjected : 2 * a.2 * readScalar H j t =
      readScalar H j d + D.k a * readScalar H j Lap + readScalar H j s -
        φr a * readScalar H j Div := by
    have hWeighted (n : Angle) : (2 * a.2) * g t n =
        g d n + D.k a * g Lap n + g s n - φr a * g Div n := by
      dsimp only [g]
      rw [← mul_assoc, hPoint n]
      ring
    change (2 * a.2) * (∫ n, g t n ∂solid) =
      (∫ n, g d n ∂solid) + D.k a * (∫ n, g Lap n ∂solid) + (∫ n, g s n ∂solid) -
        φr a * (∫ n, g Div n ∂solid)
    rw [← integral_const_mul, integral_congr_ae (.of_forall hWeighted)]
    calc
      _ = (∫ n, g d n + D.k a * g Lap n + g s n ∂solid) -
          (∫ n, φr a * g Div n ∂solid) :=
        integral_sub ((hId.add hIl).add hIs) hIm
      _ = ((∫ n, g d n + D.k a * g Lap n ∂solid) + (∫ n, g s n ∂solid)) -
          (∫ n, φr a * g Div n ∂solid) := by
        rw [show (∫ n, g d n + D.k a * g Lap n + g s n ∂solid) = _ from
          integral_add (hId.add hIl) hIs]
      _ = _ := by rw [integral_add hId hIl, integral_const_mul, integral_const_mul]
  rw [hT_read, hB_read, hC_read]
  change 2 * a.2 * readScalar H j t = readScalar H j d - angular j * D.k a * Ψ a +
    readScalar H j s + angular j * a.2^2 * Shift a * φr a
  rw [hLap,hDiv] at hProjected
  linear_combination hProjected

end QG.Scalar.Laboratory
