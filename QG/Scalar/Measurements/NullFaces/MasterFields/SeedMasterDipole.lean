import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowFace
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterHigh
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleFactors
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleLimit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnection

/-! The two constraints and the fourth-order invariant of the physical scalar dipole. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Strict)
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- In degree one both constraints survive, even though the tensor harmonic is absent.
The two successive scalar projections remove both integration constants. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterDipole
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∀ L : SeedMasterLowChart P,
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree = 1 →
        let v := movePoints D.g D.field (A-R) V.ξ
        let s := seedMasterReadShear D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let U := seedMasterReadShift D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let w := seedMasterReadClock D H j v.1
        let Hraw := seedMasterReducedH c 2 s ψ
        let n := seedMasterReducedMomentum P 2 s ψ U ℓ w
        let R₀ := seedMasterReducedR U ℓ
        let t := seedMasterOrbit P 2 n
        let T := seedMasterTransform P 2 Hraw n
        (∀ p ∈ L.positive, seedMasterPolarDefect P 2 Hraw n R₀ p = 0 ∧
          seedMasterPolarConnection P 2 p = 0 ∧ seedMasterPolarAt P 2 Hraw n R₀ p) ∧
        (∃ t₁ t₂ Y : QuotientPoint → ℝ,
          ContDiffOn ℝ ∞ t₁ (L.U ×ˢ L.I) ∧ ContDiffOn ℝ ∞ t₂ (L.U ×ˢ L.I) ∧
          ContDiffOn ℝ ∞ Y (L.U ×ˢ L.I) ∧
          ∀ q ∈ L.positive, t q = ![t₁ q / q.2,t₂ q] ∧ T q = ![0,q.2^4 * Y q]) ∧
        ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = T (0,r) 1 / Real.sqrt c.hbar := by
  intro D hStrict L J R A hR hA V H j hj v s ψ U ℓ w Hraw n R₀ t T
  have hj₀ : 0 < j.degree := by omega
  have ha : angular j = 2 := by norm_num [angular,hj]
  have hRows (q : QuotientPoint) (hq : q ∈ D.patch) :
      ContDiffAt ℝ 2 Hraw q ∧ ContDiffAt ℝ 2 n q ∧ ContDiffAt ℝ 2 R₀ q ∧
        seedMasterReducedAt P 2 Hraw n R₀ q := by
    have h := P.signedGreen_seedMasterReduced hχ hz hR hA V.gauge V.bondi hq H j hj₀
    rw [ha] at h
    exact h
  obtain ⟨Z₀,hZ₀,hψ⟩ := P.seedMaster_axisScalar hχ hz (ψ := v.2)
    V.scalarSmooth V.axis V.scalar H j hj₀
  have hExt := P.seedMaster_readFactors hχ hz (v := v)
    V.metricSmooth V.scalarSmooth V.axis V.metric V.scalar H j hj₀
  rw [ha] at hExt
  obtain ⟨_,n₀,Rext,hVertex,hEq⟩ := hExt
  have hAt (u : ℝ) (hu : u ∈ L.U) : u ∈ P.U :=
    (L.sub (show (u,0) ∈ L.U ×ˢ L.I from ⟨hu,L.zero_i⟩)).1
  have hn (u : ℝ) (hu : u ∈ L.U) :
      Tendsto (fun r => n (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hF : ContinuousAt (fun r : ℝ => r^3 • n₀ (u,r)) 0 :=
      (continuousAt_id.pow 3).smul ((hVertex u (hAt u hu)).2.1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
    have hLim : Tendsto (fun r : ℝ => r^3 • n₀ (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hLim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with r hr
    exact (hEq (u,r) ⟨hAt u hu,P.arc ⟨hr.1.le,hr.2.le⟩,hr.1⟩).2.1.symm
  have hX (q : QuotientPoint) : Hraw q 0 = 0 := by simp [Hraw,seedMasterReducedH,polarA]
  have hZ (q : QuotientPoint) (hq : q ∈ L.positive) : Hraw q 1 = q.2^2 * Z₀ q := by
    change q.2 * ψ q = _
    rw [show ψ q = q.2 * Z₀ q from hψ q (L.patch hχ hz hq),pow_two,mul_assoc]
  obtain ⟨t₁,t₂,Y,h₁,h₂,hY,hT⟩ := P.seedMaster_dipoleFactors hχ hz
    L.open_u L.open_i L.convex_i L.zero_i L.sub L.smooth L.point Hraw n R₀ hRows
    hX Z₀ (hZ₀.mono L.sub) hZ hn
  have hLim := P.seedMaster_dipoleDefect_tendsto hχ hz Hraw n R₀
    L.open_u L.open_i L.zero_i L.sub L.W₀ t₁ t₂ Y Rext (by
      intro u hu
      have h0 : (u,0) ∈ L.U ×ˢ L.I := ⟨hu,L.zero_i⟩
      have hNear := (L.open_u.prod L.open_i).mem_nhds h0
      exact ⟨(L.smooth.contDiffAt hNear).continuousAt,(L.point _ h0).1,
        (contDiffOn_infty.mp h₁ 1).contDiffAt hNear,(contDiffOn_infty.mp h₂ 1).contDiffAt hNear,
        (contDiffOn_infty.mp hY 1).contDiffAt hNear,(hVertex u (hAt u hu)).2.2.continuousAt⟩)
    (by
      intro q hq
      have hP := L.point q ⟨hq.1,hq.2.1⟩
      exact ⟨(hP.2.2.2 hq.2.2).1,hP.1,(hT q hq).1,(hT q hq).2,(hEq q (L.patch hχ hz hq)).2.2⟩)
  refine ⟨?_,⟨t₁,t₂,Y,h₁,h₂,hY,hT⟩,?_⟩
  · intro p hp
    obtain ⟨hF,hW⟩ := P.seedMaster_polarCut hχ hz (le_refl 2) Hraw n R₀ hRows
      (R := p.2) (fun _ hr => L.patch hχ hz (L.radial hp hr))
      (fun _ hr => L.det_unit (L.radial hp hr)) (hLim p.1 hp.1) p.2 ⟨hp.2.2,le_rfl⟩
    exact ⟨hF,(P.seedMaster_dipoleConnection (L.sub ⟨hp.1,hp.2.1⟩) (L.det_unit hp)).2,hW⟩
  · intro r hr
    have hRead := P.signedGreen_seedMasterLowFaceRead hχ hz hStrict hR hA V.gauge V.bondi H j
      (by omega) (seedTraceRawEven P V.K V.E H)
      (fun _ ht => P.traceRawEven_smoothAt V.metricSmooth V.onCut H j ht)
      (fun _ ht => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j ht) hr
    dsimp only at hRead
    rw [ite_eq_right (by omega : j.degree ≠ 0),ha] at hRead
    exact hRead

end QG.Scalar.Laboratory
