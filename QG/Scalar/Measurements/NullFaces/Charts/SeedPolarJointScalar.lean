import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered
import QG.Scalar.Fields.Peierls.WaitChartFamily

/-! The original scalar of the registered seed is jointly smooth in the
same signed amplitude, ADM date and radius as its metric profiles. -/
noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

open QG.Canonical QG.Scalar.Geometry QG.Scalar.Fields
open QG.Scalar.Geometry.Dirichlet QG.Canonical.BH.FractionSymbol
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimSignedSeedLabel rimStrengthToAmplitude rimSignedSeedLabel_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

def seedIncoming_signedScalar (e : QG.Canonical.Background x) (χ : Test)
    (a : Param × ℝ × ℝ) : ℝ :=
  QG.Canonical.waitScalar e [(rimSignedSeedLabel χ a.1,0)] 0 (a.2.1,radialPoint a.2.2)

theorem seedIncoming_signedScalar_strength (e : QG.Canonical.Background x) (χ : Test)
    (p : Param) (t r : ℝ) :
    seedIncoming_signedScalar e χ (rimStrengthToAmplitude c p,t,r) =
      QG.Canonical.waitScalar e [(seedLabel c χ p,0)] 0 (t,radialPoint r) := by
  rw [seedIncoming_signedScalar,rimSignedSeedLabel_eq]

theorem seedIncoming_signedScalar_near (e : QG.Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (χ : Test) (shape : ℝ) :
    ∃ O : Set (Param × ℝ × ℝ), IsOpen O ∧ ((0,shape),0,0) ∈ O ∧
      ContDiffOn ℝ ∞ (seedIncoming_signedScalar e χ) O := by
  let u (p : Param) := energyData c (rimSignedSeedLabel χ p)
  let p₀ : Param := (0,shape)
  have hzero : u p₀ = 0 := by simp [u,p₀,rimSignedSeedLabel]
  obtain ⟨d,hd,_,τ,hτ,_,hReg⟩ := G.family_smooth
  obtain ⟨ρ,hρ,_,T,hT,_,_,hData,hC,_⟩ :=
    hReg (x := u) (O := univ) (p := p₀) (δ := d) isOpen_univ (mem_univ _)
      (rimSignedSeed_smoothFamily c χ) (by rw [hzero,xNorm_zero]; exact hd.le) ⟨hd,le_rfl⟩
  have hT₀ : 0 < T := (div_pos hτ hd).trans hT
  let V := Metric.ball p₀ ρ ×ˢ Ioo (-T) T
  let y (p : Param × ℝ) := G.flow (u p.1) p.2
  have hDomain (p : Param × ℝ) (hp : p ∈ V) :
      inBall G.base.radius (y p) ∧ SmoothEnergy (y p) := by
    obtain ⟨hB,hS,_⟩ := (hData p.1 hp.1).2.2.2 p.2 (Ioo_subset_Icc_self hp.2)
    exact ⟨⟨hB.1,hB.2.trans_le (G.subset.trans G.gradient.subset)⟩,hS⟩
  let read (a : Param × ℝ × ℝ) : (Param × ℝ) × Space3 :=
    ((a.1,a.2.1),radialPoint a.2.2)
  have hRead : ContDiff ℝ ∞ read :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk (contDiff_snd.snd.smul contDiff_const)
  let O := read ⁻¹' (V ×ˢ (univ : Set Space3))
  refine ⟨O,((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_univ).preimage hRead.continuous,
    ⟨⟨Metric.mem_ball_self hρ,neg_lt_zero.mpr hT₀,hT₀⟩,mem_univ _⟩,?_⟩
  have h := (stationarySlice_family_contDiffOn G.base hDomain hC).2.comp
    hRead.contDiffOn (mapsTo_preimage read (V ×ˢ univ))
  apply h.congr
  intro a _
  simp [seedIncoming_signedScalar,QG.Canonical.waitScalar,scalarPath,QG.Canonical.segment,
    QG.Canonical.restart,QG.Canonical.follow,hFlow,y,u,read]

end QG.Scalar.Laboratory
