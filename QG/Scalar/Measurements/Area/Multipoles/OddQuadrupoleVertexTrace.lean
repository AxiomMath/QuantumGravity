import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMatchedTrace
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexRegular
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexODE

/-! The vertex-anchored Fourier trace and signed flux of the matched odd quadrupole. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff
namespace QG.Scalar.Laboratory
open private oddQuadrupolePhysicalWeight_zero from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight

set_option maxHeartbeats 850000 in
/-- On the actual matched cone, the vertex term vanishes and the radius-weighted
odd strain extends continuously to the zero radius. -/
theorem oddQuadrupoleMatchedStrain_vertex
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) :
    let strain := oddQuadrupoleMatchedStrain c I H j z U
    let master := oddQuadrupoleVelocityMaster c H j (2 * I.center) z
    ContinuousOn (fun r => r * strain r) (Ici 0) ∧
      Tendsto (fun r => r ^ 2 * strain r - r * master r) (𝓝[>] 0) (𝓝 0) := by
  intro strain master
  let T := 2 * I.center
  let q (r : ℝ) := oddQuadrupoleMixedPosition c H j z (T-r) r
  let qt (r : ℝ) := oddQuadrupoleMixedVelocity c H j z (T-r) r
  let qr (r : ℝ) := deriv (oddQuadrupoleMixedPosition c H j z (T-r)) r
  let v := oddQuadrupoleDisplacement c H j U
  let ε (r : ℝ) := -(r * qr r + 3 * q r + 4 * v r) / Real.sqrt 12
  let W (p : ℝ × ℝ) := oddQuadrupoleMixedPosition c H j z p.1 p.2
  let γ (r : ℝ) := (T-r,r)
  have hW : ContDiff ℝ 1 W := oddQuadrupoleMixedPosition_contDiff_one c H j hz
  have hγ : DifferentiableAt ℝ γ 0 := by
    dsimp [γ]
    fun_prop
  have hq₀ : DifferentiableAt ℝ q 0 :=
    (hW.differentiable one_ne_zero (γ 0)).comp 0 hγ
  have hqz : q 0 = 0 := oddQuadrupoleMixedPosition_zero c H j z (T-0)
  have hqr₀ : ContinuousAt qr 0 := (oddQuadrupoleMixedRadial_continuous c H j T hz).continuousAt
  have hqt₀ : ContinuousAt qt 0 := ((oddQuadrupoleMixedVelocity_continuous c H j hz).comp
    (by fun_prop : Continuous (fun r : ℝ => (T-r,r)))).continuousAt
  have hWave (r : ℝ) (hr : 0 < r) : HasDerivAt q (qr r - qt r) r ∧
      DifferentiableAt ℝ qt r ∧ HasDerivAt qr (-deriv qt r - 4 / r * qr r + 4 / r ^ 2 * q r) r :=
    oddQuadrupoleMixedCone_evolution c H j T hz hs hSupp hr
  have hDisp (r : ℝ) (hr : 0 < r) : HasDerivAt v (-q r / r) r :=
    oddQuadrupoleDisplacement_hasDerivAt hz hU H j hr
  obtain ⟨hRead,hTip⟩ := oddQuadrupole_vertex_of_position hq₀.hasDerivAt hqz hqr₀ hqt₀ hDisp
    (fun r hr => (hWave r hr).1) (fun r hr => (hWave r hr).2.2)
  have hε (r : ℝ) (hr : 0 < r) : strain r = ε r := by
    change oddQuadrupoleFreeStrain c H j z (T-r) r - 4 / Real.sqrt 12 * v r = _
    rw [oddQuadrupoleFreeStrain_eq_radial c H j (T-r) hz hs hSupp hr]
    dsimp only [ε, q, qr]
    ring
  have hM (r : ℝ) : r ^ 2 * qt r / Real.sqrt 12 = master r := by
    change _ = r ^ 2 / Real.sqrt 12 * qt r
    ring
  refine ⟨hRead.congr ?_, hTip.congr' ?_⟩
  · intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with he | hp
    · subst r
      simp
    · change r * strain r = r * ε r
      rw [hε r hp]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change r ^ 2 * ε r - r * (r ^ 2 * qt r / Real.sqrt 12) = _
    rw [hM, hε r hr]

/-- The exact vertex-anchored profile of an annular free TT wave on the
canonical matched cone is its odd quadrupole Fourier trace. -/
theorem oddQuadrupoleProfile_eq_annularTrace
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) :
    EqOn (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s b (oddQuadrupolePhysicalWeight c H j (2 * I.center) z)) (Ioi 0) := by
  obtain ⟨hRead,hTip⟩ := oddQuadrupoleMatchedStrain_vertex hz hU H j hs hSupp
  exact oddQuadrupoleProfile_eq_annularTrace_of_vertex hz hU H j hs hSupp hRead hTip

/-- The actual odd quadrupole flux pairs with each supported interior ray test
on the same free annulus, using the original reconstruction primitive. -/
theorem oddQuadrupoleMatchedFlux
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {a b : ℝ}, 0 < a → (∀ r ≤ a, g r = 0) → (∀ r ≥ b, g r = 0) →
      let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j)) r * tensorT g r
      IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
        (∫ k in momentumAnnulus s t,
          oddQuadrupolePhysicalWeight c H j (2 * I.center) z k * oddQuadrupolePositiveTransform g k).re := by
  obtain ⟨s,t,hs,hst,hSupp⟩ := hz.2.2
  let w := oddQuadrupolePhysicalWeight c H j (2 * I.center) z
  have hw : ContDiff ℝ ∞ w := by
    obtain ⟨_,_,_,_,hw,_⟩ := oddQuadrupolePhysicalWeight_annular c H j (2 * I.center) hz
    exact hw
  have hwSupp (k : Space3) (hk : k ∉ momentumAnnulus s t) : w k = 0 :=
    oddQuadrupolePhysicalWeight_zero c H j (2 * I.center) z (hSupp k hk)
  refine ⟨s,t,hs,hst,?_⟩
  intro g hg a b ha h₀ h₁
  exact oddQuadrupoleMatchedFlux_of_trace_eq c H z U j hs hst hw hwSupp
    (oddQuadrupoleProfile_eq_annularTrace hz hU H j hs hSupp) hg ha h₀ h₁

end QG.Scalar.Laboratory
