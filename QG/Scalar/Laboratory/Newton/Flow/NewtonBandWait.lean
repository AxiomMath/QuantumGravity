import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadMotion
import QG.Scalar.Laboratory.Newton.Flow.NewtonInitialBand
import QG.Scalar.Laboratory.NewtonRestFlight
import QG.Scalar.Laboratory.NewtonTerminalBand

/-! Two bounded changes of frame and a local test for the seven Newton waits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Test the regular factor only at the two ends. The Newton experiment
needs the fitted classical centre at the terminal date. Between the ends
it uses the instantaneous three coefficients on the growing energy or joint graph ball. -/
def NewtonBandWait {c : Constants} {H : Hilbert} (A : Shear c) (S : Sectors H)
    (Z : Unitary H H) (a : ℝ) (O : ℕ → Op H) (z : Label) (target : Amp) (t : ℝ)
    (weight : NewtonWeight := .energy) : Prop :=
  ∃ P : Set Amp, (∀ h ∈ P, Amplitude h ∧ 0 < normAmp h) ∧ IsCompact (ampLp '' P) ∧
    ∀ r > (0:ℝ), ∀ η > (0:ℝ), ∃ θ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∃ (f : ℝ → Amp) (Y : Amp) (p M R : ℝ),
        X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - target) ≤ η ∧
        17 ≤ p ∧ 0 ≤ M ∧ 0 ≤ R ∧
        let K := (1 + R)^p * Real.exp (|t| * M + 1)
        let E := weight.spectrum c S
        let U (u : Amp) := (S.displacement (L • u)).trans (S.scaling L)
        let G (u : Amp) := (U (responseLargeKickCenterLabel A hL u)).trans Z
        K ≤ min (L/4) (L^(1/4:ℝ)) ∧ NewtonDyadMotion c S a O P r L t p M K f weight ∧
        (∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
          let u := (U (f 0)).symm (G (amplitude c.hbar z) v)
          ‖u - E.P (Iic R) u‖ ≤ η) ∧
        (∀ w, E.P (Iic (L^(1/8:ℝ))) w = w → E.graphBound p w K → ‖w‖ ≤ 2 →
          let u := (G (toAmp c Y)).symm (U (f t) w)
          ‖u - E.P (Iic (L^(1/2:ℝ))) u‖ ≤ η)

private theorem newton_bounded_temporal {H : Hilbert} (flat : Spectral H Four)
    (h t : ℝ) (x : H.E) :
    ‖flat.bounded (fun b => forward h t b.1) x‖ ≤ ‖x‖ := by
  let E : Spectrum H := (marginal flat measurable_fst).spectral
  have hTime : E.bounded (forward h t) = flat.bounded (fun b => forward h t b.1) :=
    marginalBounded flat measurable_fst (forwardBB _ _)
  rw [← hTime]
  have hBound := boundedNorm E (forwardBB h t) zero_le_one (fun b => (forwardNorm h t b).le)
  simpa only [one_mul] using (E.bounded _).le_of_opNorm_le hBound x

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}
    {R : Canonical.RadialProduct.Data pack collision F}
    {e : Canonical.Background x} {A : Shear c} {S : Sectors x.H}
    {a : ℝ} {O : ℕ → Op x.H}

/-- Obtain the actual bounded trial exit from local tests with either
sign of the wait. Both occurrences of the pulse are the fitted one.
The initial quadratic acts on the vacuum, with its exact phase. -/
theorem NewtonBandWait.exit {weight : NewtonWeight}
    (cost : NewtonDyadResidual c S R.upper.fit.flat R.pulse.apply a O weight)
    (B : WhiteBasis) {z : Label} {t : ℝ}
    (wait : NewtonBandWait A S F.regular a O z (e.flow (energyData c z) t) t weight) :
    NewtonTrialExit R e A S B z t := by
  obtain ⟨P,hP,hc,path⟩ := wait
  obtain ⟨r,hr,transport⟩ := cost.transport hP hc
  let E := weight.spectrum c S
  have hE : E.nonnegative := weight.nonnegative c S
  intro δ hδ
  let η := min (min (δ / 4) (1 / 4)) (δ^2)
  have hη : 0 < η := by unfold η; positivity
  have hδ₁ : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨θ,hθ,motion⟩ := path r hr η hη
  have hSmall : Tendsto (fun L : ℝ => L⁻¹ + |t| * (c.hbar⁻¹ * (L^(-31/32:ℝ) + L⁻¹)))
      atTop (𝓝 0) := by
    have hi : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hd := tendsto_rpow_neg_atTop (show 0 < (31/32:ℝ) by norm_num)
    simpa only [neg_div, zero_add, mul_zero] using
      hi.add (((hd.add hi).const_mul c.hbar⁻¹).const_mul |t|)
  filter_upwards [newton_weight_initial weight F A S B z hθ η hη, transport, motion,
    newton_terminal_band hE δ hδ, hSmall.eventually_le_const hη]
    with L start move hPath hEnd hErr hL
  obtain ⟨f,Y,p,M,b,hY,hAmp,hFit,hp,hM,hb,hK,hTest,hIn,hOut⟩ := hPath hL
  let U (s : ℝ) := (S.displacement (L • f s)).trans (S.scaling L)
  let G := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let W := newtonRegularFrame F A S hL (toAmp c Y)
  let x₀ := newtonParticleEntry F A S B L z S.vac
  obtain ⟨u,hu,huN,hLaunch⟩ := start hL
  let v := (U 0).symm (G u)
  have hv : ‖v‖ ≤ 1 := by simpa only [v, LinearIsometryEquiv.norm_map] using huN
  have hp₀ : 0 ≤ p := by linarith
  have hA : 0 < (1 + b)^p := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨y,hy,hyN⟩ := newton_projected_power hE hp₀ hb v
  have hStart : E.graphBound p (E.P (Iic b) v) ((1 + b)^p) :=
    ⟨y,hy,hyN.trans (mul_le_of_le_one_right hA.le hv)⟩
  have hNear : ‖x₀ - U 0 (E.P (Iic b) v)‖ ≤ η + η := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G u) _).trans (add_le_add hLaunch ?_)
    rw [← (U 0).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
    exact hIn u hu huN
  obtain ⟨w,hw,hGraph,hTrial⟩ :=
    move hp hM hA (le_min_iff.mp hK).1 hTest x₀ hStart
  let V := R.pulse.apply
  let x₁ := R.upper.fit.flat.bounded (fun d => forward c.hbar (L*t) d.1) (V x₀)
  have hStep : ‖x₁ - V (U t w)‖ ≤ 3 * η :=
    hTrial.trans (by linarith only [hNear,hErr])
  have hOne : ‖x₁‖ ≤ 1 :=
    (newton_bounded_temporal _ _ _ (V x₀)).trans (by
      simp only [x₀, LinearIsometryEquiv.norm_map, S.vac_norm, le_refl])
  have hwN : ‖w‖ ≤ 2 := by
    have h := norm_le_insert' (V (U t w)) x₁
    rw [norm_sub_rev, V.norm_map, (U t).norm_map] at h
    linarith only [h,hOne,hStep,hδ₂]
  let D := (U t).trans W.symm
  let w' := E.P (Iic (L^(1/2:ℝ))) (D w)
  have hTail : ‖D w - w'‖ ≤ η := hOut w hw hGraph hwN
  obtain ⟨u',hu',hu'N⟩ := hGraph
  refine ⟨Y,w',1,hY,hAmp,hFit.trans (min_le_right _ _),
    weight.free zero_le_one (hEnd D hp₀ ⟨u',hu',hu'N.trans (le_min_iff.mp hK).2⟩),norm_one,?_⟩
  rw [one_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (U t w)) _).trans
    ((add_le_add hStep ?_).trans (show 3 * η + η ≤ δ by linarith only [hδ₁]))
  rw [← map_sub, V.norm_map, ← W.symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
  exact hTail

end QG.Scalar.Laboratory
