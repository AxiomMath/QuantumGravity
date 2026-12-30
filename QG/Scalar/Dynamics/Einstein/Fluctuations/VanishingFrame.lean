import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameReadings
import QG.Scalar.Dynamics.Einstein.Fluctuations.VanishingParticle
import QG.Scalar.Dynamics.Einstein.Transport.OrbitZeroExit

/-! `sp:II:dy:read`. At a zero limiting endpoint, carry the first shifted energy graph
through the placement and the physical energy identification. Both readings need only the
small graph. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

theorem VanishingGraph.of_rapid {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {u v : ℕ → H.E}
    (h : VanishingGraph E L v) (hE : E.nonnegative)
    (hL : Tendsto L atTop atTop) (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1)
    (hPoly : PolynomialColumn E L u)
    (hNear : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖u n - v n‖ ≤ L n ^ (-p)) :
    VanishingGraph E L u := by
  have hRms := rms_of_rapid E hE (a := fun _ => 0) hL hPoly hNear
    ⟨0,Eventually.of_forall fun _ => (abs_zero (α := ℝ)).le⟩
    (h.oscillator hv tendsto_const_nhds hL)
  intro ε hε
  have he := half_pos hε
  filter_upwards [hRms (ε/2) he,hL.eventually_ge_atTop (1/(ε/2))] with n hr hl
  obtain ⟨w,hw,hwN⟩ := hr
  rw [mul_zero,zero_smul,sub_zero] at hwN
  refine ⟨w + u n,(powerOne E _ _).mpr hw,?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [hu n]
  exact (add_le_add hwN.le ((div_le_iff₀ he).mp hl)).trans_eq (by ring)

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {F : Factors x}
    {w : Field x} {e : Canonical.Background x}

/-- A terminal test in energy coordinates at an exact cancellation. -/
def VanishingFrame (w : Field x) (F : Factors x) (S : Sectors x.H)
    (L : ℕ → ℝ) (y z : ℕ → Amp) : Prop :=
  Tendsto (fun n => normAmp (z n)) atTop (𝓝 0) ∧
    QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap Set.univ 1 1 ∧
    ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v → (∀ n, ‖v n‖ = 1) →
      VanishingGraph x.F.energy L (fun n => unplacedFrame w F (L n) (y n) (v n))

theorem VanishingFrame.rms {A : Shear c} {B : WhiteBasis} (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (hAssigned : Assigned x F) (hBounds : Canonical.FactorBounds F) {J₀ : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare F S J₀)
    {U : Set History} (hU : Canonical.GoodFamily e U)
    {L : ℕ → ℝ} {d h : ℕ → History} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (h n))) atTop (𝓝 0))
    (hCut : JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => cutRun w (L n) (h n) (y n) x.o))
    (hRead : VanishingFrame w F S L y (fun n => Canonical.follow e (h n))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let u := run w (L n) (h n) x.o
      let z := Canonical.follow e (h n)
      chargeRms x u (L n • (e.E z, flux z)) (L n * ε) ∧
        ScalarModel.rms x.F.energy u (L n * normAmp z ^ 2) (L n * ε) := by
  let u (n : ℕ) := run w (L n) (h n) x.o
  let a (n : ℕ) := cutRun w (L n) (h n) (y n) x.o
  let v (n : ℕ) := unplacedFrame w F (L n) (y n) (a n)
  have hu (n : ℕ) : ‖u n‖ = 1 :=
    ((run w (L n) (h n)).norm_map x.o).trans (vacuum_norm x)
  have hRecover (n : ℕ) :
      cutFrame w (L n) (y n) (cutRun w (L n) (h n) (y n) x.o) = u n := by
    change cutFrame w (L n) (y n) ((cutFrame w (L n) (y n)).symm
      (run w (L n) (h n) (cutEntry x (L n) x.o))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, cutEntry_vacuum hJ (hp n)]
  have ha (n : ℕ) : ‖a n‖ = 1 :=
    ((cutFrame w (L n) (y n)).norm_map (a n)).symm.trans ((congrArg norm (hRecover n)).trans (hu n))
  have hv (n : ℕ) : ‖v n‖ = 1 := ((unplacedFrame w F (L n) (y n)).norm_map (a n)).trans (ha n)
  have hNear := cutFrame_placement w hAssigned hx hF hProtect hLow hU hL hp hd hm hy hClose hCut
  have hPoly := cutFrame_free_powers w hx hF hAssigned hBounds hL hy.moments hCut
  simp only [hRecover] at hNear hPoly
  obtain ⟨hz,hMap,hGraph⟩ := hRead
  have hFree := (hGraph a hCut ha).of_rapid (freeOrbit x.F c.quantum).positive hL hu hv hPoly hNear
  have hFour := (hFree.map hL hMap).charges (x := x) hu
    (marked_follow_charges_tendsto_zero e hU hd hm hz) hL
  have hs := hz.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  intro ε hε
  exact (hFour ε hε).and (hFree.oscillator hu hs hL ε hε)

end QG.Scalar.Dynamics.Einstein
