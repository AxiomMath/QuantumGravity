import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityDisintegration
import QG.Scalar.Scattering.Radial.OccupationLogMassInverse

/-! Onto L² transport in total-velocity coordinates. -/

noncomputable section
open MeasureTheory Set Function Filter
open scoped Classical ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private momentumAt_velocity from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityDisintegration

abbrev OccupationVelocitySpace (n : ℕ) := ℝ × (Space3 × Shell (2+n))

def velocityMassDensity (ϑ : Cutoff) (n : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (massAt ϑ y ^ (2*n+4) / (2 * Real.pi)^4)

theorem measurable_velocityMassDensity (ϑ : Cutoff) (n : ℕ) :
    Measurable (velocityMassDensity ϑ n) := by
  unfold velocityMassDensity massAt
  fun_prop

def occupationVelocityMass (ϑ : Cutoff) (n : ℕ) : Measure ℝ :=
  volume.withDensity (velocityMassDensity ϑ n)

def occupationVelocityProduct (ϑ : Cutoff) (n : ℕ) : Measure (OccupationVelocitySpace n) :=
  (occupationVelocityMass ϑ n).prod (velocityMeasure.prod (occupationRestMeasure n))

def velocityToLog (ϑ : Cutoff) {n : ℕ} (z : OccupationVelocitySpace n) :
    OccupationLogMassSpace n :=
  ((massAt ϑ z.1 • z.2.1, z.2.2), z.1)

def velocityFromLog (ϑ : Cutoff) {n : ℕ} (z : OccupationLogMassSpace n) :
    OccupationVelocitySpace n :=
  (z.2, ((massAt ϑ z.2)⁻¹ • z.1.1, z.1.2))

theorem velocityFromLog_toLog (ϑ : Cutoff) {n : ℕ} (z : OccupationVelocitySpace n) :
    velocityFromLog ϑ (velocityToLog ϑ z) = z := by
  rcases z with ⟨y, u, q⟩
  simp [velocityFromLog, velocityToLog, inv_smul_smul₀ (massAt_pos ϑ y).ne']

theorem velocityToLog_fromLog (ϑ : Cutoff) {n : ℕ} (z : OccupationLogMassSpace n) :
    velocityToLog ϑ (velocityFromLog ϑ z) = z := by
  rcases z with ⟨⟨v, q⟩, y⟩
  simp [velocityFromLog, velocityToLog, smul_inv_smul₀ (massAt_pos ϑ y).ne']

private theorem measurable_velocityToLog (ϑ : Cutoff) (n : ℕ) :
    Measurable (velocityToLog ϑ (n := n)) := by
  unfold velocityToLog massAt
  fun_prop

private theorem measurable_velocityFromLog (ϑ : Cutoff) (n : ℕ) :
    Measurable (velocityFromLog ϑ (n := n)) := by
  unfold velocityFromLog massAt
  fun_prop

def occupationVelocityShell (ϑ : Cutoff) {n : ℕ} (z : OccupationVelocitySpace n) :
    Shell (2+n) :=
  occupationLogMassShell ϑ (velocityToLog ϑ z)

theorem occupationVelocityShell_formula (ϑ : Cutoff) {n : ℕ} (z : OccupationVelocitySpace n) :
    occupationVelocityShell ϑ z =
      shellAt z.2.2 (massAt ϑ z.1) (massAt ϑ z.1 • velocityFour z.2.1) := by
  unfold occupationVelocityShell occupationLogMassShell velocityToLog
  rw [momentumAt_velocity]

def occupationVelocityCoordinates (ϑ : Cutoff) {n : ℕ} (p : Shell (2+n)) :
    OccupationVelocitySpace n :=
  velocityFromLog ϑ (occupationLogMassCoordinates ϑ p)

theorem measurable_occupationVelocityShell (ϑ : Cutoff) (n : ℕ) :
    Measurable (occupationVelocityShell ϑ (n := n)) :=
  (measurable_occupationLogMassShell ϑ n).comp (measurable_velocityToLog ϑ n)

theorem measurable_occupationVelocityCoordinates (ϑ : Cutoff) (n : ℕ) :
    Measurable (occupationVelocityCoordinates ϑ (n := n)) :=
  (measurable_velocityFromLog ϑ n).comp (measurable_occupationLogMassCoordinates ϑ n)

theorem occupationVelocityShell_coordinates (ϑ : Cutoff) {n : ℕ} {p : Shell (2+n)}
    (hp : massShell p) :
    occupationVelocityShell ϑ (occupationVelocityCoordinates ϑ p) = p := by
  unfold occupationVelocityShell occupationVelocityCoordinates
  rw [velocityToLog_fromLog, occupationLogMassShell_coordinates ϑ hp]

theorem occupationVelocityCoordinates_shell (ϑ : Cutoff) {n : ℕ}
    (z : OccupationVelocitySpace n) (hq : total z.2.2 = (1,0)) :
    occupationVelocityCoordinates ϑ (occupationVelocityShell ϑ z) = z := by
  unfold occupationVelocityCoordinates occupationVelocityShell
  rw [occupationLogMassCoordinates_shell ϑ (velocityToLog ϑ z) hq, velocityFromLog_toLog]

theorem occupationVelocityShell_total (ϑ : Cutoff) {n : ℕ}
    (z : OccupationVelocitySpace n) (hq : total z.2.2 = (1,0)) :
    total (occupationVelocityShell ϑ z) = massAt ϑ z.1 • velocityFour z.2.1 := by
  have H := total_shellAt_momentumAt ϑ z.2.2 hq (massAt ϑ z.1 • z.2.1) z.1
  rw [momentumAt_velocity] at H
  rw [occupationVelocityShell_formula]
  exact H

private instance (ϑ : Cutoff) (n : ℕ) : SFinite (occupationVelocityMass ϑ n) := by
  unfold occupationVelocityMass
  infer_instance

private instance : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

theorem measurePreserving_occupationVelocityShell (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationVelocityShell ϑ (n := n))
      (occupationVelocityProduct ϑ n) (occupationPacketMeasure n) := by
  let ψ := occupationVelocityShell ϑ (n := n)
  have hψ : Measurable ψ := measurable_occupationVelocityShell ϑ n
  refine ⟨hψ, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  let G := F ∘ ψ
  have hG : Measurable G := hF.comp hψ
  let ν := velocityMeasure.prod (occupationRestMeasure n)
  have hv : Measurable (fun y : ℝ => ∫⁻ r, G (y,r) ∂ν) :=
    hG.lintegral_prod_right' (ν := ν)
  calc
    _ = ∫⁻ z, G z ∂occupationVelocityProduct ϑ n := lintegral_map (f := F) (g := ψ) hF hψ
    _ = ∫⁻ y : ℝ, ∫⁻ r, G (y,r) ∂ν ∂occupationVelocityMass ϑ n :=
      lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ y : ℝ, velocityMassDensity ϑ n y * ∫⁻ r, G (y,r) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_velocityMassDensity ϑ n) hv
    _ = ∫⁻ y : ℝ, velocityMassDensity ϑ n y *
        ∫⁻ u : Space3, ∫⁻ q, F (shellAt q (massAt ϑ y) (massAt ϑ y • velocityFour u))
          ∂occupationRestMeasure n ∂velocityMeasure := by
      refine lintegral_congr fun y => congrArg (velocityMassDensity ϑ n y * ·) ?_
      have hy := hG.comp (measurable_const (a := y) |>.prodMk measurable_id)
      calc
        _ = ∫⁻ u : Space3, ∫⁻ q, G (y,(u,q)) ∂occupationRestMeasure n ∂velocityMeasure :=
          lintegral_prod _ hy.aemeasurable
        _ = _ := by
          refine lintegral_congr fun u => lintegral_congr fun q => ?_
          exact congrArg F (occupationVelocityShell_formula ϑ (n := n) (y,u,q))
    _ = _ := (lintegral_occupationPacketMeasure_velocity ϑ n hF).symm

theorem ae_occupationVelocityProduct_restTotal (ϑ : Cutoff) (n : ℕ) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, total z.2.2 = (1,0) := by
  have h : ∀ᵐ r ∂velocityMeasure.prod (occupationRestMeasure n), total r.2 = (1,0) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_occupationRestMeasure_total n)
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem ae_occupationVelocityCoordinates_shell (ϑ : Cutoff) (n : ℕ) :
    occupationVelocityCoordinates ϑ (n := n) ∘ occupationVelocityShell ϑ =ᵐ[
      occupationVelocityProduct ϑ n] id := by
  filter_upwards [ae_occupationVelocityProduct_restTotal ϑ n] with z hz
  exact occupationVelocityCoordinates_shell ϑ z hz

theorem ae_occupationVelocityShell_coordinates (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    occupationVelocityShell ϑ (n := n) ∘ occupationVelocityCoordinates ϑ =ᵐ[
      occupationPacketMeasure n] id := by
  have hac : occupationPacketMeasure n ≪ (volume : Measure (Shell (2+n))) :=
    withDensity_absolutelyContinuous _ (fun p => ENNReal.ofReal (onShell p))
  have h := (ae_shell_massShell c (n := 2+n) (by omega)).filter_mono hac.ae_le
  filter_upwards [h] with p hp
  exact occupationVelocityShell_coordinates ϑ hp

theorem measurePreserving_occupationVelocityCoordinates (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationVelocityCoordinates ϑ (n := n))
      (occupationPacketMeasure n) (occupationVelocityProduct ϑ n) := by
  have h := measurePreserving_occupationVelocityShell ϑ n
  have hc := measurable_occupationVelocityCoordinates ϑ n
  refine ⟨hc, ?_⟩
  rw [← h.map_eq, Measure.map_map hc h.measurable,
    Measure.map_congr (ae_occupationVelocityCoordinates_shell ϑ n), Measure.map_id]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The physical packet carrier and the unit-rest product carrier are onto
isometric under pullback along the almost-everywhere inverse shell coordinates. -/
def occupationVelocityLp (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    Lp E 2 (occupationPacketMeasure n) ≃ₗᵢ[ℂ] Lp E 2 (occupationVelocityProduct ϑ n) := by
  let hS := measurePreserving_occupationVelocityShell ϑ n
  let hC := measurePreserving_occupationVelocityCoordinates ϑ n
  let forward := Lp.compMeasurePreservingₗᵢ ℂ _ hS (E := E) (p := 2)
  let inverse := Lp.compMeasurePreservingₗ ℂ _ hC (E := E) (p := 2)
  refine LinearIsometryEquiv.ofLinearIsometry forward inverse ?_ ?_
  · apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ hS (Lp.compMeasurePreserving _ hC f) = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hC f) hS,
      hS.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hC),
      ae_occupationVelocityCoordinates_shell ϑ n] with z he hcomp hinv
    exact he.trans (hcomp.trans (congrArg (fun w => f w) hinv))
  · apply LinearMap.ext
    intro f
    change Lp.compMeasurePreserving _ hC (Lp.compMeasurePreserving _ hS f) = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hS f) hC,
      hC.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hS),
      ae_occupationVelocityShell_coordinates c ϑ n] with z he hcomp hinv
    exact he.trans (hcomp.trans (congrArg (fun w => f w) hinv))

theorem occupationVelocityLp_ae (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (f : Lp E 2 (occupationPacketMeasure n)) :
    occupationVelocityLp c ϑ n f =ᵐ[occupationVelocityProduct ϑ n]
      f ∘ occupationVelocityShell ϑ :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_occupationVelocityShell ϑ n)

end QG.Scalar.Scattering.AnnularFrame
