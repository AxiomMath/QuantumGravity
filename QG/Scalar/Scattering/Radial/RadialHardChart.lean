import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth coefficients for the exact log-mass chart away from zero legs. -/

noncomputable section
open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Boson

open private nullVec_pos_smul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

private abbrev RadialChart (n : ℕ) := (Space3 × Shell n) × ℝ

private def radialShell (ϑ : Cutoff) {n : ℕ} (z : RadialChart n) : Shell n :=
  shellAt z.1.2 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2)

private def restLegDomain (n : ℕ) : Set (RadialChart n) :=
  {z | ∀ j, z.1.2 j ≠ 0}

private theorem isOpen_restLegDomain (n : ℕ) : IsOpen (restLegDomain n) := by
  unfold restLegDomain
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    (isClosed_eq (by fun_prop : Continuous fun z : RadialChart n => z.1.2 j)
      continuous_const).isOpen_compl

private theorem contDiff_chartMass (ϑ : Cutoff) {n : ℕ} :
    ContDiff ℝ ∞ (fun z : RadialChart n => massAt ϑ z.2) := by
  unfold massAt
  fun_prop

private theorem contDiff_chartEnergy (ϑ : Cutoff) {n : ℕ} :
    ContDiff ℝ ∞ (fun z : RadialChart n => (momentumAt ϑ z.1.1 z.2).1) := by
  change ContDiff ℝ ∞ (fun z : RadialChart n => Real.sqrt (‖z.1.1‖^2 + massAt ϑ z.2 ^ 2))
  have hv : ContDiff ℝ ∞ (fun z : RadialChart n => z.1.1) := by fun_prop
  exact ((hv.norm_sq ℝ).add ((contDiff_chartMass ϑ).pow 2)).sqrt (fun z =>
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (massAt_pos ϑ z.2))).ne')

private theorem contDiffAt_boostFormula {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X} {E m : X → ℝ} {v : X → Space3} {k : X → Four}
    (hE : ContDiffAt ℝ ∞ E z) (hm : ContDiffAt ℝ ∞ m z)
    (hv : ContDiffAt ℝ ∞ v z) (hk : ContDiffAt ℝ ∞ k z)
    (hmass : ∀ x, invariantMass (E x, v x) = m x)
    (hm₀ : m z ≠ 0) (he₀ : E z + m z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => boostTo (E x, v x) (k x)) z := by
  simp only [boostTo, hmass]
  have hT := contDiff_fst.contDiffAt.comp z hk
  have hV := contDiff_snd.contDiffAt.comp z hk
  have hI := hv.inner ℝ hV
  exact (((hE.mul hT).add hI).div hm hm₀).prodMk
    (hV.add (((hT.add (hI.div (hE.add hm) he₀)).div hm hm₀).smul hv))

private theorem contDiffAt_chartBoost (ϑ : Cutoff) {n : ℕ}
    {z : RadialChart n} {k : RadialChart n → Four}
    (hk : ContDiffAt ℝ ∞ k z) :
    ContDiffAt ℝ ∞ (fun x => boostTo (momentumAt ϑ x.1.1 x.2) (k x)) z := by
  have hv : ContDiffAt ℝ ∞ (fun x : RadialChart n => x.1.1) z := by fun_prop
  exact contDiffAt_boostFormula (contDiff_chartEnergy ϑ).contDiffAt
    (contDiff_chartMass ϑ).contDiffAt hv hk (fun x => invariantMass_momentumAt ϑ x.1.1 x.2)
    (massAt_pos ϑ z.2).ne'
    (add_pos ((norm_nonneg _).trans_lt (momentumAt_future ϑ z.1.1 z.2))
      (massAt_pos ϑ z.2)).ne'

private theorem contDiffAt_chartRest (ϑ : Cutoff) {n : ℕ}
    {z : RadialChart n} {k : RadialChart n → Four}
    (hk : ContDiffAt ℝ ∞ k z) :
    ContDiffAt ℝ ∞ (fun x => rest (momentumAt ϑ x.1.1 x.2) (k x)) z := by
  have hv : ContDiffAt ℝ ∞ (fun x : RadialChart n => -x.1.1) z := by fun_prop
  refine contDiffAt_boostFormula (contDiff_chartEnergy ϑ).contDiffAt
    (contDiff_chartMass ϑ).contDiffAt hv hk (fun x => ?_) (massAt_pos ϑ z.2).ne'
    (add_pos ((norm_nonneg _).trans_lt (momentumAt_future ϑ z.1.1 z.2))
      (massAt_pos ϑ z.2)).ne'
  simp only [invariantMass, minkowski, inner_neg_left, inner_neg_right, neg_neg]
  exact invariantMass_momentumAt ϑ x.1.1 x.2

private theorem contDiffAt_radialShell (ϑ : Cutoff) {n : ℕ} {z : RadialChart n}
    (hz : z ∈ restLegDomain n) : ContDiffAt ℝ ∞ (radialShell ϑ) z := by
  apply contDiffAt_pi'
  intro j
  have hq : ContDiffAt ℝ ∞ (fun x : RadialChart n => x.1.2 j) z := by fun_prop
  have hk : ContDiffAt ℝ ∞ (fun x : RadialChart n => nullVec (x.1.2 j)) z :=
    (hq.norm ℝ (hz j)).prodMk hq
  exact contDiff_snd.contDiffAt.comp z
    (contDiffAt_chartBoost ϑ ((contDiff_chartMass ϑ).contDiffAt.smul hk))

set_option maxHeartbeats 1000000 in
private theorem radialShell_leg_ne_zero (ϑ : Cutoff) {n : ℕ}
    {z : RadialChart n} (hz : z ∈ restLegDomain n) (j : Fin n) :
    radialShell ϑ z j ≠ 0 := by
  let P := momentumAt ϑ z.1.1 z.2
  let m := massAt ϑ z.2
  have hP := momentumAt_future ϑ z.1.1 z.2
  change (boostTo P (m • nullVec (z.1.2 j))).2 ≠ 0
  rw [← nullVec_pos_smul (massAt_pos ϑ z.2)]
  exact momentum_ne_zero (pairBoost P hP) (smul_ne_zero (massAt_pos ϑ z.2).ne' (hz j))

set_option maxHeartbeats 900000 in
private theorem contDiffAt_screenChart (ϑ : Cutoff) {n : ℕ} {z : RadialChart n}
    (hz : z ∈ restLegDomain n) (l : Fin n) (a : Axis) :
    ContDiffAt ℝ ∞ (fun x => screenTransport (rest (momentumAt ϑ x.1.1 x.2))
      (radialShell ϑ x l) a) z := by
  let p := fun x : RadialChart n => radialShell ϑ x l
  have hp : ContDiffAt ℝ ∞ p z := (contDiffAt_pi.mp (contDiffAt_radialShell ϑ hz)) l
  have hp₀ := radialShell_leg_ne_zero ϑ hz l
  have hproj : ContDiffAt ℝ ∞ (fun x => axis a - (p x a / ‖p x‖^2) • p x) z :=
    contDiffAt_const.sub
    (((contDiffAt_piLp_apply (p := (2 : ENNReal)) (i := a)).comp z hp).div
      (hp.norm_sq ℝ) (pow_ne_zero _ (norm_pos_iff.mpr hp₀).ne') |>.smul hp)
  have hb := contDiffAt_chartRest ϑ ((contDiffAt_const :
    ContDiffAt ℝ ∞ (fun _ : RadialChart n => (0 : ℝ)) z).prodMk hproj)
  have hk := contDiffAt_chartRest ϑ ((hp.norm ℝ hp₀).prodMk hp)
  let P := momentumAt ϑ z.1.1 z.2
  have hP : ‖P.2‖ < P.1 := momentumAt_future ϑ z.1.1 z.2
  have hrev : ‖((P.1, -P.2) : Four).2‖ < ((P.1, -P.2) : Four).1 := by
    change ‖-P.2‖ < P.1
    rwa [norm_neg]
  have ht : (rest P (nullVec (p z))).1 ≠ 0 := by
    rw [rest, boostTo_null_energy _ hrev]
    exact norm_ne_zero_iff.mpr (momentum_ne_zero (inverseBoost (pairBoost P hP)) hp₀)
  exact (contDiff_snd.contDiffAt.comp z hb).sub
    (((contDiff_fst.contDiffAt.comp z hb).div (contDiff_fst.contDiffAt.comp z hk) ht).smul
      (contDiff_snd.contDiffAt.comp z hk))

private theorem contDiff_chartHalfDensity (ϑ : Cutoff) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : RadialChart n =>
      halfDensity n (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1) := by
  unfold halfDensity
  refine ((contDiff_chartMass ϑ).pow _).mul
    ((((contDiff_chartMass ϑ).pow 2).div (contDiff_const.mul (contDiff_chartEnergy ϑ))
      (fun z => (mul_pos (by positivity [Real.pi_pos])
        ((norm_nonneg _).trans_lt (momentumAt_future ϑ z.1.1 z.2))).ne')).sqrt (fun z => ?_))
  exact div_ne_zero (pow_ne_zero _ (massAt_pos ϑ z.2).ne')
    (mul_ne_zero (by positivity [Real.pi_pos])
      ((norm_nonneg _).trans_lt (momentumAt_future ϑ z.1.1 z.2)).ne')

private def radialSpinCoefficient (ϑ : Cutoff) {n : ℕ} (i j : Spins n)
    (z : RadialChart n) : ℂ :=
  (halfDensity n (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
    ∏ l, componentTransport (rest (momentumAt ϑ z.1.1 z.2)) (radialShell ϑ z l) (j l) (i l)

private theorem contDiffOn_radialSpinCoefficient (ϑ : Cutoff) {n : ℕ} (i j : Spins n) :
    ContDiffOn ℝ ∞ (radialSpinCoefficient ϑ i j) (restLegDomain n) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  unfold radialSpinCoefficient
  apply (Complex.ofRealCLM.contDiff.comp (contDiff_chartHalfDensity ϑ n)).contDiffAt.mul
  apply contDiffAt_prod
  intro l _
  have h (a b : Axis) := (contDiffAt_piLp_apply (p := (2 : ENNReal)) (i := b)).comp z
    (contDiffAt_screenChart ϑ hz l a)
  generalize j l = j'
  generalize i l = i'
  rcases j' with ⟨a,b⟩ | _ <;> rcases i' with ⟨r,s⟩ | _
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp z ((h a r).mul (h b s))
  all_goals exact contDiffAt_const

private theorem restWave_eq_radialSpin_sum (ϑ : Cutoff) {n : ℕ}
    (u : Sector n) (i : Spins n) (z : RadialChart n) :
    restWave ϑ z.1.1 z.1.2 u z.2 i =
      ∑ j : Spins n, radialSpinCoefficient ϑ i j z * u (radialShell ϑ z) j := by
  simp only [restWave, transport, radialSpinCoefficient, radialShell, Finset.mul_sum, mul_assoc]

/-- Smoothness of every radial component at fixed spatial total and nonzero
rest legs. Smoothness of the family on the ambient hard support is separate. -/
theorem contDiff_restWave_of_nonzero_rest_legs (ϑ : Cutoff) {n : ℕ}
    (v : Space3) {q : Shell n} (hq : ∀ l, q l ≠ 0) {u : Sector n} (i : Spins n)
    (hu : ∀ j, ContDiff ℝ ∞ (fun p => u p j)) :
    ContDiff ℝ ∞ (fun y => restWave ϑ v q u y i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let z : RadialChart n := ((v,q),y)
  let g : ℝ → RadialChart n := fun x => ((v,q),x)
  have hz : z ∈ restLegDomain n := hq
  have hg : ContDiffAt ℝ ∞ g y := by unfold g; fun_prop
  have hs : ContDiffAt ℝ ∞ (radialShell ϑ) z := contDiffAt_radialShell ϑ hz
  change ContDiffAt ℝ ∞ (fun x => restWave ϑ (g x).1.1 (g x).1.2 u (g x).2 i) y
  simp only [restWave_eq_radialSpin_sum]
  apply ContDiffAt.sum
  intro j _
  have hc := (contDiffOn_radialSpinCoefficient ϑ i j z hz).contDiffAt
    ((isOpen_restLegDomain n).mem_nhds hz)
  exact (hc.comp y hg).mul (((hu j).contDiffAt.comp z hs).comp y hg)

end QG.Scalar.Scattering
