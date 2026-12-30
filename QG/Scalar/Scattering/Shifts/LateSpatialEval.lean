import QG.Scalar.Scattering.Shifts.LateSpatialFormula

/-! Pointwise identification of the smoothed chart kernel with its Cartesian formula. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest
open private boostMomentum_pos from QG.Scalar.Scattering.Collision.Angular.AngularBoostMeasure
open private hardShift_chart_complement_cone from QG.Scalar.Scattering.Shifts.HardShiftChart
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private hardShiftShifted_jitter from QG.Scalar.Scattering.Shifts.HardShiftReverseRow
open private future_of_cone from QG.Scalar.Scattering.Shifts.HardShiftGeometry

/-- The incoming chart recovers the sampled rest-frame axis from the physical pair. -/
theorem late_spatial_axis {v : Space3} {z : Sample} (hz : (v,z) ∈ fieldShiftIn.domain) :
    lateSpatialAxis (fieldShiftIn.point (v,z)) = z.2.val := by
  let P : Four := (z.1,v)
  have hP : P ∈ futureCone := hz
  change unitDirection (rest (total (boostedRestPair P z.2))
    (nullVec (boostedRestPair P z.2 0))).2 = z.2.val
  rw [total_boostedRestPair P hP, rest_boostedRestPair_spatial P hP]
  exact direction_opposite_first _ (invariantMass_pos_of_future P hP) z.2

private theorem lateSpatialEval_massShell {P : Four} {q : Space3}
    (hP : P ∈ futureCone) (hQ : P - nullVec q ∈ futureCone) (hq : q ≠ 0)
    (a : Angle) : massShell (hardShiftTriple P q a) := by
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [hardShiftTriple, Fin.snoc_last] using hq
    · rw [hardShiftTriple, Fin.snoc_castSucc]
      exact norm_pos_iff.mp (boostMomentum_pos P hP
        ((massShell_boostedRestPair _ (hardShift_chart_complement_cone hP hQ) a).1 j))
  · rw [hardShiftTriple_total hP hQ]
    exact invariantMass_pos_of_future P hP

private theorem lateSpatialEval_entry (c : Constants) (k : Shell 3) (p : Shell 2)
    (i j : Fin 2) (u : Sample)
    (hP : shifted c k i u.1 = total p) (haxis : lateSpatialAxis p = u.2.val)
    (a d : Component) :
    spinEntry c k i j u.1 u.2 a d = lateSpatialSpinEntry k p j a d := by
  have h (r : Axis) : spinVector c k i j u.1 u.2 r = lateSpatialSpin k p j r := by
    unfold spinVector lateSpatialSpin
    rw [hP, haxis]
  rcases a with ⟨a₁,a₂⟩ | a <;> rcases d with ⟨d₁,d₂⟩ | d
  · simp only [spinEntry, lateSpatialSpinEntry, h]
  · rfl
  · rfl
  · rfl

private theorem lateSpatialEval_density (c : Constants) (k : Shell 3) (p : Shell 2)
    (i : Fin 2) (z : Sample) (hE : (total p).1 = z.1) (haxis : lateSpatialAxis p = z.2.val)
    (hn : ‖direction k‖ = 1) (hτ : Canonical.HardShift.ratio k ∈ Ioo (0 : ℝ) 1) :
    (hardShiftIncomingDensity c k i z).toReal = lateSpatialDensity c i k p := by
  have hs : 0 ≤ hardShiftJitterSlope c k := by
    unfold hardShiftJitterSlope radius logFactor
    positivity
  have hcap : (∫ w, capBump (Canonical.HardShift.ratio k) (direction k) w ∂phaseTwo) =
      lateSpatialCapMass * (Canonical.HardShift.ratio k)^2 :=
    (Classical.choose_spec late_spatial_cap).2 _ ⟨hτ.1,hτ.2.le⟩ _ hn
  rw [hardShiftIncomingDensity, hardShiftEnergyDensity, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (hardShift_jitter_nonneg _) hs),
    ENNReal.toReal_ofReal (hardShift_angular_nonneg _ _ _),
    lateSpatialDensity, lateSpatialJitter, hE, haxis, angular, hcap]
  rfl

private theorem lateSpatialEval_density_inactive (c : Constants) (k : Shell 3)
    (i : Fin 2) (z : Sample) (hτ : 0 < Canonical.HardShift.ratio k)
    (hu : ¬activeSample k (hardShiftToJitter c k i z)) :
    hardShiftIncomingDensity c k i z = 0 := by
  by_cases hj : |(hardShiftToJitter c k i z).1| < 1/2
  · have ha : (Canonical.HardShift.ratio k)^2 ≤ 1 - ⟪direction k,z.2.val⟫_ℝ :=
      le_of_not_gt (fun h => hu ⟨hj,h⟩)
    rw [hardShiftIncomingDensity, hardShift_angular_eq_zero _ _ _ hτ.ne' ha,
      ENNReal.ofReal_zero, mul_zero]
  · have hz := hardShift_jitter_eq_zero (le_of_not_gt hj)
    change jitter ((z.1 - hardShiftBaseEnergy k i) / hardShiftJitterSlope c k) = 0 at hz
    rw [hardShiftIncomingDensity, hardShiftEnergyDensity, hz, zero_div, ENNReal.ofReal_zero, zero_mul]

set_option maxHeartbeats 900000 in
/-- The smoothed fixed-total kernel equals the Cartesian entry times the two
physical Jacobians everywhere on the chart domains. -/
theorem late_spatial_eval {c : Constants} {B ε η : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hη : 0 < η)
    (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2) (b : Shell n × Space3)
    (o : HardShiftOutgoingFibre) (z : Sample)
    (hz : (b.2,z) ∈ fieldShiftIn.domain) (ho : (b.2,o) ∈ fieldShiftOut.domain) :
    let k := fieldShiftOut.point (b.2,o)
    let p := fieldShiftIn.point (b.2,z)
    lateSpatialKernel c B ε η n i a s (b,o,z) =
      (jac c k : ℂ) * (jac c p : ℂ) * (lateSpatialFormula c B ε η i a s k p : ℂ) := by
  intro k p
  have hout : hardShiftToOutput b.2 o ∈ hardShiftOutputDomain := ho
  have hkt : total k = (o.1,b.2) := hardShiftTriple_total hout.1 hout.2 o.2.2
  have hkE : energy k = o.1 := congrArg Prod.fst hkt
  change (lateSpatialMask ε η k : ℂ) * fieldShiftKernel c B ε n i a s (b,o,z) = _
  by_cases he : ε < o.1
  · rw [fieldShiftKernel, ite_eq_left he]
    by_cases hmark : k 2 = 0
    · have hj : jac c k = 0 := by
        unfold jac
        exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp [hmark])
      have hcoeff : hardShiftReverseCoeff c B c.mass b.2 i a s o z = 0 :=
        ite_eq_right (fun h => h.2.1.1 2 hmark)
      simp only [hcoeff, Complex.ofReal_zero, hj, mul_zero, zero_mul]
    by_cases hmask : hardShiftMask c B (arguments k) = 0
    · have hcoeff : hardShiftReverseCoeff c B c.mass b.2 i a s o z = 0 :=
        ite_eq_right (fun h => h.2.2.1 hmask)
      simp only [hcoeff, lateSpatialFormula, hmask, mul_zero, zero_div, zero_mul, Complex.ofReal_zero]
    have hlast : k 2 = o.2.1 := by
      change hardShiftTriple (o.1,b.2) o.2.1 o.2.2 (Fin.last 2) = o.2.1
      rw [hardShiftTriple, Fin.snoc_last]
    have hq : o.2.1 ≠ 0 := fun h => hmark (hlast.trans h)
    have hk : massShell k := lateSpatialEval_massShell hout.1 hout.2 hq o.2.2
    have hPin : ((z.1,b.2) : Four) ∈ futureCone := hz
    have hp : massShell p := massShell_boostedRestPair _ hPin z.2
    have hpt : total p = (z.1,b.2) := total_boostedRestPair _ hPin z.2
    have haxis : lateSpatialAxis p = z.2.val := late_spatial_axis hz
    have hgeom := hardShiftMask_geometry c hB hb k hk hmask
    have hpos : arguments k ∈ positiveWindow :=
      ⟨(norm_nonneg _).trans_lt (future_total_of_massShell hk), hk.2, norm_pos_iff.mpr hmark⟩
    have houter := hardShiftMask_support c hB ⟨subset_tsupport _ hmask, hpos⟩
    have hcut : energy k ≤ c.mass := by
      have hkB : energy k < B/2 := houter.1
      linarith only [hB, hb, hkB]
    let u := hardShiftToJitter c k i z
    have hshift : shifted c k i u.1 = total p := by rw [hardShiftShifted_jitter c k hmark, hkt, hpt]
    have hfuture : future (shifted c k i u.1) := by rw [hshift, hpt]; exact future_of_cone hPin
    have hdensity := lateSpatialEval_density c k p i z (congrArg Prod.fst hpt) haxis
      hgeom.1.2.2.1 hgeom.2.1
    let F := (-c.vertex * hardShiftMask c B (arguments k) / (2*radius k)) * soft k i (a 2) *
      (∏ j : Fin 2, lateSpatialSpinEntry k p j (s j) (a j.castSucc)) * lateSpatialDensity c i k p
    have hcoeff : hardShiftReverseCoeff c B c.mass b.2 i a s o z = F := by
      classical
      let G := hardShiftToOutput b.2 o ∈ hardShiftOutputDomain ∧ massShell k ∧
        hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
        activeSample k u ∧ future (shifted c k i u.1)
      change (if G then
          (-c.vertex * hardShiftMask c B (arguments k) / (2*radius k)) * soft k i (a 2) *
            (∏ j : Fin 2, spinEntry c k i j u.1 u.2 (s j) (a j.castSucc)) *
            (hardShiftIncomingDensity c k i z).toReal
        else 0) = F
      by_cases hu : activeSample k u
      · have hguard : G := ⟨hout,hk,hmask,hcut,hu,hfuture⟩
        have hspin (j : Fin 2) := lateSpatialEval_entry c k p i j u hshift haxis (s j) (a j.castSucc)
        simp only [ite_eq_left hguard, hdensity, hspin, F]
      · have hn : ¬G := fun h => hu h.2.2.2.2.1
        have hz₀ := lateSpatialEval_density_inactive c k i z hgeom.2.1.1 hu
        have hF : lateSpatialDensity c i k p = 0 := by rw [← hdensity, hz₀, ENNReal.toReal_zero]
        simp only [ite_eq_right hn, F, hF, mul_zero]
    have hj : jac c k * jac c p ≠ 0 :=
      mul_ne_zero (jac_pos_of_legs c hk.1).ne' (jac_pos_of_legs c hp.1).ne'
    rw [hcoeff]
    change (lateSpatialMask ε η k : ℂ) * (F : ℂ) =
      (jac c k : ℂ) * (jac c p : ℂ) *
        ((lateSpatialMask ε η k * F / (jac c k * jac c p) : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hj]
  · have hnonpos : (energy k - ε)/η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hkE ▸ le_of_not_gt he)) hη.le
    have hramp : lateSpatialMask ε η k = 0 := by
      unfold lateSpatialMask lateSpatialRamp
      rw [max_eq_right hnonpos, min_eq_left zero_le_one, zero_mul]
    simp only [fieldShiftKernel, ite_eq_right he, mul_zero, lateSpatialFormula,
      hramp, zero_mul, zero_div, Complex.ofReal_zero]

end QG.Scalar.Scattering
