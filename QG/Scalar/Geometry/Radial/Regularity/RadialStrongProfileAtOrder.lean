import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormAtOrder
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileTime

/-! Bounded physical readouts and differentiable weighted paths at every finite order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

open private realInverseAngular realInverseAngular_toLp_ae realInverseAngular_norm
  spatialWeight_measurable
  spectralMultiplier spectralMultiplier_ae spectralMultiplier_norm weightedSpectrum_ae
  weightedSpectrum_measurable from QG.Scalar.Geometry.Dirichlet.Plancherel

open private radial_position_weight_bound radial_velocity_weight_bound
  from QG.Scalar.Geometry.Radial.Evolution.RadialFreeEnergyJets

variable {order : ℕ}

private def physicalDerivativeAtOrderLp (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight order w k‖ ≤ 1) : Phase →L[ℝ] PhysicalL2 :=
  realInverseAngular ∘L spectralMultiplier (weightedSpectrum_measurable order hw) hb ∘L fourierSlot sign i

private theorem physicalDerivativeAtOrderLp_ae {sign : ℝ} {i : Component} {w : Space3 → ℂ}
    {hw : Measurable w} {hb : ∀ k, ‖energyFourierWeight order w k‖ ≤ 1}
    {m : ℕ} {y : Amp} (hy : X order y) (hym : X m y)
    (hm : MemLp (energyFourierWeight m w) 2 volume) :
    ⇑(physicalDerivativeAtOrderLp sign i w hw hb (coordinates order y)) =ᵐ[volume]
      inverseReal (fun k => w k * (y k i + sign • realMate y k i)) := by
  let f := spectralMultiplier (weightedSpectrum_measurable order hw) hb (fourierSlot sign i (coordinates order y))
  let s := fun k => w k * (y k i + sign • realMate y k i)
  have he : ⇑f =ᵐ[volume] s :=
    (spectralMultiplier_ae _ _ _).trans (weightedSpectrum_ae hy sign i)
  have hs : MemLp s 2 volume := (memLp_congr_ae he).mp (Lp.memLp f)
  have hf : f = hs.toLp s := Lp.ext (he.trans hs.coeFn_toLp.symm)
  change ⇑(realInverseAngular f) =ᵐ[volume] inverseReal s
  rw [hf]
  exact realInverseAngular_toLp_ae (spectrum_integrable hym hm sign i) hs

private theorem physicalDerivativeAtOrderLp_norm (sign : ℝ) (i : Component) (w : Space3 → ℂ)
    (hw : Measurable w) (hb : ∀ k, ‖energyFourierWeight order w k‖ ≤ 1) :
    ‖physicalDerivativeAtOrderLp sign i w hw hb‖ ≤ 1 + ‖sign‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact (realInverseAngular_norm _).trans ((spectralMultiplier_norm (weightedSpectrum_measurable order hw) hb _).trans
    (((fourierSlot sign i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (fourierSlot_norm _ _) (norm_nonneg _))))

/-- Positive-order configuration derivatives through one more than the energy order. -/
def phasePositionDerivativeLpAtOrder (a : List Axis) (h₁ : 1 ≤ a.length) (hLength : a.length ≤ order+1)
    (i : Component) : Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeAtOrderLp 1 i (spatialWeight a positionFourierWeight)
    (spatialWeight_measurable a (by unfold positionFourierWeight; fun_prop))
    (radial_position_weight_bound h₁ hLength)

/-- Ordered momentum derivatives through the energy order. -/
def phaseVelocityDerivativeLpAtOrder (a : List Axis) (hLength : a.length ≤ order)
    (i : Component) : Phase →L[ℝ] PhysicalL2 :=
  physicalDerivativeAtOrderLp (-1) i (spatialWeight a velocityFourierWeight)
    (spatialWeight_measurable a measurable_const) (radial_velocity_weight_bound hLength)

theorem phasePositionDerivativeLpAtOrder_ae (a : List Axis) (h₁ : 1 ≤ a.length) (hLength : a.length ≤ order+1)
    (i : Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phasePositionDerivativeLpAtOrder a h₁ hLength i (coordinates order y)) =ᵐ[volume]
      spatialDerivative (position y i) a := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeAtOrderLp_ae (hy order) (hy (a.length + 2)) hw

theorem phaseVelocityDerivativeLpAtOrder_ae (a : List Axis) (hLength : a.length ≤ order)
    (i : Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseVelocityDerivativeLpAtOrder a hLength i (coordinates order y)) =ᵐ[volume]
      spatialDerivative (velocity y i) a := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  exact physicalDerivativeAtOrderLp_ae (hy order) (hy (a.length + 2)) hw

theorem phasePositionDerivativeLpAtOrder_norm (a : List Axis) (h₁ : 1 ≤ a.length) (hLength : a.length ≤ order+1)
    (i : Component) : ‖phasePositionDerivativeLpAtOrder a h₁ hLength i‖ ≤ 2 := by
  simpa only [phasePositionDerivativeLpAtOrder, norm_one, one_add_one_eq_two] using
    physicalDerivativeAtOrderLp_norm (order := order) 1 i _ _ _

theorem phaseVelocityDerivativeLpAtOrder_norm (a : List Axis) (hLength : a.length ≤ order) (i : Component) :
    ‖phaseVelocityDerivativeLpAtOrder a hLength i‖ ≤ 2 := by
  simpa only [phaseVelocityDerivativeLpAtOrder, norm_neg, norm_one, one_add_one_eq_two] using
    physicalDerivativeAtOrderLp_norm (order := order) (-1) i _ _ _

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

/-- The chosen ordered free profile as a bounded map on the completed
Fourier coordinates at the chosen order, including every scalar and TT slot. -/
def radialRawProfileCLM (i : RadialEnergySlot order) : Phase →L[ℝ] SpatialL2Real :=
  let l := List.ofFn i.1.1.2
  match i.2 with
  | none => phaseVelocityDerivativeLpAtOrder (order := order) l
      (by simpa only [l,List.length_ofFn] using Nat.le_of_lt_succ i.1.1.1.isLt) i.1.2
  | some j => phasePositionDerivativeLpAtOrder (order := order) (l ++ [j]) (by simp)
      (by simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right,l,List.length_ofFn]
        using Nat.le_of_lt_succ i.1.1.1.isLt) i.1.2

theorem radial_raw_profile_clm_ae {y : Amp} (hy : SmoothEnergy y) (i : RadialEnergySlot order) :
    ⇑(radialRawProfileCLM i (coordinates order y)) =ᵐ[volume] rawRadialProfile y i := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, j⟩
  cases j with
  | none =>
    exact phaseVelocityDerivativeLpAtOrder_ae (order := order) (List.ofFn l)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ n.isLt) c hy
  | some j =>
    simpa only [radialRawProfileCLM, rawRadialProfile, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil] using
      (phasePositionDerivativeLpAtOrder_ae (order := order) (List.ofFn l ++ [j]) (by simp)
        (by simpa using Nat.le_of_lt_succ n.isLt) c hy)

theorem radial_raw_profile_clm_norm (i : RadialEnergySlot order) : ‖radialRawProfileCLM i‖ ≤ 2 := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, j⟩
  cases j with
  | none =>
    exact phaseVelocityDerivativeLpAtOrder_norm (order := order) (List.ofFn l)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ n.isLt) c
  | some j =>
    exact phasePositionDerivativeLpAtOrder_norm (order := order) (List.ofFn l ++ [j]) (by simp)
      (by simpa using Nat.le_of_lt_succ n.isLt) c

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Strong differentiation of the symmetrized physical rows on a signed slab
from a prescribed derivative in the completed Fourier phase space. -/
theorem radial_symmetrized_profiles_strong_time_at_order
    (order : ℕ) (A : Canonical.BH.Continuation g J) (d T : ℝ) (w : ℝ → Amp) (F : ℝ → Phase)
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)))
    (hFree : ∀ s ∈ Icc (-T) T,
      HasDerivAt (fun t => coordinates order (toEnergy units (w t))) (F s) s) :
    ∃ U V : ℝ → RadialEnergySlot order → SpatialL2Real,
      ∀ s ∈ Icc (-T) T, ∀ i,
        HasDerivAt (fun t => U t i) (V s i) s ∧
        ⇑(U s i) =ᵐ[volume] radialSymmetrizedProfile A (d+s) (w s) i ∧
        ⇑(V s i) =ᵐ[volume] fun x =>
          Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) * radialRawProfileCLM i (F s) x +
            deriv (fun a => Real.sqrt (radialPrincipalWeight A a x i.1.2 i.2)) (d+s) *
              rawRadialProfile (toEnergy units (w s)) i x := by
  classical
  choose M hM hMd using fun i : RadialEnergySlot order =>
    radial_weighted_L2_path_hasDerivAt A d i.1.2 i.2
  let z (i : RadialEnergySlot order) (s : ℝ) := radialRawProfileCLM i (coordinates order (toEnergy units (w s)))
  let U (s : ℝ) (i : RadialEnergySlot order) := M i s (z i s)
  have hDeriv (s : Icc (-T) T) (i : RadialEnergySlot order) : HasDerivAt (z i)
      (radialRawProfileCLM i (F s)) s :=
    (radialRawProfileCLM i).hasFDerivAt.comp_hasDerivAt (s : ℝ) (hFree s s.2)
  choose v hv hvRep using fun (s : Icc (-T) T) i => hMd i s (z i) _ (hDeriv s i)
  let V (s : ℝ) (i : RadialEnergySlot order) := if hs : s ∈ Icc (-T) T then v ⟨s,hs⟩ i else 0
  refine ⟨U, V, fun s hs i => ⟨?_, ?_, ?_⟩⟩
  · simpa only [U, V, dite_eq_left hs] using hv ⟨s,hs⟩ i
  · filter_upwards [hM i s (z i s), radial_raw_profile_clm_ae (hSmooth s hs) i] with x h₁ h₂
    change U s i x = Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) *
      rawRadialProfile (toEnergy units (w s)) i x
    rw [show U s i x = _ from h₁, show z i s x = _ from h₂]
  · filter_upwards [hvRep ⟨s,hs⟩ i, radial_raw_profile_clm_ae (hSmooth s hs) i] with x h₁ h₂
    simp only [V, dite_eq_left hs, h₁, show z i s x = _ from h₂]

theorem radialRawProfileCLM_at_six (i : RadialEnergySlotSix) :
    radialRawProfileCLM (order := 6) i = radialRawProfileSixCLM i := by
  rcases i with ⟨⟨⟨n,l⟩,c⟩,j⟩
  cases j <;> rfl

end QG.Scalar.Geometry.Dirichlet
