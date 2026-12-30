import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
import QG.Scalar.Geometry.Dirichlet.PerturbCoefficient

/-! The physical entrance equation in dilated spatial coordinates. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private CylinderInitialSlice.newton_flux_regular from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation

/-- Dilate all eight auxiliary values by the same map on space. -/
def dilatedAux (a : Aux) (r : ℝ) : Aux :=
  ((fun x => a.1.1 (r • x), fun i x => a.1.2 i (r • x)),
   (fun x => a.2.1 (r • x), fun i x => a.2.2 i (r • x)))

@[simp] theorem auxiliarySlot_dilatedAux (a : Aux) (r : ℝ) (j : AuxiliarySlot) (x : Space3) :
    auxiliarySlot (dilatedAux a r) j x = auxiliarySlot a j (r • x) := by
  rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem vacuumFlux_contDiff_one {a : Aux} (ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j))
    (c : Constants) (j : AuxiliarySlot) (i : Axis) :
    ContDiff ℝ 1 (fun x => physicalVacuumFlux c a x i j) := by
  have hd (k : AuxiliarySlot) (b : Axis) : ContDiff ℝ 1 (partialD (auxiliarySlot a k) b) :=
    partialD_smooth (m := 1) (ha k) b
  have hLong (b : Bool) (k l : Axis) :
      ContDiff ℝ 1 (longitudinal (fun n => auxiliarySlot a (b,some n)) k l) := by
    unfold longitudinal
    exact ((hd (b,some l) k).add (hd (b,some k) l)).sub
      (contDiff_const.mul (divergence_smooth fun n => ha (b,some n)))
  rcases j with ⟨(_ | _), (_ | k)⟩
  · exact (contDiff_const.mul (hd (false,none) i)).add (contDiff_const.mul (hd (true,none) i))
  · exact contDiff_const.mul ((contDiff_const.mul (hLong false i k)).add (hLong true i k))
  · exact contDiff_const.mul (hd (false,none) i)
  · exact contDiff_const.mul (hLong false i k)

private theorem vacuumFlux_dilatedAux {a : Aux} (ha : ∀ j, ContDiff ℝ 1 (auxiliarySlot a j))
    (c : Constants) (r : ℝ) (x : Space3) (i : Axis) (j : AuxiliarySlot) :
    physicalVacuumFlux c (dilatedAux a r) x i j = r * physicalVacuumFlux c a (r • x) i j := by
  have hD (b : AuxiliarySlot) (k : Axis) :
      partialD (auxiliarySlot (dilatedAux a r) b) k x =
        r * partialD (auxiliarySlot a b) k (r • x) := by
    rw [show auxiliarySlot (dilatedAux a r) b = fun y => auxiliarySlot a b (r • y) from
      funext (auxiliarySlot_dilatedAux a r b)]
    exact congrFun (partialD_spatialDilate (r := r) (ha b) k) x
  have hL (b : Bool) (k l : Axis) :
      longitudinal (fun i => auxiliarySlot (dilatedAux a r) (b,some i)) k l x =
        r * longitudinal (fun i => auxiliarySlot a (b,some i)) k l (r • x) := by
    simp only [longitudinal, divergence, hD, ← Finset.mul_sum]
    ring
  rcases j with ⟨(_ | _), (_ | k)⟩
  · change -c.gamma⁻¹ * partialD (auxiliarySlot (dilatedAux a r) (false,none)) i x +
      (-2 / c.gamma) * partialD (auxiliarySlot (dilatedAux a r) (true,none)) i x = _
    rw [hD, hD]
    dsimp only [physicalVacuumFlux, auxiliarySlot]
    ring
  · change 2 * ((2 * c.gamma) *
      longitudinal (fun n => auxiliarySlot (dilatedAux a r) (false,some n)) i k x +
      longitudinal (fun n => auxiliarySlot (dilatedAux a r) (true,some n)) i k x) = _
    rw [hL, hL]
    dsimp only [physicalVacuumFlux, auxiliarySlot]
    ring
  · change (-2 / c.gamma) * partialD (auxiliarySlot (dilatedAux a r) (false,none)) i x = _
    rw [hD]
    dsimp only [physicalVacuumFlux, auxiliarySlot]
    ring
  · change 2 * longitudinal (fun n => auxiliarySlot (dilatedAux a r) (false,some n)) i k x = _
    rw [hL]
    dsimp only [physicalVacuumFlux, auxiliarySlot]
    ring

private theorem divergence_dilated {F : Vector3} (hF : ∀ i, ContDiff ℝ 1 (F i))
    (r : ℝ) (x : Space3) :
    divergence (fun i y => r * F i (r • y)) x = r ^ 2 * divergence F (r • x) := by
  unfold divergence
  simp_rw [partialD_scale, partialD_spatialDilate (r := r) (hF _), Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, ← pow_two, ← Finset.mul_sum]

private theorem partialD_add_at {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Axis) :
    partialD (fun y => f y + g y) k x = partialD f k x + partialD g k x := by
  rw [partialD, fderiv_fun_add hf hg, add_apply]
  rfl

/-- Perturbation coordinates for the actual density values. -/
def densityValuePerturbation (H : DensityValues) : ValueCoordinates :=
  (fun i j => H.metric i j - (1 : Mat3) i j, H.lapseCorrection, H.shift)

@[simp] theorem perturbValues_densityValuePerturbation (H : DensityValues) :
    perturbValues (densityValuePerturbation H) = H := by
  cases H with
  | mk H L X =>
    have hm : (1 : Mat3) + Matrix.of (fun i j => H i j - (1 : Mat3) i j) = H := by
      ext i j
      simp only [Matrix.add_apply, Matrix.of_apply]
      ring
    simp only [densityValuePerturbation, perturbValues, hm]

private theorem entry_scaleRates (r : ℝ) (D : DensityRates) (i : RateIndex) :
    (scaleRates r D).entry i = r * D.entry i := by
  rw [scaleRates, DensityRates.entry_shiftBy]
  rcases i with i | i | i | i | i | i <;> exact zero_add _

private theorem valueSource_scaleRates (c : Constants) (H : DensityValues)
    (D : DensityRates) (r : ℝ) (j : AuxiliarySlot) :
    valueSource c H (scaleRates r D) (scaleRates r D) j = r ^ 2 * valueSource c H D D j := by
  simp only [valueSource, entry_scaleRates, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem fluxSource_scaleRates (c : Constants) (H : DensityValues)
    (D : DensityRates) (r : ℝ) (l : AuxiliarySlot × Axis) :
    fluxSource c H (scaleRates r D) l = r * fluxSource c H D l := by
  simp only [fluxSource, entry_scaleRates, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- On every dilation the same entrance solves the physical Newton
equation with unchanged value coefficients and rates multiplied by the radius. -/
theorem CarrierEntranceSlice.dilatedNewtonEquation
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t r : ℝ) (j : AuxiliarySlot) :
    let Z := fun x => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • x))
    let D := fun x => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • x))
    ∀ x, divergence (fun i p => physicalVacuumFlux c (dilatedAux (a t) r) p i j) x =
      valueSource c (perturbValues (Z x)) (D x) (D x) j -
        divergence (fun i p => fluxSource c (perturbValues (Z p)) (D p) (j,i)) x := by
  dsimp only
  let H := baseDensityValues c (E.amplitude t) (a t)
  let D := baseDensityRates c (E.amplitude t) (a t)
  let F : Vector3 := fun i p => physicalVacuumFlux c (a t) p i j
  let G : Vector3 := fun i p => fluxSource c (H p) (D p) (j,i)
  have ha (l : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (a t) l) :=
    ((E.slice t).regular _ (auxiliarySlot_mem _ l)).1.of_le (by decide)
  have hF (i : Axis) : ContDiff ℝ 1 (F i) := vacuumFlux_contDiff_one ha c j i
  obtain ⟨_, hFG⟩ := CylinderInitialSlice.newton_flux_regular (E.slice t) j
  have hG (i : Axis) : ContDiff ℝ 1 (G i) := by
    have he : G i = (fun p => F i p + G i p) - F i := by ext p; simp
    rw [he]
    exact (hFG i).sub (hF i)
  intro x
  simp_rw [perturbValues_densityValuePerturbation, valueSource_scaleRates, fluxSource_scaleRates,
    vacuumFlux_dilatedAux (fun l => (ha l).of_le (by decide))]
  change divergence (fun i p => r * F i (r • p)) x =
    r ^ 2 * valueSource c (H (r • x)) (D (r • x)) (D (r • x)) j -
      divergence (fun i p => r * G i (r • p)) x
  rw [divergence_dilated hF, divergence_dilated hG]
  have h := E.newtonEquation hu t j (r • x)
  change divergence (fun i p => F i p + G i p) (r • x) = _ at h
  have hadd : divergence (fun i p => F i p + G i p) (r • x) =
      divergence F (r • x) + divergence G (r • x) := by
    unfold divergence
    simp_rw [partialD_add_at ((hF _).differentiable one_ne_zero _) ((hG _).differentiable one_ne_zero _),
      Finset.sum_add_distrib]
  rw [hadd] at h
  linarith only [congrArg (fun v : ℝ => r ^ 2 * v) h]

end QG.Scalar.Geometry.AuxiliaryPrice
