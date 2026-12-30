import QG.Canonical.RadialForms
import QG.Scalar.Scattering.Radial.RadialFreeLimit
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates

/-! Exact phase cancellation and signed remainder in the actual active form. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.RadialForms

variable {c : Constants} {x : Realized c} {r s : ℕ}

/-- Free modulation of invariant labels by their exact laboratory energy.
Time here is in the same units as `freeRadialPhase`. -/
def labTimedSector (t : ℝ) {n : ℕ} (u : Sector n) : Sector n :=
  fun p i => cis (-(t * (total p).1)) * u p i

/-- The exact chart takes a physical freely timed column to the scalar
free modulation at its fixed laboratory spatial total and rest shape. -/
theorem restWave_labTimed (ϑ : Cutoff) (P : Space3) {n : ℕ} (q : Shell n)
    (hq : total q = (1, 0)) (u : Sector n) (t y : ℝ) (i : Spins n) :
    restWave ϑ P q (labTimedSector t u) y i =
      freeRadialColumn ϑ P (fun y => restWave ϑ P q u y i) t y := by
  unfold restWave freeRadialColumn transport labTimedSector
  simp only [total_shellAt_momentumAt ϑ q hq]
  rw [mul_left_comm (cis _)]
  apply congrArg ((halfDensity n (massAt ϑ y) (momentumAt ϑ P y).1 : ℂ) * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem labTimedSector_contraction (t : ℝ) (K : KernelRS r s)
    (u : Sector r) (v : Sector s) (q : Shell r × Shell s) (hq : total q.1 = total q.2) :
    contraction K (labTimedSector t u) (labTimedSector t v) q = contraction K u v q := by
  unfold contraction
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let a := cis (-(t * (total q.2).1))
  have ha : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_pow, Complex.ofReal_one]
  simp only [labTimedSector, hq, map_mul]
  change (conj a * conj (v q.2 j)) * K q.1 q.2 i j * (a * u q.1 i) = _
  calc
    _ = (conj a * a) * (conj (v q.2 j) * K q.1 q.2 i j * u q.1 i) := by ring
    _ = _ := by rw [ha, one_mul]

/-- In the exact conserving packet measure the free phase cancels before
integration. This applies to both active legs and to unequal arities. -/
theorem radial_entry_labTimed (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (K : KernelRS r s) (u : Sector r) (v : Sector s) (t : ℝ) :
    entry p K (labTimedSector t u) (labTimedSector t v) = entry p K u v := by
  exact integral_congr_ae ((p.coarea r s hr hs).1.mono fun q hq =>
    labTimedSector_contraction t K u v q hq.2.2)

/-- The signed residual in the freely propagated column, before removing
the harmless final free phase. -/
def timedActiveRadialResidual (ϑ : Cutoff) (w : Option ℝ) (t : ℝ) (z : ℂ)
    {n : ℕ} (u : Sector n) : Sector n :=
  transform ϑ w (labTimedSector t u) - z • labTimedSector t u

private theorem contraction_add_right_radial (K : KernelRS r s) (u : Sector r)
    (v v' : Sector s) (q : Shell r × Shell s) :
    contraction K u (v + v') q = contraction K u v q + contraction K u v' q := by
  simp only [contraction, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private theorem contraction_add_left_radial (K : KernelRS r s) (u u' : Sector r)
    (v : Sector s) (q : Shell r × Shell s) :
    contraction K (u + u') v q = contraction K u v q + contraction K u' v q := by
  simp only [contraction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem contraction_smul_right_radial (K : KernelRS r s) (u : Sector r)
    (v : Sector s) (z : ℂ) (q : Shell r × Shell s) :
    contraction K u (z • v) q = conj z * contraction K u v q := by
  simp only [contraction, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private theorem contraction_smul_left_radial (K : KernelRS r s) (u : Sector r)
    (v : Sector s) (z : ℂ) (q : Shell r × Shell s) :
    contraction K (z • u) v q = z * contraction K u v q := by
  simp only [contraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The actual two-slot principal-value form splits into its signed canonical
entry and exactly two residual entries. The integrability premises are for
the untransformed entry and both residual contractions on the actual law. -/
theorem timed_activeRadial_entry_split (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) (w : Option ℝ) (K : KernelRS r s) (u : Sector r) (v : Sector s) (t : ℝ)
    (z : ℂ) (hz : conj z = -z)
    (hentry : readable p K u v)
    (hR : readable p K (labTimedSector t u) (timedActiveRadialResidual ϑ w t z v))
    (hL : readable p K (timedActiveRadialResidual ϑ w t z u) (labTimedSector t v)) :
    active p ϑ w K (labTimedSector t u) (labTimedSector t v) =
      -(z / 2) * entry p K u v +
        (entry p K (labTimedSector t u) (timedActiveRadialResidual ϑ w t z v) -
          entry p K (timedActiveRadialResidual ϑ w t z u) (labTimedSector t v)) / 4 := by
  let U := labTimedSector t u
  let V := labTimedSector t v
  let dU := timedActiveRadialResidual ϑ w t z u
  let dV := timedActiveRadialResidual ϑ w t z v
  have htint : Integrable (contraction K U V) (p.measure r s) :=
    hentry.congr ((p.coarea r s hr hs).1.mono fun q hq =>
      (labTimedSector_contraction t K u v q hq.2.2).symm)
  have hu : transform ϑ w U = dU + z • U := by simp [dU, U, timedActiveRadialResidual]
  have hv : transform ϑ w V = dV + z • V := by simp [dV, V, timedActiveRadialResidual]
  have hR' : entry p K U (transform ϑ w V) = entry p K U dV + conj z * entry p K U V := by
    unfold entry
    rw [hv]
    simp_rw [contraction_add_right_radial, contraction_smul_right_radial]
    rw [integral_add hR (htint.const_mul _), integral_const_mul]
  have hL' : entry p K (transform ϑ w U) V = entry p K dU V + z * entry p K U V := by
    unfold entry
    rw [hu]
    simp_rw [contraction_add_left_radial, contraction_smul_left_radial]
    rw [integral_add hL (htint.const_mul _), integral_const_mul]
  change (entry p K U (transform ϑ w V) - entry p K (transform ϑ w U) V) / 4 = _
  rw [hR', hL', hz, show entry p K U V = entry p K u v from radial_entry_labTimed p hr hs K u v t]
  ring

/-- The two residual entry prices transfer directly to the signed physical
active form, with the canonical factor one quarter. -/
theorem timed_activeRadial_entry_price (p : Packets x) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ϑ : Cutoff) (w : Option ℝ) (K : KernelRS r s) (u : Sector r) (v : Sector s) (t : ℝ)
    (z : ℂ) (hz : conj z = -z) (hentry : readable p K u v)
    (hR : readable p K (labTimedSector t u) (timedActiveRadialResidual ϑ w t z v))
    (hL : readable p K (timedActiveRadialResidual ϑ w t z u) (labTimedSector t v))
    (BR BL : ℝ)
    (hBR : ‖entry p K (labTimedSector t u) (timedActiveRadialResidual ϑ w t z v)‖ ≤ BR)
    (hBL : ‖entry p K (timedActiveRadialResidual ϑ w t z u) (labTimedSector t v)‖ ≤ BL) :
    ‖active p ϑ w K (labTimedSector t u) (labTimedSector t v) + (z/2) * entry p K u v‖ ≤
      (BR + BL) / 4 := by
  rw [timed_activeRadial_entry_split p hr hs ϑ w K u v t z hz hentry hR hL]
  let R := entry p K (labTimedSector t u) (timedActiveRadialResidual ϑ w t z v)
  let L := entry p K (timedActiveRadialResidual ϑ w t z u) (labTimedSector t v)
  change ‖-(z/2) * entry p K u v + (R-L)/4 + (z/2) * entry p K u v‖ ≤ _
  rw [show -(z/2) * entry p K u v + (R-L)/4 + (z/2) * entry p K u v = (R-L)/4 by ring,
    norm_div, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hBR hBL)) (by norm_num : (0 : ℝ) ≤ 4)

/-- The negative-date form minus the positive-date form has leading
coefficient `I` on the actual canonical on-energy entry. -/
theorem timed_activeRadial_two_end_price (p : Packets x)
    (ϑ : Cutoff) (w : Option ℝ) (K : KernelRS r s) (u : Sector r) (v : Sector s)
    (tMinus tPlus : ℝ) {BMinus BPlus : ℝ}
    (hMinus : ‖active p ϑ w K (labTimedSector tMinus u) (labTimedSector tMinus v) -
        (Complex.I / 2) * entry p K u v‖ ≤ BMinus)
    (hPlus : ‖active p ϑ w K (labTimedSector tPlus u) (labTimedSector tPlus v) +
        (Complex.I / 2) * entry p K u v‖ ≤ BPlus) :
    ‖active p ϑ w K (labTimedSector tMinus u) (labTimedSector tMinus v) -
      active p ϑ w K (labTimedSector tPlus u) (labTimedSector tPlus v) -
      Complex.I * entry p K u v‖ ≤ BMinus + BPlus := by
  let A := active p ϑ w K (labTimedSector tMinus u) (labTimedSector tMinus v)
  let B := active p ϑ w K (labTimedSector tPlus u) (labTimedSector tPlus v)
  let e := entry p K u v
  change ‖A - B - Complex.I * e‖ ≤ _
  rw [show A - B - Complex.I * e = (A - (Complex.I/2) * e) - (B + (Complex.I/2) * e) by ring]
  exact (norm_sub_le _ _).trans (add_le_add hMinus hPlus)

end QG.Scalar.Scattering
