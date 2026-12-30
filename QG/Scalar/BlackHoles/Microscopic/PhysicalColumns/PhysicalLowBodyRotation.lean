import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyWave
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialTensorRotation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-! The same real spin-two transformation acts in both low bands. The spin
contraction between the two multiplets is a singlet on the original field. -/

noncomputable section

open MeasureTheory Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Boson QG.Scalar.Binding QG.Scalar.Records QG.Scalar.Scattering
open QG.Scalar.Binding.BindingSourceRotation
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Microscopic.PhysicalLowBodyRotation

open PhysicalLowBodyModes
open private dilation from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyModes
open private orderedWave legs lower upper half_symmetrized
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyWave
open private axial_harmonic_mix from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialTensorRotation

variable {c : Constants} (H : Harmonics) (s : IdleLaw.Setting)

private def mixing (U : Space3 ≃ₗᵢ[ℝ] Space3) : Matrix (Fin 5) (Fin 5) ℝ :=
  partnerAngularRotation H 2 U.symm

private theorem oddTensor_rotate (R : VacancyRotation) (p : Space3) (m : Fin 5) :
    (axisRotation R.val).mat (tensorHarmonic H (angularIndex m) (R.val.symm p)) =
      ∑ l, mixing H R.val m l • tensorHarmonic H (angularIndex l) p := by
  let Y (l : Fin 5) := H.atMode (angularIndex l)
  have hY (l : Fin 5) : ContDiff ℝ 2 (Y l) := H.smooth 2 l 2
  have he := entrance_oddHarmonic_rotation R (hY m) (R.val.symm p)
  change oddHarmonic (Y m ∘ R.val.symm) (R.val (R.val.symm p)) =
    (axisRotation R.val).mat (oddHarmonic (Y m) (R.val.symm p)) at he
  have hYrot : Y m ∘ R.val.symm = fun q => ∑ l, mixing H R.val m l * Y l q :=
    funext (partnerAngularRotation_read H 2 R.val.symm m)
  rw [R.val.apply_symm_apply, hYrot, axial_harmonic_mix _ hY] at he
  let d := angular (angularIndex 0)
  let a := -(Real.sqrt (2/(d*(d-2))) / 2)
  have hT (i : Fin 5) (q : Space3) :
      tensorHarmonic H (angularIndex i) q = a • oddHarmonic (Y i) q := by
    ext u v
    simp [a, d, Y, tensorHarmonic, oddHarmonic, angular, angularIndex]
    ring
  simp only [QG.Geometry.SpatialSimilarity.mat] at he
  simp only [hT, QG.Geometry.SpatialSimilarity.mat, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm _ a, ← Finset.smul_sum]
  exact congrArg (a • ·) he.symm

private theorem angular_rotate (R : VacancyRotation) (p : Space3) (m : Fin 5)
    (σ : Component) :
    (∑ η, spinEntry R.val σ η * (angularFiber H (angularIndex m) (R.val.symm p) η : ℂ)) =
      ∑ l, (mixing H R.val m l : ℂ) * angularFiber H (angularIndex l) p σ := by
  rcases σ with ⟨u,v⟩ | ⟨⟩
  · have he := congrArg (fun M : Mat3 => (M u v : ℂ)) (oddTensor_rotate H R p m)
    simp only [QG.Geometry.SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, QG.Geometry.SpatialSimilarity.R, axisRotation,
      Matrix.of_apply] at he
    have hTT (i : Fin 5) (q : Space3) (a b : Axis) :
        angularFiber H (angularIndex i) q (Sum.inl (a,b)) =
          tensorHarmonic H (angularIndex i) q a b := rfl
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, hTT, spinEntry]
    rw [← he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp [Fintype.sum_sum_type, spinEntry, angularFiber, angularIndex]

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

private def radial (a : Body.Reserve H) (c : Constants) (upper : Bool) (j : ℕ) (ρ : ℝ) : ℂ :=
  let D := dilation a s upper
  ((D ^ (3/2 : ℝ) : ℝ) : ℂ) * ((c.length ^ (3/2 : ℝ) : ℝ) : ℂ) *
    a.g 0 (j+40) (c.length * (D * ρ)) / (c.length * (D * ρ) : ℝ)

private theorem dilation_direction (L : ℝ) (hL : 0 < L) (k : Space3) :
    ‖L • k‖⁻¹ • (L • k) = ‖k‖⁻¹ • k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, smul_smul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hL.ne', mul_one]

private theorem modeIn_radial (a : Body.Reserve H) (c : Constants) (upper : Bool) (j : ℕ)
    (m : Fin 5) (k : Space3) (σ : Component) :
    modeIn a c s upper j m k σ = radial H s a c upper j ‖k‖ *
      angularFiber H (angularIndex m) (‖k‖⁻¹ • k) σ := by
  have hd : 0 < dilation a s upper := by
    have hδ := (a.small 0).1.1
    have hR := radiusScale_pos s
    unfold dilation
    cases upper <;> positivity
  unfold modeIn ReservedRegister.reservedMode dilate QG.ScalarModel.BH.mode radial
  rw [dilation_direction _ (length_pos c), dilation_direction _ hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (length_pos c), abs_of_pos hd]
  ring

private theorem modeIn_spin (a : Body.Reserve H) (c : Constants) (upper : Bool) (j : ℕ)
    (R : VacancyRotation) (m : Fin 5) (k : Space3) (σ : Component) :
    (∑ η, spinEntry R.val σ η * modeIn a c s upper j m (R.val.symm k) η) =
      ∑ l, (mixing H R.val m l : ℂ) * modeIn a c s upper j l k σ := by
  have hnorm : ‖R.val.symm k‖ = ‖k‖ := R.val.symm.norm_map k
  simp only [modeIn_radial, hnorm]
  have hdir : ‖k‖⁻¹ • R.val.symm k = R.val.symm (‖k‖⁻¹ • k) := by
    rw [map_smul]
  rw [hdir]
  simp_rw [mul_left_comm _ (radial H s a c upper j ‖k‖)]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg (radial H s a c upper j ‖k‖ * ·) (angular_rotate H R (‖k‖⁻¹ • k) m σ)

theorem modeIn_rotate (a : Body.Reserve H) (c : Constants) (upper : Bool) (j : ℕ)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (m : Fin 5) :
    transformAmp A (modeIn a c s upper j m) =ᵐ[volume]
      ∑ l, (partnerAngularRotation H 2 (vacancyLorentzRotation A hA).val.symm m l : ℂ) •
        modeIn a c s upper j l := by
  let R := vacancyLorentzRotation A hA
  let U := R.val
  filter_upwards [ae_momentum_ne_zero,
    U.symm.measurePreserving.quasiMeasurePreserving.ae (modeIn_valid a c s upper j m).2]
    with k hk hs
  funext σ
  rw [transformAmp_rest A hA _ hk hs]
  simpa only [mixing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    modeIn_spin H s a c upper j R m k σ

private theorem mixing_columns (U : Space3 ≃ₗᵢ[ℝ] Space3) (i l : Fin 5) :
    (∑ m, (mixing H U m i : ℂ) * (mixing H U m l : ℂ)) = if i = l then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => (M i l : ℂ))
    (partnerAngularRotation_transpose_mul H 2 U.symm)
  by_cases he : i = l <;> simpa [mixing, Matrix.mul_apply, Matrix.one_apply, he] using h

private theorem contract_mixing (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : Fin 5 → ℂ) :
    (∑ m, (∑ i, (mixing H U m i : ℂ) * u i) *
      (∑ l, (mixing H U m l : ℂ) * v l)) = ∑ i, u i * v i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (∑ m, (mixing H U m l : ℂ) * (mixing H U m i : ℂ)) * (u l * v i) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    _ = u i * v i := by
      simp [mixing_columns]

private theorem spinMix_product (U : Space3 ≃ₗᵢ[ℝ] Space3) (f : Fin 2 → Amp)
    (k : Shell 2) (σ : Spins 2) :
    spinMix U (productSector f (vacancyShellIsometry U.symm 2 k)) σ =
      (∑ η, spinEntry U (σ 0) η * f 0 (U.symm (k 0)) η) *
        (∑ η, spinEntry U (σ 1) η * f 1 (U.symm (k 1)) η) := by
  let e := piFinTwoEquiv (fun _ => Component)
  have he (a b : Component) : e.symm (a,b) = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  unfold spinMix
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, he, spinWeight, productSector, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    change (spinEntry U (σ 0) a * spinEntry U (σ 1) b) *
      (f 0 (U.symm (k 0)) a * f 1 (U.symm (k 1)) b) = _
    ring

private theorem ordered_fixed (R : VacancyRotation) (j : ℕ) (flip : Bool)
    (k : Shell 2) (σ : Spins 2) :
    spinMix R.val (orderedWave (c := c) H s j flip (vacancyShellIsometry R.val.symm 2 k)) σ =
      orderedWave (c := c) H s j flip k σ := by
  unfold orderedWave
  have hs : spinMix R.val
      ((∑ m, productSector (legs (c := c) H s j m flip)) (vacancyShellIsometry R.val.symm 2 k)) σ =
      ∑ m, spinMix R.val
        (productSector (legs (c := c) H s j m flip) (vacancyShellIsometry R.val.symm 2 k)) σ := by
    simp only [spinMix, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hs]
  simp only [spinMix_product, Finset.sum_apply, productSector, Fin.prod_univ_two]
  cases flip <;> simp only [legs, lower, upper, Bool.false_eq_true, ite_false, ite_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, modeIn_spin] <;>
    exact contract_mixing H R.val _ _

private theorem packet_fixed (R : VacancyRotation) (j : ℕ) (k : Shell 2) (σ : Spins 2) :
    spinMix R.val (PhysicalLowBodyWave.packet (c := c) H s j
      (vacancyShellIsometry R.val.symm 2 k)) σ =
        PhysicalLowBodyWave.packet (c := c) H s j k σ := by
  let u := vacancyShellIsometry R.val.symm 2 k
  have hs (z : ℂ) (f g : Shell 2 → Spins 2 → ℂ) :
      spinMix R.val (fun t => z * (f u t + g u t)) σ =
        z * (spinMix R.val (f u) σ + spinMix R.val (g u) σ) := by
    simp only [spinMix, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [PhysicalLowBodyWave.packet, half_symmetrized]
  let z : ℂ := (Real.sqrt (2/5) : ℂ) * (2 : ℂ)⁻¹
  let f := orderedWave (c := c) H s j false
  let g := orderedWave (c := c) H s j true
  have hcoef (p : Shell 2) : (Real.sqrt (2/5) : ℂ) • ((2 : ℂ)⁻¹ • (f p + g p)) =
      fun t => z * (f p t + g p t) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_assoc, z]
  change spinMix R.val ((Real.sqrt (2/5) : ℂ) • ((2 : ℂ)⁻¹ • (f u + g u))) σ =
    ((Real.sqrt (2/5) : ℂ) • ((2 : ℂ)⁻¹ • (f k + g k))) σ
  rw [hcoef, hcoef]
  rw [hs, ordered_fixed, ordered_fixed]

/-- Each normalized two-band TT contraction is invariant under the actual
rest-Lorentz action on the realized Fock space. -/
theorem vector_singlet (x : Realized c) (j : ℕ) :
    QG.Canonical.BodyPlacement.RotationSinglet x (PhysicalLowBodyWave.vector H s x j) := by
  intro A hA
  let R := vacancyLorentzRotation A hA
  let v := PhysicalLowBodyWave.vector H s x j
  apply wave_extensionality x.F
  intro n
  have hmp := (vacancyShellIsometry_measurePreserving R.val.symm n).quasiMeasurePreserving
  by_cases hn : n = 2
  · subst n
    have hw := PhysicalLowBodyWave.vector_two H s x j
    filter_upwards [wave_boost_rest x.F A hA 2 v, hmp.ae hw, hw] with k hb hp hk
    funext σ
    change x.F.wave 2 (x.F.boost A v) k σ = x.F.wave 2 v k σ
    change x.F.wave 2 v (vacancyShellIsometry R.val.symm 2 k) = _ at hp
    rw [hb σ, hp, hk]
    exact packet_fixed H s R j k σ
  · have hw := PhysicalLowBodyWave.vector_other H s x j n hn
    filter_upwards [wave_boost_rest x.F A hA n v, hmp.ae hw, hw] with k hb hp hk
    funext σ
    change x.F.wave n (x.F.boost A v) k σ = x.F.wave n v k σ
    change x.F.wave n v (vacancyShellIsometry R.val.symm n k) = 0 at hp
    rw [hb σ, hp, hk]
    simp [spinMix]

/-- The physical low axes can be passed directly to the body assembler. -/
def lowAxes (x : Realized c) : PhysicalBodyAxes.LowAxes x s where
  vector := PhysicalLowBodyWave.vector H s x
  orthonormal := PhysicalLowBodyWave.vector_orthonormal H s x
  low j := ⟨vector_singlet H s x j, PhysicalLowBodyWave.vector_smooth H s x j,
    PhysicalLowBodyWave.vector_support H s x j⟩

/-- Assemble the vacuum and concrete low axes on the selected opening with
the supplied physical large axes on that same opening. -/
def bodies {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    (P : QG.Canonical.BH.IdleLaw.Opening B s) {b : Radius} {p : Body.Calibration b}
    {τ C : ℝ} (U : PhysicalBodyAxes.LargeAxes P p τ C) (hf : Assigned x f)
    (hr : 1 < C ∧ τ ∈ Set.Ioc 0 (1/2048)) : QG.Canonical.BH.IdleLaw.Bodies p P :=
  PhysicalBodyAxes.assemble (lowAxes B.H s x) U hf hr

end QG.Scalar.Microscopic.PhysicalLowBodyRotation
