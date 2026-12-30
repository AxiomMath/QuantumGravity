import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSignedGram
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularAction

/-! The proper rest-frame rotations of the original admitted polygon copies. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Binding QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live Table)
open scoped BigOperators Classical InnerProductSpace Matrix

namespace QG.Scalar.Microscopic.PhysicalAdmittedRotation

set_option autoImplicit false

open BindingSourceRotation (spinEntry spinWeight spinMix wave_boost_rest)
open PhysicalPolygonRead (OrderedCoordinates ordered_sampling chart_pull_ae)
open private sum_axis spatialMatrix spatialMatrix_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private vacancyFrameBasis vacancyFrameCross vacancyFrameCross_act from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private PositiveRoot from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonScale
open private spinWeight_scalar_iff frequency_rotation bandSum_rotation from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

private def rotMatrix (R : VacancyRotation) : Mat3 := (vacancySpatialRotationMatrix R).val

private theorem rotMatrix_proper (R : VacancyRotation) : spinFrame (rotMatrix R) := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.mp (vacancySpatialRotationMatrix R).property
  exact ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp h.1, h.2⟩

private theorem rotMatrix_entry (R : VacancyRotation) (i j : Axis) :
    rotMatrix R i j = R.val (axis j) i := by
  simp only [rotMatrix, vacancySpatialRotationMatrix, VacancyProperFrame.matrix,
    Module.Basis.toMatrix, Function.comp_apply, vacancyFrameBasis, EuclideanSpace.basisFun_apply]
  rfl

private theorem rotate_rotMatrix (R : VacancyRotation) (v : Space3) :
    rotate (rotMatrix R) v = R.val v := by
  ext i
  have h := congrArg (fun u : Space3 => R.val u i) (sum_axis v)
  change (∑ j, rotMatrix R i j * v j) = R.val v i
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h
  simpa only [rotMatrix_entry, mul_comm] using h

private theorem rotate_mul (g h : Mat3) (v : Space3) :
    rotate (g * h) v = rotate g (rotate h v) := by
  change WithLp.toLp 2 ((g * h).mulVec v.ofLp) = WithLp.toLp 2 (g.mulVec (h.mulVec v.ofLp))
  rw [Matrix.mulVec_mulVec]

private def inverseRotation (R : VacancyRotation) : VacancyRotation := by
  refine ⟨R.val.symm, ?_⟩
  have h := congrArg LinearMap.det R.val.toLinearEquiv.comp_symm
  change LinearMap.det (R.val.toLinearEquiv.toLinearMap.comp R.val.symm.toLinearEquiv.toLinearMap) =
    LinearMap.det (LinearMap.id : Space3 →ₗ[ℝ] Space3) at h
  simpa only [LinearMap.det_comp, R.property, one_mul, LinearMap.det_id] using h

private theorem rotMatrix_inverse (R : VacancyRotation) :
    rotMatrix (inverseRotation R) * rotMatrix R = 1 := by
  ext i j
  have h := congrArg (fun v : Space3 => v i)
    (show rotate (rotMatrix (inverseRotation R) * rotMatrix R) (axis j) = axis j by
      rw [rotate_mul, rotate_rotMatrix, rotate_rotMatrix]
      exact R.val.symm_apply_apply _)
  simpa [rotate, Matrix.mulVec, dotProduct, axis, Pi.single_apply, mul_ite, Matrix.one_apply, eq_comm] using h

private def rotRow (R : VacancyRotation) (a : Row) : Row :=
  (rotMatrix R * a.frame, R.val a.momentum, a.energy, a.shape, R.val a.scalar)

private def rotBase (R : VacancyRotation) (q : Mat3 × Space3) : Mat3 × Space3 :=
  (rotMatrix R * q.1, R.val q.2)

private theorem rotRow_inverse (R : VacancyRotation) (a : Row) :
    rotRow (inverseRotation R) (rotRow R a) = a := by
  obtain ⟨g, p, e, y, ξ⟩ := a
  change (rotMatrix (inverseRotation R) * (rotMatrix R * g),
    R.val.symm (R.val p), e, y, R.val.symm (R.val ξ)) = _
  simp only [← Matrix.mul_assoc, rotMatrix_inverse, Matrix.one_mul, R.val.symm_apply_apply]

private theorem rotFrame_preserving (R : VacancyRotation) {μ : Measure Mat3} (hμ : uniformFrames μ) :
    MeasurePreserving (fun g : Mat3 => rotMatrix R * g) μ μ :=
  ⟨(continuous_const.mul continuous_id).measurable, hμ.2.2 _ (rotMatrix_proper R)⟩

private theorem rotBase_preserving (R : VacancyRotation) {μ : Measure Mat3} (hμ : uniformFrames μ) :
    MeasurePreserving (rotBase R) (μ.prod volume) (μ.prod volume) := by
  let : IsProbabilityMeasure μ := hμ.1
  exact (rotFrame_preserving R hμ).prod R.val.measurePreserving

private theorem rotRow_preserving (R : VacancyRotation) {μ : Measure Mat3}
    (hμ : uniformFrames μ) (odd : Bool) :
    MeasurePreserving (rotRow R) (rows μ odd) (rows μ odd) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hscalar : MeasurePreserving R.val (scalarMeasure odd) (scalarMeasure odd) := by
    cases odd
    · change MeasurePreserving R.val (Measure.dirac (0 : Space3)) (Measure.dirac 0)
      exact ⟨R.val.continuous.measurable, by rw [Measure.map_dirac' R.val.continuous.measurable, map_zero]⟩
    · exact R.val.measurePreserving
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> simp <;> infer_instance
  exact (rotFrame_preserving R hμ).prod (R.val.measurePreserving.prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure Shape41)).prod hscalar)))

private theorem legs_rotate (R : VacancyRotation) (y : Order) (a : Row) (t : ℝ) (j : Fin 16) :
    legs y (rotRow R a) t j = R.val (legs y a t j) := by
  change _ • (R.val a.momentum - R.val a.scalar) +
    t • rotate (rotMatrix R * a.frame) (y j) = _
  rw [rotate_mul, rotate_rotMatrix]
  simp only [legs, map_add, map_smul, map_sub]

private theorem height_rotate (R : VacancyRotation) (y : Order) (a : Row) :
    height y (rotRow R a) = height y a := by
  funext t
  unfold height
  simp_rw [legs_rotate, R.val.norm_map]

private theorem energy_rotate (R : VacancyRotation) (a : Row) :
    PhysicalPolygonScale.energy (rotRow R a) = PhysicalPolygonScale.energy a := by
  change a.energy - ‖R.val a.scalar‖ = a.energy - ‖a.scalar‖
  rw [R.val.norm_map]

private theorem solvedScale_rotate (R : VacancyRotation) (y : Order) (a : Row) :
    PhysicalPolygonScale.scale y (rotRow R a) = PhysicalPolygonScale.scale y a := by
  have he : PositiveRoot y (rotRow R a) =
      PositiveRoot y a := by
    unfold PositiveRoot
    rw [height_rotate, energy_rotate]
  classical
  let chooseRoot (P : ℝ → Prop) : ℝ := if h : ∃! t, P t then h.exists.choose else 0
  exact congrArg chooseRoot he

private theorem physicalDomain_rotate {s : ScalarModel.BH.IdleLaw.Setting} {U : Set Shape41}
    {oddAt : Shape41 → Bool} {odd : Bool} {a : Row} (R : VacancyRotation)
    (ha : a ∈ PhysicalPolygonRows.domain s U oddAt odd) :
    rotRow R a ∈ PhysicalPolygonRows.domain s U oddAt odd := by
  refine ⟨StoredAngularAction.spinFrame_mul (rotMatrix_proper R) ha.1, ha.2.1,
    (R.val.norm_map a.momentum).symm ▸ ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ?_⟩
  cases odd
  · change R.val a.scalar = 0
    rw [ha.2.2.2.2.2, map_zero]
  · have h := (PhysicalPolygonScalar.profile (s := s)
      (by unfold r; positivity : 0 < r s.1)).2.2.1
    change PhysicalPolygonScalar.wave s (R.val a.scalar) ≠ 0
    rw [h _ _ (R.val.norm_map _)]
    exact ha.2.2.2.2.2

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private structure ChartRotation (A : Chart s μ shape) : Prop where
  domain : ∀ R : VacancyRotation, ∀ odd a, a ∈ A.domain odd → rotRow R a ∈ A.domain odd
  scale : ∀ R : VacancyRotation, ∀ odd a, a ∈ A.domain odd → A.scale (rotRow R a) = A.scale a

private theorem physicalChart_rotation {ι : Type} [Countable ι]
    (P : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch) (q : ι)
    (hw : PhysicalPolygonRows.Windows s) (hμ : uniformFrames μ) :
    ChartRotation (PhysicalPolygonCarrier.chart P q hw hμ) := by
  constructor
  · exact fun R _ _ ha => physicalDomain_rotate R ha
  · intro R odd a ha
    change PhysicalPolygonRows.chartScale s (P.positive q) P.oddShape (rotRow R a) =
      PhysicalPolygonRows.chartScale s (P.positive q) P.oddShape a
    rw [PhysicalPolygonRows.chartScale_eq (physicalDomain_rotate R ha), PhysicalPolygonRows.chartScale_eq ha]
    exact solvedScale_rotate R _ _

private theorem momenta_rotate (D : ChartRotation A) (R : VacancyRotation)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    A.momenta (rotRow R a) = (fun j => R.val ((A.momenta a).1 j), R.val (A.momenta a).2) := by
  apply Prod.ext
  · funext j
    change legs (shape a.shape) (rotRow R a) (A.scale (rotRow R a)) j = _
    rw [D.scale R odd a ha, legs_rotate]
    rfl
  · rfl

private theorem factor_rotate (D : ChartRotation A) (R : VacancyRotation)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (n : ℕ) :
    A.factor c odd n (rotRow R a) = A.factor c odd n a := by
  unfold Chart.factor jacobian
  rw [D.scale R odd a ha]
  change Real.sqrt (_ * (A.density a.shape * A.scale a ^ 44 /
    deriv (height (shape a.shape) (rotRow R a)) (A.scale a)) / _) = _
  rw [height_rotate]

private theorem insert_rotate (D : ChartRotation A) (R : VacancyRotation)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) :
    insertMomenta c odd (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k) =
      vacancyShellIsometry R.val (16 + scalarCount odd + n) (insertMomenta c odd (A.momenta a) k) := by
  rw [momenta_rotate D R ha]
  funext i
  refine Fin.addCases (fun j => Fin.addCases ?_ ?_ j) ?_ i
  all_goals intro j; simp [insertMomenta, vacancyShellIsometry_apply, map_smul]

private theorem unit_rotate (R : VacancyRotation) (u : Space3) :
    unit (R.val u) = R.val (unit u) := by
  simp only [PolygonView.unit, R.val.norm_map, map_smul]

private theorem cross_rotate (R : VacancyRotation) (u v : Space3) :
    cross (R.val u) (R.val v) = R.val (cross u v) :=
  vacancyFrameCross_act R u v

private theorem outer_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Space3) (i j : Axis) :
    (∑ b : Axis × Axis, spinEntry R (tt i j) (Sum.inl b) *
      ((u b.1 : ℂ) * (u b.2 : ℂ))) =
      (R u i : ℂ) * (R u j : ℂ) := by
  rw [← spatialMatrix_coord R u i, ← spatialMatrix_coord R u j,
    Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by simp only [spatialMatrix, Matrix.of_apply, spinEntry, tt]; ring

private theorem polarization_rotate (D : ChartRotation A) (R : VacancyRotation)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (l : Fin 16) (ij : Axis × Axis) :
    (A.polarization (rotRow R a) l ij : ℂ) =
      ∑ b : Axis × Axis, spinEntry R.val (Sum.inl ij) (Sum.inl b) *
        (A.polarization a l b : ℂ) := by
  obtain ⟨i, j⟩ := ij
  let k := (A.momenta a).1 l
  let pole := rotate a.frame (A.pole a.shape l)
  let u := unit (pole - (⟪k,pole⟫_ℝ / ‖k‖^2) • k)
  let v := cross (unit k) u
  have hk : (A.momenta (rotRow R a)).1 l = R.val k :=
    congrArg (fun p : CarrierMomenta => p.1 l) (momenta_rotate D R ha)
  have hp : rotate (rotRow R a).frame (A.pole (rotRow R a).shape l) = R.val pole := by
    change rotate (rotMatrix R * a.frame) (A.pole a.shape l) = _
    rw [rotate_mul, rotate_rotMatrix]
  have hu : unit (R.val pole - (⟪R.val k,R.val pole⟫_ℝ / ‖R.val k‖^2) • R.val k) = R.val u := by
    rw [R.val.inner_map_map, R.val.norm_map, ← map_smul, ← map_sub, unit_rotate]
  simp only [Chart.polarization, hk, hp, hu, unit_rotate, cross_rotate, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul]
  change ((R.val u i : ℂ) * (R.val u j : ℂ) - (R.val v i : ℂ) * (R.val v j : ℂ)) /
    (Real.sqrt 2 : ℂ) = ∑ b : Axis × Axis, spinEntry R.val (tt i j) (Sum.inl b) *
      (((u b.1 : ℂ) * (u b.2 : ℂ) - (v b.1 : ℂ) * (v b.2 : ℂ)) / (Real.sqrt 2 : ℂ))
  simp_rw [← mul_div_assoc, mul_sub]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, outer_rotate, outer_rotate]

private def ttWeight (R : VacancyRotation) (τ η : Fin 16 → Axis × Axis) : ℂ :=
  ∏ i, spinEntry R.val (Sum.inl (τ i)) (Sum.inl (η i))

private theorem profile_rotate (D : ChartRotation A) (R : VacancyRotation)
    {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (τ : Fin 16 → Axis × Axis) :
    (A.profile odd (rotRow R a) τ : ℂ) =
      ∑ η, ttWeight R τ η * (A.profile odd a η : ℂ) := by
  have hs : A.scalarWave (rotRow R a).scalar = A.scalarWave a.scalar :=
    A.scalarProfile.2.2.1 _ _ (R.val.norm_map _)
  simp only [Chart.profile, Complex.ofReal_mul, Complex.ofReal_prod, hs]
  simp_rw [polarization_rotate D R ha]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.prod_mul_distrib, ttWeight, mul_assoc]

private theorem inverseRotation_inverse (R : VacancyRotation) :
    inverseRotation (inverseRotation R) = R := by
  apply Subtype.ext
  exact R.val.symm_symm

private theorem rotBase_inverse (R : VacancyRotation) (q : Mat3 × Space3) :
    rotBase (inverseRotation R) (rotBase R q) = q := by
  apply Prod.ext
  · change rotMatrix (inverseRotation R) * (rotMatrix R * q.1) = q.1
    rw [← Matrix.mul_assoc, rotMatrix_inverse, one_mul]
  · exact R.val.symm_apply_apply _

private theorem shell_inverse (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    vacancyShellIsometry R.symm n (vacancyShellIsometry R n k) = k := by
  funext i
  simp only [vacancyShellIsometry_apply, R.symm_apply_apply]

private theorem clock_rotate (R : VacancyRotation) {n : ℕ} (k : Shell n) (r₀ : ℝ)
    {σ η : Spins n} (hm : ∀ i, σ i = sc ↔ η i = sc) :
    clockParticles c r₀ (vacancyShellIsometry R.val n k) σ = clockParticles c r₀ k η := by
  ext i
  simp [clockParticles, clockGroup, vacancyShellIsometry_apply,
    frequency_rotation, ne_eq, hm]

private theorem occupied_rotate (D : ChartRotation A) (R : VacancyRotation) {n : ℕ} {k : Shell n}
    {σ η : Spins n} (hm : ∀ i, σ i = sc ↔ η i = sc) (ho : Occupied A c k η) :
    Occupied A c (vacancyShellIsometry R.val n k) σ := by
  obtain ⟨ttIndex, signIndex, a, ha, ht, hs, hc⟩ := ho
  refine ⟨ttIndex, signIndex, rotRow R a, D.domain R _ _ ha, ?_, ?_, ?_⟩
  · intro l
    refine ⟨fun hh => (ht l).1 ((hm _).mp hh), ?_⟩
    rw [momenta_rotate D R ha]
    change c.length • R.val (k (ttIndex l)) = R.val ((A.momenta a).1 l)
    rw [← map_smul, (ht l).2]
  · cases signIndex with
    | none =>
      change a.scalar = 0 at hs
      change R.val a.scalar = 0
      rw [hs, map_zero]
    | some l =>
      refine ⟨(hm l).mpr hs.1, ?_⟩
      change c.length • R.val (k l) = R.val a.scalar
      rw [← map_smul, hs.2]
  · rw [clock_rotate R k _ hm, hc]

private theorem supported_rotate (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {v : x.H.E} {P Q : ∀ n, Shell n → Spins n → Prop}
    (hv : BodyPlacement.Supported x v P)
    (h : ∀ n k (σ η : Spins n), (∀ i, σ i = sc ↔ η i = sc) → P n k η →
      Q n (vacancyShellIsometry (vacancyLorentzRotation L hL).val n k) σ) :
    BodyPlacement.Supported x (x.F.boost L v) Q := by
  let R := (vacancyLorentzRotation L hL).val
  intro n
  filter_upwards [wave_boost_rest x.F L hL n v,
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (hv n)]
    with k hw hp σ hn
  let k' := vacancyShellIsometry R.symm n k
  change ∀ η, x.F.wave n v k' η ≠ 0 → P n k' η at hp
  have hsum : (∑ η, spinWeight R σ η * x.F.wave n v k' η) ≠ 0 := by
    change spinMix R (x.F.wave n v k') σ ≠ 0
    exact (hw σ) ▸ hn
  obtain ⟨η, hη⟩ : ∃ η, spinWeight R σ η * x.F.wave n v k' η ≠ 0 := by
    by_contra! hz
    exact hsum (Finset.sum_eq_zero fun η _ => hz η)
  have hh := h n k' σ η (spinWeight_scalar_iff _ (left_ne_zero_of_mul hη))
    (hp η (right_ne_zero_of_mul hη))
  rw [show vacancyShellIsometry R n k' = k from shell_inverse R.symm k] at hh
  exact hh

variable {b : Radius} {price : Body.Calibration b} {initial : ℕ} {energy τ C : ℝ}

private theorem bandLegs_rotate (R : VacancyRotation) {n : ℕ} (k : Shell n) (I : Set ℝ) :
    BodyPlacement.bandLegs c (vacancyShellIsometry R.val n k) I = BodyPlacement.bandLegs c k I := by
  simp only [BodyPlacement.bandLegs, vacancyShellIsometry_apply, frequency_rotation]

private theorem bandMomentum_rotate (R : VacancyRotation) {n : ℕ} (k : Shell n) (I : Set ℝ) :
    BodyPlacement.bandMomentum c (vacancyShellIsometry R.val n k) I =
      R.val (BodyPlacement.bandMomentum c k I) := by
  simp only [BodyPlacement.bandMomentum, bandLegs_rotate, vacancyShellIsometry_apply, map_smul, map_sum]

private theorem bodyMomentum_rotate (R : VacancyRotation) {n : ℕ} (k : Shell n) :
    Body.momentum c (vacancyShellIsometry R.val n k) = R.val (Body.momentum c k) := by
  simp only [Body.momentum, vacancyShellIsometry_apply, map_smul, map_sum]

private theorem allowed_rotate (R : VacancyRotation) {n : ℕ} (k : Shell n) {σ η : Spins n}
    (hm : ∀ i, σ i = sc ↔ η i = sc) :
    EmissionRest.Allowed c price s initial energy τ C (vacancyShellIsometry R.val n k) σ ↔
      EmissionRest.Allowed c price s initial energy τ C k η := by
  simp only [EmissionRest.Allowed, BodyPlacement.lowLegs, Body.energy, roundedSum, sumEnergy,
    EmissionRest.High, bandLegs_rotate, bandSum_rotation, bandMomentum_rotate, vacancyShellIsometry_apply,
    frequency_rotation, R.val.norm_map, hm]

private def rotatedResidual (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (F : Mat3 × Space3 → x.H.E) : Mat3 × Space3 → x.H.E :=
  fun q => x.F.boost L (F (rotBase (inverseRotation (vacancyLorentzRotation L hL)) q))

private theorem residual_rotate (hμ : uniformFrames μ) (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    {F : Mat3 × Space3 → x.H.E} (hF : EmissionSpace.Residual x price s μ initial energy τ C F) :
    EmissionSpace.Residual x price s μ initial energy τ C (rotatedResidual L hL F) := by
  let R := vacancyLorentzRotation L hL
  let I := inverseRotation R
  let mp := rotBase_preserving I hμ
  refine ⟨(unitaryOp (x.F.boost L)).comp_memLp' (hF.1.comp_measurePreserving mp), ?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae hF.2] with q hq
  have hbase : rotBase R (rotBase I q) = q := by
    simpa only [I, inverseRotation_inverse] using rotBase_inverse I q
  change BodyPlacement.Supported x (x.F.boost L (F (rotBase I q))) _
  apply supported_rotate L hL hq
  intro n k σ η hm hk
  have hq' : R.val (rotBase I q).2 = q.2 := congrArg Prod.snd hbase
  refine ⟨?_, ?_, (allowed_rotate R k hm).mpr hk.2.2⟩
  · rw [← hq', R.val.norm_map]
    exact hk.1
  · rw [bodyMomentum_rotate, ← hq', ← map_add, R.val.norm_map]
    exact hk.2.1

private theorem spinWeight_insert (R : VacancyRotation) (odd : Bool) {n : ℕ}
    (τ η : Fin 16 → Axis × Axis) (σ ρ : Spins n) :
    spinWeight R.val (insertSpins odd τ σ) (insertSpins odd η ρ) =
      ttWeight R τ η * spinWeight R.val σ ρ := by
  rw [spinWeight, Fin.prod_univ_add, Fin.prod_univ_add]
  simp [insertSpins, spinEntry, sc, ttWeight, spinWeight]

private theorem insertSpins_injective (odd : Bool) (n : ℕ) :
    Function.Injective (fun p : (Fin 16 → Axis × Axis) × Spins n => insertSpins odd p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · funext l
    have hl := congrFun h (Fin.castAdd n (Fin.castAdd (scalarCount odd) l))
    simpa [insertSpins] using hl
  · funext l
    have hl := congrFun h (Fin.natAdd (16 + scalarCount odd) l)
    simpa [insertSpins] using hl

private theorem spinWeight_insert_range (R : VacancyRotation) (odd : Bool) {n : ℕ}
    (τ : Fin 16 → Axis × Axis) (σ : Spins n)
    {η : Spins (16 + scalarCount odd + n)}
    (h : spinWeight R.val (insertSpins odd τ σ) η ≠ 0) :
    η ∈ Set.range (fun p : (Fin 16 → Axis × Axis) × Spins n => insertSpins odd p.1 p.2) := by
  let left (l : Fin 16) := Fin.castAdd n (Fin.castAdd (scalarCount odd) l)
  let middle (l : Fin (scalarCount odd)) := Fin.castAdd n (Fin.natAdd 16 l)
  let right (l : Fin n) := Fin.natAdd (16 + scalarCount odd) l
  let pref (l : Fin 16) : Axis × Axis :=
    match η (left l) with
    | .inl b => b
    | .inr _ => (0, 0)
  let tail : Spins n := η ∘ right
  refine ⟨(pref, tail), ?_⟩
  funext i
  refine Fin.addCases (fun j => Fin.addCases ?_ ?_ j) ?_ i
  · intro l
    simp [insertSpins, tail, right]
  · intro l
    have hm := spinWeight_scalar_iff _ h (left l)
    have hn : η (left l) ≠ sc := (not_congr hm).mp (by simp [left, insertSpins, sc])
    change insertSpins odd pref tail (left l) = η (left l)
    rw [show insertSpins odd pref tail (left l) = Sum.inl (pref l) by simp [left, insertSpins]]
    cases he : η (left l) with
    | inl b => simp [pref, he]
    | inr u =>
      cases u
      exact (hn he).elim
  · intro l
    have hm := spinWeight_scalar_iff _ h (middle l)
    have hs : insertSpins odd τ σ (middle l) = sc := by simp [middle, insertSpins]
    change insertSpins odd pref tail (middle l) = η (middle l)
    rw [show insertSpins odd pref tail (middle l) = sc by simp [middle, insertSpins]]
    exact (hm.mp hs).symm

private theorem spinMix_insert (R : VacancyRotation) (odd : Bool) {n : ℕ}
    (τ : Fin 16 → Axis × Axis) (σ : Spins n) (u : Spins (16 + scalarCount odd + n) → ℂ) :
    spinMix R.val u (insertSpins odd τ σ) =
      ∑ η : Fin 16 → Axis × Axis, ∑ ρ : Spins n,
        (ttWeight R τ η * spinWeight R.val σ ρ) * u (insertSpins odd η ρ) := by
  let f (p : (Fin 16 → Axis × Axis) × Spins n) := insertSpins odd p.1 p.2
  let g a := spinWeight R.val (insertSpins odd τ σ) a * u a
  have hsum : (∑ a, g a) = ∑ a ∈ Finset.univ.image f, g a := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hz : spinWeight R.val (insertSpins odd τ σ) a = 0 := by
      by_contra hn
      obtain ⟨p, hp⟩ := spinWeight_insert_range R odd τ σ hn
      exact ha (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
    exact mul_eq_zero.mpr (.inl hz)
  change (∑ a, g a) = _
  rw [hsum, Finset.sum_image (fun a _ b _ e => insertSpins_injective odd n e), Fintype.sum_prod_type]
  simp only [g, spinWeight_insert]

private theorem placed_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F w : ℂ) (p t : ι → ℂ) (g v : κ → ℂ) (u : ι → κ → ℂ)
    (h : ∀ i j, F * u i j = p i * (w * v j)) :
    F * (∑ i, ∑ j, (t i * g j) * u i j) =
      (∑ i, t i * p i) * (w * ∑ j, g j * v j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    F * ((t i * g j) * u i j) = (t i * g j) * (F * u i j) := by ring
    _ = _ := by rw [h]; ring

private theorem placed_rotate (D : ChartRotation A) (hμ : uniformFrames μ)
    (chart : OrderedCoordinates (c := c) (x := x) A)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) {f : ℝ → Shape41 → ℂ}
    {F : Mat3 × Space3 → x.H.E} {v : x.H.E}
    (hv : EmissionSpace.Placed x A f F v) :
    EmissionSpace.Placed x A f (rotatedResidual L hL F) (x.F.boost L v) := by
  let R := vacancyLorentzRotation L hL
  let I := inverseRotation R
  let : IsProbabilityMeasure μ := hμ.1
  refine ⟨supported_rotate L hL hv.1 (fun _ _ _ _ hm ho => occupied_rotate D R hm ho), ?_⟩
  intro odd
  have hw (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae
      (wave_boost_rest x.F L hL (16 + scalarCount odd + n) v))
  have hw := chart_pull_ae A (chart.jacobianMeasurable odd) (ae_all_iff.mpr hw)
  have hw := (rotRow_preserving R hμ odd).quasiMeasurePreserving.ae hw
  have hRows : ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ τ,
        A.factor c odd n (rotRow R a) • x.F.wave (16 + scalarCount odd + n) (x.F.boost L v)
          (insertMomenta c odd (A.momenta (rotRow R a)) (vacancyShellIsometry R.val n k))
          (insertSpins odd τ σ) =
        A.profile odd (rotRow R a) τ •
          (f (rotRow R a).energy (rotRow R a).shape *
            x.F.wave n (rotatedResidual L hL F ((rotRow R a).frame, (rotRow R a).momentum))
              (vacancyShellIsometry R.val n k) σ) := by
    filter_upwards [hv.2 odd, hw] with a hs hw ha n
    let mp := (vacancyShellIsometry_measurePreserving R.val n).quasiMeasurePreserving
    have hw' := mp.ae (hw (D.domain R _ _ ha) n)
    have hr := mp.ae (wave_boost_rest x.F L hL n (F (a.frame, a.momentum)))
    filter_upwards [hs ha n, hw', hr] with k hs hw hr σ τ
    have hrot : rotBase I ((rotRow R a).frame, (rotRow R a).momentum) = (a.frame, a.momentum) :=
      rotBase_inverse R (a.frame, a.momentum)
    have hr' : x.F.wave n (rotatedResidual L hL F ((rotRow R a).frame, (rotRow R a).momentum))
        (vacancyShellIsometry R.val n k) σ =
        spinMix R.val (x.F.wave n (F (a.frame, a.momentum)) k) σ := by
      change x.F.wave n (x.F.boost L (F (rotBase I _))) (vacancyShellIsometry R.val n k) σ = _
      rw [hrot]
      have hh := hr σ
      change _ = spinMix R.val (x.F.wave n (F (a.frame, a.momentum))
        (vacancyShellIsometry R.val.symm n (vacancyShellIsometry R.val n k))) σ at hh
      rwa [shell_inverse] at hh
    have hh := hw (insertSpins odd τ σ)
    change _ = spinMix R.val (x.F.wave (16 + scalarCount odd + n) v
      (vacancyShellIsometry R.val.symm _ (insertMomenta c odd (A.momenta (rotRow R a))
        (vacancyShellIsometry R.val n k)))) (insertSpins odd τ σ) at hh
    rw [insert_rotate D R ha, shell_inverse] at hh
    rw [factor_rotate D R ha, insert_rotate D R ha, hh, spinMix_insert, hr']
    simp only [Complex.real_smul] at hs ⊢
    rw [profile_rotate D R ha]
    exact placed_sum _ _ _ _ _ _ _ (fun η ρ => hs ρ η)
  have hRows := (rotRow_preserving I hμ odd).quasiMeasurePreserving.ae hRows
  have hback (a : Row) : rotRow R (rotRow I a) = a := by
    simpa only [I, inverseRotation_inverse] using rotRow_inverse I a
  filter_upwards [hRows] with a hw ha n
  have hk := (vacancyShellIsometry_measurePreserving R.val.symm n).quasiMeasurePreserving.ae
    (hw (D.domain I _ _ ha) n)
  have hi (k : Shell n) : vacancyShellIsometry R.val n (vacancyShellIsometry R.val.symm n k) = k :=
    shell_inverse R.val.symm k
  simpa only [hback, hi] using hk

section Admitted

open PhysicalAdmittedDepths (Apart Transport admittedLevels admitted_local level level_project level_range space)
open private dyadElementary placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private on_space from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries

variable {w : Field x} {f : Factors x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System w f J bar} {T : Table B}
  {feed : ∀ q : Live B, Feed price (T.atKey q)} {IZ : Iso x.H x.H}
  (copies : ∀ q : Live B, EmissionSpace.Copies price (T.atKey q).initial
    (feed q).bodies.τ (feed q).bodies.C (T.atKey q).d (T.atKey q).polygonShapes IZ)
  (chart : ∀ q : Live B, OrderedCoordinates (c := c) (x := x) (T.atKey q).polygonChart)
  (geometry : ∀ q : Live B, ChartRotation (T.atKey q).polygonChart)

include chart geometry

private theorem rotation_on_elementary (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (d j : ℕ) {v : x.H.E} (hv : v ∈ dyadElementary copies d j) :
    x.F.boost L v ∈ dyadElementary copies d j ∧ IZ (x.F.boost L v) = x.F.boost L (IZ v) := by
  obtain ⟨q, hq, F, hF, z, i, rev, hv⟩ := hv
  have hμ := (T.atKey q).frame.uniform
  have hm := residual_rotate hμ L hL hF
  have hp := placed_rotate (geometry q) hμ (chart q) L hL hv
  refine ⟨⟨q, hq, rotatedResidual L hL F, hm, z, i, rev, hp⟩, ?_⟩
  exact placed_unique (chart q) ((copies q).step _ hm d z i.1 i.2 rev _ hp)
    (placed_rotate (geometry q) hμ (chart q) L hL ((copies q).step F hF d z i.1 i.2 rev v hv))

private theorem rotation_local_of_charts (apart : Apart copies) (transport : Transport copies)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    (admittedLevels copies apart transport).LocalIntertwining (x.F.boost L) := by
  have H (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (d j : ℕ) :=
    on_space copies chart (unitaryOp (x.F.boost A)) d j
      (fun _ hv => rotation_on_elementary copies chart geometry A hA d j hv)
  apply admitted_local copies apart transport _ ?_ (fun d j u hu => (H L hL d j u hu).2)
  intro d j v
  let Q := level copies d j
  let U := unitaryOp (x.F.boost L)
  have h (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
      Q * (unitaryOp (x.F.boost A) * Q) = unitaryOp (x.F.boost A) * Q := by
    ext u
    change Q (x.F.boost A (Q u)) = x.F.boost A (Q u)
    apply (PhysicalAdmittedDepths.level_fixed_iff copies d j _).mpr
    have hu : Q u ∈ (level copies d j).range := ⟨u, rfl⟩
    rw [level_range] at hu
    exact (H A hA d j (Q u) hu).1
  have hI : unitaryOp (x.F.boost (QG.Boson.inverseBoost L)) = unitaryOp (x.F.boost L).symm := by
    ext u
    exact (inverse_boost x.F L u).symm
  have hU : star (unitaryOp (x.F.boost (QG.Boson.inverseBoost L))) = U := by
    rw [hI]
    have hS : star (unitaryOp (x.F.boost L).symm) = unitaryOp (x.F.boost L).symm.symm :=
      (x.F.boost L).symm.adjoint_eq_symm
    simpa only [LinearIsometryEquiv.symm_symm] using hS
  have hQ : star Q = Q := (level_project copies d j).1.star_eq
  have h' : (Q * U) * Q = Q * U := by
    simpa only [star_mul, hQ, hU] using congrArg star (h _ (vacancyInverse_rest L hL))
  exact congrArg (fun P : Op x.H => P v) (h'.symm.trans ((mul_assoc Q U Q).trans (h L hL)))

end Admitted

variable {w : Field x} {f : Factors x} {J : ℝ} {bar : Barrier}
  {B : QG.Canonical.BH.System w f J bar}

private theorem dyadChart_rotation {period copies j : ℕ} {period_pos : 0 < period} {δ : ℝ}
    (D : PhysicalShapeDyads.Dyad B period_pos copies j δ)
    (q : Fin copies) (l : PhysicalShapeDemand.LiveKey B j) (hμ : uniformFrames μ) :
    ChartRotation (D.chart hμ q l) := by
  let : Countable (PhysicalShapeDemand.LiveKey B j) := D.countable
  unfold PhysicalShapeDyads.Dyad.chart PhysicalQuantitativeShapes.chart
  apply physicalChart_rotation

private theorem opening_rotation (S : PhysicalStationaryOpening.Family B) (q : Live B) :
    ChartRotation (S.table.atKey q).polygonChart := by
  unfold PhysicalStationaryOpening.Family.table PhysicalStationaryOpening.opening
    PhysicalShapeDyads.Family.chart
  exact dyadChart_rotation _ _ _ PhysicalOpeningFrames.frameHaar_uniform

/-- The actual proper rest-frame rotation on the selected polygon-copy projectors and their
original successor. -/
theorem rotation_local (S : PhysicalStationaryOpening.Family B)
    {feed : ∀ q : Live B, Feed price (S.table.atKey q)} {IZ : Iso x.H x.H}
    (copies : ∀ q : Live B, EmissionSpace.Copies price (S.table.atKey q).initial
      (feed q).bodies.τ (feed q).bodies.C (S.table.atKey q).d (S.table.atKey q).polygonShapes IZ)
    (apart : PhysicalAdmittedDepths.Apart copies) (transport : PhysicalAdmittedDepths.Transport copies)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    (PhysicalAdmittedDepths.admittedLevels copies apart transport).LocalIntertwining (x.F.boost L) :=
  rotation_local_of_charts copies (PhysicalAdmittedSignedGram.orderedCoordinates_of_key S)
    (opening_rotation S) apart transport L hL

end QG.Scalar.Microscopic.PhysicalAdmittedRotation
