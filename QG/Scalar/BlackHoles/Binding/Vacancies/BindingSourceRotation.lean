import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedSource
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Rest-Lorentz covariance of the actual Fock waves and their Cartesian
momentum representation, including both transverse tensor indices. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped BigOperators Classical ENNReal InnerProductSpace Matrix

namespace QG.Scalar.Binding.BindingSourceRotation

/-- The one-leg spin matrix for a spatial rotation. It fixes the scalar
and transforms both tensor indices by the same orthogonal matrix. -/
def spinEntry (R : Space3 ≃ₗᵢ[ℝ] Space3) : Component → Component → ℂ
  | .inl (i, j), .inl (r, s) => (R (axis r) i : ℂ) * (R (axis s) j : ℂ)
  | .inr _, .inr _ => 1
  | _, _ => 0

/-- The product spin matrix on all labelled legs of an occupation. -/
def spinWeight (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (σ τ : Spins n) : ℂ :=
  ∏ i, spinEntry R (σ i) (τ i)

/-- Apply the spatial spin rotation to a finite occupation. -/
def spinMix (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (u : Spins n → ℂ) (σ : Spins n) : ℂ :=
  ∑ τ, spinWeight R σ τ * u τ

open private screenMatrix projMatrix tensorPart transportFibre_tensor projMatrix_mul
  mul_projMatrix projMatrix_symm from QG.Boson.Boost.Fibre

private def spatialMatrix (R : Space3 ≃ₗᵢ[ℝ] Space3) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => (R (axis j) i : ℂ)

private theorem sum_axis (k : Space3) : (∑ r : Axis, k r • axis r) = k := by
  ext i
  simp [axis, Pi.single_apply, mul_ite]

private theorem spatialMatrix_coord (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (i : Axis) :
    (∑ r, spatialMatrix R i r * (k r : ℂ)) = (R k i : ℂ) := by
  have h := congrArg (fun v : Space3 => (R v i : ℂ)) (sum_axis k)
  simpa [spatialMatrix, map_sum, map_smul, mul_comm] using h

private theorem screenMap_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (k : Space3) (j : Axis) :
    screenMap A k j = (vacancyLorentzRotation A hA).val (axis j) -
      (k j / ‖k‖ ^ 2) • (vacancyLorentzRotation A hA).val k := by
  simp only [screenMap, vacancyLorentzRotation_apply A hA, zero_div, zero_smul,
    sub_zero, map_sub, map_smul]

private theorem screenMatrix_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (k : Space3) :
    screenMatrix A k = spatialMatrix (vacancyLorentzRotation A hA).val * projMatrix k := by
  let R := (vacancyLorentzRotation A hA).val
  ext i j
  simp only [screenMatrix, Matrix.of_apply, screenMap_rest A hA, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Matrix.mul_apply, projMatrix]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hdiag : (∑ r, spatialMatrix R i r * (((if r = j then 1 else 0 : ℝ)) : ℂ)) =
      (R (axis j) i : ℂ) := by
    simp [apply_ite, spatialMatrix]
  rw [hdiag, sub_right_inj]
  calc
    _ = (∑ r, spatialMatrix R i r * (k r : ℂ)) * ((k j : ℂ) / (‖k‖ : ℂ) ^ 2) := by
      rw [spatialMatrix_coord, mul_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

/-- On the physical screen, the null-quotient transport is the ordinary
spatial transform of the full two-index tensor and scalar. -/
theorem transportFibre_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {k : Space3} {v : Fibre} (hv : Screen k v) (a : Component) :
    QG.Boson.transportFibre A k v a =
      ∑ b, spinEntry (vacancyLorentzRotation A hA).val a b * v b := by
  let R := (vacancyLorentzRotation A hA).val
  rcases a with ⟨i, j⟩ | u
  · have he : tensorPart (QG.Boson.transportFibre A k v) =
        spatialMatrix R * tensorPart v * (spatialMatrix R)ᵀ := by
      rw [transportFibre_tensor, screenMatrix_rest A hA k, Matrix.transpose_mul,
        projMatrix_symm, Matrix.mul_assoc (spatialMatrix R),
        projMatrix_mul hv, ← Matrix.mul_assoc,
        Matrix.mul_assoc (spatialMatrix R), mul_projMatrix hv]
    change tensorPart (QG.Boson.transportFibre A k v) i j =
      ∑ b, spinEntry R (tt i j) b * v b
    rw [he]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, spinEntry, tt, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, spatialMatrix, tensorPart, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · cases u
    simp [Fintype.sum_sum_type, spinEntry, QG.Boson.transportFibre, sc]

/-- The one-leg rest-Lorentz amplitude formula at nonzero output momentum. -/
theorem transformAmp_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (f : Amp)
    {k : Space3} (hk : k ≠ 0)
    (hf : Screen ((vacancyLorentzRotation A hA).val.symm k)
      (f ((vacancyLorentzRotation A hA).val.symm k))) (a : Component) :
    transformAmp A f k a =
      ∑ b, spinEntry (vacancyLorentzRotation A hA).val a b *
        f ((vacancyLorentzRotation A hA).val.symm k) b := by
  let R := (vacancyLorentzRotation A hA).val
  unfold transformAmp
  rw [vacancyLorentzRotation_inverse_apply A hA]
  change (Real.sqrt (‖R.symm k‖ / ‖k‖) : ℂ) * _ = _
  rw [R.symm.norm_map, div_self (norm_ne_zero_iff.mpr hk), Real.sqrt_one,
    Complex.ofReal_one, one_mul]
  rw [← transportFibre_rest A hA hf a]
  rcases a with ⟨i, j⟩ | ⟨⟩
  · exact (QG.Boson.transportFibre_tt A (R.symm k) (f (R.symm k)) i j).symm
  · rfl

private theorem exponential_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {f : Amp} (hf : Amplitude f) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ : Spins n,
      exponentialSector (transformAmp A f) n k σ =
        spinMix (vacancyLorentzRotation A hA).val
          (exponentialSector f n (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n k)) σ := by
  let R := (vacancyLorentzRotation A hA).val
  have hlegs : ∀ᵐ k : Shell n ∂volume, ∀ i, k i ≠ 0 :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae QG.Boson.ae_momentum_ne_zero
  have hscreen : ∀ᵐ k : Shell n ∂volume, ∀ i, Screen (R.symm (k i)) (f (R.symm (k i))) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae
        (R.symm.measurePreserving.quasiMeasurePreserving.ae hf.2)
  filter_upwards [hlegs, hscreen] with k hk hs σ
  simp only [exponentialSector, spinMix, vacancyShellIsometry_apply]
  rw [Finset.prod_congr rfl fun i _ => transformAmp_rest A hA f (hk i) (hs i) (σ i),
    Fintype.prod_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun τ _ => by
    simp only [Finset.prod_mul_distrib, spinWeight, mul_div_assoc]

section Fock

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

open QG.Boson (WaveIndex waveMeasure)

private def sectors : QG.Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩

private def coordinate (i : WaveIndex) : H.E →L[ℂ] Lp ℂ 2 (waveMeasure i) :=
  ((sectors F).coordinate i).mkContinuous 1 fun v => by
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h := (sectors F).coordinate_sum v
    rw [← h.tsum_eq]
    exact h.summable.le_tsum i (fun j _ => sq_nonneg _)

private theorem coordinate_ae (i : WaveIndex) (v : H.E) :
    coordinate F i v =ᵐ[waveMeasure i] fun k => F.wave i.1 v k i.2 :=
  (sectors F).coordinate_ae i v

private def pullShell (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Shell n)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Shell n)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (vacancyShellIsometry R n)
    (vacancyShellIsometry_measurePreserving R n)

private def rotatedCoordinate (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (σ : Spins n) :
    H.E →L[ℂ] Lp ℂ 2 (volume : Measure (Shell n)) :=
  ∑ τ, spinWeight R σ τ • (pullShell R.symm n).toContinuousLinearMap.comp (coordinate F ⟨n, τ⟩)

private theorem rotatedCoordinate_ae (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ)
    (σ : Spins n) (v : H.E) :
    rotatedCoordinate F R n σ v =ᵐ[volume] fun k =>
      spinMix R (F.wave n v (vacancyShellIsometry R.symm n k)) σ := by
  let J := vacancyShellIsometry R.symm n
  let mp := vacancyShellIsometry_measurePreserving R.symm n
  let g (τ : Spins n) := pullShell R.symm n (coordinate F ⟨n, τ⟩ v)
  have hg (τ : Spins n) : g τ =ᵐ[volume] fun k => F.wave n v (J k) τ :=
    (Lp.coeFn_compMeasurePreserving (coordinate F ⟨n, τ⟩ v) mp).trans
      (mp.quasiMeasurePreserving.ae (coordinate_ae F ⟨n, τ⟩ v))
  simp only [rotatedCoordinate, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hsg (τ : Spins n) : (spinWeight R σ τ • g τ) =ᵐ[volume]
      fun k => spinWeight R σ τ * F.wave n v (J k) τ :=
    (Lp.coeFn_smul (spinWeight R σ τ) (g τ)).trans ((hg τ).const_smul (spinWeight R σ τ))
  filter_upwards [ae_all_iff.mpr hsg] with k hk
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun τ _ => hk τ

private theorem coordinate_boost (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n : ℕ) (σ : Spins n) :
    (coordinate F ⟨n, σ⟩).comp (F.boost A).toLinearIsometry.toContinuousLinearMap =
      rotatedCoordinate F (vacancyLorentzRotation A hA).val n σ := by
  apply ContinuousLinearMap.ext_on F.total
  rintro _ ⟨f, hf, rfl⟩
  let R := (vacancyLorentzRotation A hA).val
  let J := vacancyShellIsometry R.symm n
  change coordinate F ⟨n, σ⟩ (F.boost A (F.expVec f)) = rotatedCoordinate F R n σ (F.expVec f)
  rw [F.helicity A f hf]
  apply Lp.ext
  filter_upwards [coordinate_ae F ⟨n, σ⟩ (F.expVec (transformAmp A f)),
    F.exponential (transformAmp A f) (QG.Boson.transform_valid A hf) n,
    rotatedCoordinate_ae F R n σ (F.expVec f), exponential_rest A hA hf n,
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (F.exponential f hf n)]
    with k h₁ h₂ h₃ h₄ h₅
  change F.wave n (F.expVec f) (J k) = exponentialSector f n (J k) at h₅
  rw [h₁, h₂, h₃, h₅]
  exact h₄ σ

/-- On every finite occupation the actual Fock boost at rest pulls every
leg by the inverse spatial rotation and applies the product spin matrix. -/
theorem wave_boost_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ : Spins n,
      F.wave n (F.boost A v) k σ =
        spinMix (vacancyLorentzRotation A hA).val
          (F.wave n v (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n k)) σ := by
  apply ae_all_iff.mpr
  intro σ
  have h := DFunLike.congr_fun (coordinate_boost F A hA n σ) v
  exact (coordinate_ae F ⟨n, σ⟩ (F.boost A v)).symm.trans
    (h ▸ rotatedCoordinate_ae F (vacancyLorentzRotation A hA).val n σ v)

end Fock

open BindingSourceCoefficients (Cartesian)
open BindingSourceBundle (MomentumBundle Tagged bundle bundle_ae)
open private vacancyRestClose_isometry vacancyMoved_isometry
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance

/-- The same spatial isometry acts separately on total momentum and the
free shell coordinates. -/
def cartesianRotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (z : Cartesian n) : Cartesian n :=
  (R z.1, vacancyShellIsometry R n z.2)

theorem cartesianRotation_measurePreserving (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    MeasurePreserving (cartesianRotation R n)
      (volume : Measure (Cartesian n)) (volume : Measure (Cartesian n)) :=
  R.measurePreserving.prod (vacancyShellIsometry_measurePreserving R n)

theorem shell_cartesianRotation (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (n : ℕ) (z : Cartesian n) :
    BindingSourceCoefficients.shell c n (cartesianRotation R n z) =
      vacancyShellIsometry R (n + 1) (BindingSourceCoefficients.shell c n z) := by
  change vacancyMoved c (R z.1) 1 (vacancyRestClose (vacancyShellIsometry R n z.2)) =
    vacancyShellIsometry R (n + 1) (vacancyMoved c z.1 1 (vacancyRestClose z.2))
  rw [vacancyRestClose_isometry, vacancyMoved_isometry]

/-- Boost covariance in the normalized Cartesian coefficients. Both
pullbacks are by the same inverse rotation, and the spin matrix is
independent of total momentum. -/
theorem coefficients_boost_rest {H : Hilbert} {c : Constants} (F : Fock H c.hbar)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (n : ℕ) (v : H.E) :
    ∀ᵐ z ∂(volume : Measure (Cartesian n)), ∀ σ : Spins (n + 1),
      BindingSourceCoefficients.coefficients F n (F.boost A v) σ z =
        spinMix (vacancyLorentzRotation A hA).val
          (fun τ => BindingSourceCoefficients.coefficients F n v τ
            (cartesianRotation (vacancyLorentzRotation A hA).val.symm n z)) σ := by
  let R := (vacancyLorentzRotation A hA).val
  filter_upwards [BindingSourceCoefficients.coefficients_ae F n (F.boost A v),
    (BindingSourceCoefficients.shell_quasiMeasurePreserving c n).ae
      (wave_boost_rest F A hA (n + 1) v),
    (cartesianRotation_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (BindingSourceCoefficients.coefficients_ae F n v)] with z h₁ h₂ h₃ σ
  change ∀ σ : Spins (n + 1), F.wave (n + 1) (F.boost A v)
      (BindingSourceCoefficients.shell c n z) σ =
    spinMix R (F.wave (n + 1) v
      (vacancyShellIsometry R.symm (n + 1) (BindingSourceCoefficients.shell c n z))) σ at h₂
  rw [h₁ σ, h₂ σ, ← shell_cartesianRotation, spinMix, spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [h₃ τ]
  ring

variable {c : Constants} (x : Realized c)

/-- A rest-fixing Lorentz action preserves the closed physical source. -/
theorem boost_mem_source (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : BindingFixedSource.source x) : x.F.boost A v.val ∈ BindingFixedSource.source x := by
  apply (BindingFixedSource.mem_source_iff x _).mpr
  intro n hn
  let R := (vacancyLorentzRotation A hA).val
  filter_upwards [wave_boost_rest x.F A hA n v.val,
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (BindingFixedSource.wave_zero x v hn)] with k hb hv
  change x.F.wave n v.val (vacancyShellIsometry R.symm n k) = 0 at hv
  funext σ
  rw [hb σ, hv]
  simp [spinMix]

/-- The physical source coordinates of the closed binding source. -/
def sourceBundle : BindingFixedSource.source x →ₗᵢ[ℂ] MomentumBundle :=
  bundle.toLinearIsometry.comp BindingFixedSource.coefficients

theorem bundle_cartesian_ae (f : Tagged) (n : ℕ) :
    ∀ᵐ p ∂(volume : Measure Space3), ∀ᵐ q ∂(volume : Measure (Shell n)),
      ∀ σ : Spins (n + 1), bundle f p n σ q = f n σ (p, q) := by
  have h (σ : Spins (n + 1)) :
      ∀ᵐ p ∂(volume : Measure Space3), ∀ᵐ q ∂(volume : Measure (Shell n)),
        bundle f p n σ q = f n σ (p, q) := by
    filter_upwards [bundle_ae f n σ, BindingSourceFubini.ae_cartesianFubini n (f n σ)] with p h₁ h₂
    rw [h₁]
    exact h₂
  filter_upwards [ae_all_iff.mpr h] with p hp
  exact ae_all_iff.mpr hp

/-- The actual rest-Lorentz action in the physical source bundle. The
momentum pull is independent of the internal free-leg and spin action. -/
theorem sourceBundle_boost_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : BindingFixedSource.source x) :
    ∀ᵐ p ∂(volume : Measure Space3), ∀ n : ℕ, ∀ᵐ q ∂(volume : Measure (Shell n)),
      ∀ σ : Spins (n + 1),
        sourceBundle x ⟨x.F.boost A v.val, boost_mem_source x A hA v⟩ p n σ q =
          spinMix (vacancyLorentzRotation A hA).val
            (fun τ => sourceBundle x v ((vacancyLorentzRotation A hA).val.symm p) n τ
              (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n q)) σ := by
  let R := (vacancyLorentzRotation A hA).val
  let w : BindingFixedSource.source x := ⟨x.F.boost A v.val, boost_mem_source x A hA v⟩
  let f : Tagged := BindingFixedSource.coefficients v
  let g : Tagged := BindingFixedSource.coefficients w
  apply ae_all_iff.mpr
  intro n
  have hcart :
      (fun z : Cartesian n => fun σ => g n σ z) =ᵐ[
        (volume : Measure Space3).prod (volume : Measure (Shell n))]
      fun z => fun σ => spinMix R (fun τ => f n τ (cartesianRotation R.symm n z)) σ :=
    (coefficients_boost_rest x.F A hA n v.val).mono fun _ hz => funext hz
  filter_upwards [bundle_cartesian_ae g n, Measure.ae_ae_eq_curry_of_prod hcart,
    R.symm.measurePreserving.quasiMeasurePreserving.ae (bundle_cartesian_ae f n)] with p hg hc hf
  have hf' := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae hf
  filter_upwards [hg, hc, hf'] with q h₁ h₂ h₃ σ
  change bundle g p n σ q =
    spinMix R (fun τ => bundle f (R.symm p) n τ (vacancyShellIsometry R.symm n q)) σ
  have h₂σ := congrFun h₂ σ
  change g n σ (p, q) = spinMix R (fun τ =>
    f n τ (R.symm p, vacancyShellIsometry R.symm n q)) σ at h₂σ
  exact (h₁ σ).trans (h₂σ.trans
    (congrArg (fun u => spinMix R u σ) (funext fun τ => (h₃ τ).symm)))

end QG.Scalar.Binding.BindingSourceRotation
