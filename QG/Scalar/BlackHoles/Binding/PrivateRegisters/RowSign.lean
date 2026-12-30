import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
import QG.Boson.LegActions

/-! The scalar sign on the full physical source and its canonical marker rows. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace Topology ComplexConjugate
open QG.Canonical.BindingRanges (rowSpan)
open ContinuousLinearMap

namespace QG.Scalar.Binding.RowSign

open private coordinate coordinate_ae from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-- The scalar reflection is diagonal in the labelled spin fibres. -/
def weight {n : ℕ} (σ : Spins n) : ℂ :=
  ∏ i, if σ i = sc then (-1 : ℂ) else 1

private theorem exponential_sign {n : ℕ} (f : Amp) (k : Shell n) (σ : Spins n) :
    exponentialSector (signAmp f) n k σ = weight σ * exponentialSector f n k σ := by
  unfold exponentialSector weight
  have h (i : Fin n) : signAmp f (k i) (σ i) =
      (if σ i = sc then (-1 : ℂ) else 1) * f (k i) (σ i) := by
    by_cases hs : σ i = sc <;> simp [signAmp, hs]
  simp only [h, Finset.prod_mul_distrib, mul_div_assoc]

section Fock

variable {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F)

private theorem coordinate_sign (n : ℕ) (σ : Spins n) :
    (coordinate F ⟨n, σ⟩).comp T.sign.toLinearIsometry.toContinuousLinearMap =
      weight σ • coordinate F ⟨n, σ⟩ := by
  apply ContinuousLinearMap.ext_on F.total
  rintro _ ⟨f, hf, rfl⟩
  change coordinate F ⟨n, σ⟩ (T.sign (F.expVec f)) = weight σ • coordinate F ⟨n, σ⟩ (F.expVec f)
  rw [T.onSign f hf]
  apply Lp.ext
  filter_upwards [coordinate_ae F ⟨n, σ⟩ (F.expVec (signAmp f)),
    F.exponential (signAmp f) (QG.Boson.sign_valid hf) n,
    Lp.coeFn_smul (weight σ) (coordinate F ⟨n, σ⟩ (F.expVec f)),
    coordinate_ae F ⟨n, σ⟩ (F.expVec f), F.exponential f hf n] with k h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃]
  change exponentialSector (signAmp f) n k σ = weight σ * coordinate F ⟨n, σ⟩ (F.expVec f) k
  rw [h₄, h₅, exponential_sign]

/-- The actual Fock scalar sign multiplies every spin coefficient by its
scalar-leg parity, with the tensor components unchanged. -/
theorem wave_sign (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, ∀ σ : Spins n, F.wave n (T.sign v) k σ = weight σ * F.wave n v k σ := by
  apply ae_all_iff.mpr
  intro σ
  have hs := DFunLike.congr_fun (coordinate_sign T n σ) v
  change coordinate F ⟨n, σ⟩ (T.sign v) = weight σ • coordinate F ⟨n, σ⟩ v at hs
  filter_upwards [coordinate_ae F ⟨n, σ⟩ (T.sign v), coordinate_ae F ⟨n, σ⟩ v,
    Lp.coeFn_smul (weight σ) (coordinate F ⟨n, σ⟩ v)] with k h₁ h₂ h₃
  rw [← h₁, hs, h₃]
  exact congrArg (weight σ * ·) h₂

theorem involutive : Function.Involutive T.sign := by
  have he : T.sign.trans T.sign = LinearIsometryEquiv.refl ℂ H.E := by
    apply QG.Recognition.unitaryOnTotal (v := fun f : QG.Boson.ValidAmp => F.expVec f)
    · rw [QG.Recognition.totalSpan, QG.Boson.coherent_range]
      exact F.total
    · rintro ⟨f, hf⟩
      change T.sign (T.sign (F.expVec f)) = F.expVec f
      rw [T.onSign f hf, T.onSign _ (QG.Boson.sign_valid hf), QG.Boson.sign_involutive]
  exact DFunLike.congr_fun he

end Fock

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)

private def signedResidual {n : ℕ} (g : Space3 → Sector n) : Space3 → Sector n :=
  fun q k σ => ((-1 : ℂ) ^ 3 * weight σ) * g q k σ

private theorem weight_split {n : ℕ} (τ : Equiv.Perm (Fin (n + 3)))
    (σ : Spins (n + 3)) (h : ∀ i : Fin 3, σ (τ (Fin.natAdd n i)) = sc) :
    weight σ = (-1 : ℂ) ^ 3 * weight (σ ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))) := by
  have hp :
      weight σ = weight (σ ∘ τ) :=
    (Fintype.prod_equiv τ _ _ (fun _ => rfl)).symm
  rw [hp, weight, Fin.prod_univ_add]
  simp only [Function.comp_apply, h, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_comm _ _

/-- The three scalar marker legs give a fixed parity and the remaining
scalar reflection acts only on the residual spin coefficient. -/
theorem sectionWave_sign {n : ℕ} (a : ℝ) (copy hard : Bool) (U : Set ℝ)
    (g : Space3 → Sector n) (k : Shell (n + 3)) (σ : Spins (n + 3)) :
    weight σ * Body.sectionWave p x a copy hard U g k σ =
      Body.sectionWave p x a copy hard U (signedResidual g) k σ := by
  unfold Body.sectionWave
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only
  split_ifs with h
  · rw [weight_split τ σ h.1]
    unfold signedResidual
    ring
  · rw [mul_zero]

/-- Both copies of the closed marker row reduce the true scalar sign. -/
theorem rowSpan_mapsTo (m : ℕ) (copy : Bool) (U : Set ℝ) :
    MapsTo x.θ.boundary.symmetry.sign (rowSpan x p m copy U) (rowSpan x p m copy U) := by
  let T := x.θ.boundary.symmetry
  let L := RowTableSpectrum.rowSubmodule p x m copy U
  rw [← RowTableSpectrum.rowSubmodule_coe p x m copy U]
  change L ≤ L.comap T.sign.toLinearEquiv.toLinearMap
  apply Submodule.topologicalClosure_minimal _ _
    ((Submodule.isClosed_topologicalClosure _).preimage T.sign.continuous)
  apply Submodule.span_le.mpr
  rintro v ⟨n, g, hard, hzero, hw⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨n, signedResidual g, hard, fun j hj => ?_, ?_⟩
  · filter_upwards [wave_sign T j v, hzero j hj] with k hs hz
    funext σ
    change x.F.wave j (T.sign v) k σ = 0
    rw [hs σ, hz]
    exact mul_zero _
  · filter_upwards [wave_sign T (n+3) v, hw] with k hs h
    funext σ
    change x.F.wave (n+3) (T.sign v) k σ = _
    rw [hs σ, h]
    exact sectionWave_sign p x _ _ _ _ g k σ

section Parity

variable {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F)

/-- The eigenvalue read by a physical vacancy with five or six scalar legs. -/
def eigenvalue (even : Bool) : ℂ := if even then 1 else -1

@[simp] theorem eigenvalue_sq (even : Bool) : eigenvalue even * eigenvalue even = 1 := by
  cases even <;> norm_num [eigenvalue]

/-- Resolve the Fock space by scalar sign, retaining all tensor components. -/
def parity (even : Bool) : Op H :=
  (1 / 2 : ℂ) • (1 + eigenvalue even • unitaryOp T.sign)

theorem parity_apply (even : Bool) (v : H.E) :
    parity T even v = (1 / 2 : ℂ) • (v + eigenvalue even • T.sign v) := rfl

theorem parity_eigen (even : Bool) (v : H.E) :
    T.sign (parity T even v) = eigenvalue even • parity T even v := by
  rw [parity_apply, map_smul, map_add, map_smul, involutive T]
  cases even <;> simp only [eigenvalue, Bool.false_eq_true, ite_false, ite_true,
    one_smul, neg_one_smul] <;> module

theorem parity_fix {even : Bool} {v : H.E} (hv : T.sign v = eigenvalue even • v) :
    parity T even v = v := by
  rw [parity_apply, hv, smul_smul, eigenvalue_sq, one_smul, ← two_smul ℂ v, smul_smul]
  norm_num

theorem sign_selfAdjoint : IsSelfAdjoint (unitaryOp T.sign) := by
  have h : T.sign.symm = T.sign := by
    apply LinearIsometryEquiv.ext
    intro v
    apply T.sign.injective
    rw [T.sign.apply_symm_apply, involutive T]
  exact T.sign.adjoint_eq_symm.trans (congrArg unitaryOp h)

theorem parity_isStarProjection (even : Bool) : IsStarProjection (parity T even) := by
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    exact parity_fix T (parity_eigen T even v)
  · have hs := (sign_selfAdjoint T).star_eq
    show star (parity T even) = parity T even
    rw [parity, star_smul, star_add, star_one, star_smul, hs]
    cases even <;> norm_num [eigenvalue]

theorem parity_sum : parity T false + parity T true = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change parity T false v + parity T true v = v
  simp only [parity_apply, eigenvalue, Bool.false_eq_true, ite_false, ite_true, one_smul,
    neg_one_smul]
  module

theorem parity_commutes (even : Bool) {R : Op H}
    (h : Commute R (unitaryOp T.sign)) : Commute R (parity T even) :=
  (Commute.one_right R |>.add_right (h.smul_right _)).smul_right _

end Parity

/-- The physical scalar sign preserves each canonical row projection. -/
theorem row_commutes (first m : ℕ) (copy : Bool) :
    Commute (RowProjections.row x p first m copy) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let R := RowProjections.row x p first m copy
  let T := x.θ.boundary.symmetry
  let Q := unitaryOp T.sign
  by_cases hm : first ≤ m
  · have h : R * (Q * R) = Q * R := by
      apply ContinuousLinearMap.ext
      intro v
      have hv : T.sign (R v) ∈ Set.range R := by
        rw [RowProjections.rowRange x p first m hm copy]
        apply rowSpan_mapsTo p x m copy univ
        rw [← RowProjections.rowRange x p first m hm copy]
        exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hv
      change R (T.sign (R v)) = T.sign (R v)
      rw [← hw]
      exact congrArg (fun P : Op x.H => P w) (RowProjections.rowProjection x p first m copy).2
    have hR : star R = R := (RowProjections.rowProjection x p first m copy).1.star_eq
    have hQ : star Q = Q := (sign_selfAdjoint T).star_eq
    have h' : (R * Q) * R = R * Q := by
      simpa only [star_mul, hR, hQ] using congrArg star h
    exact h'.symm.trans ((mul_assoc R Q R).trans h)
  · rw [RowProjections.rowBeforeStart x p first m (lt_of_not_ge hm) copy]
    exact Commute.zero_left _

theorem fixedRow_commutes {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hMoving : Commute G.moving (unitaryOp x.θ.boundary.symmetry.sign)) (i : ℕ) :
    Commute (G.fixedRow i) (unitaryOp x.θ.boundary.symmetry.sign) := by
  have hl := row_commutes p x (GlobalTableSpectrum.floor j) i false
  have hr := row_commutes p x (GlobalTableSpectrum.floor j) i true
  exact hl.add_left (hr.sub_left (hr.mul_left hMoving))

/-- The price multiplier is scalar on the same Fock shell, so it commutes
with the scalar sign on all vectors. -/
theorem table_bounded_commutes {j : ℕ} (G : FixedCompression.Inputs p x j)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (G.table.bounded f) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let E := RowTableSpectrum.sectors x
  let A := RowTableCarrier.tableObservable p c x G.enclosure
  let B := G.table.bounded f
  let T := x.θ.boundary.symmetry
  apply ContinuousLinearMap.ext
  intro v
  change B (T.sign v) = T.sign (B v)
  apply E.ext
  intro n
  have h₁ := A.spectral_bounded E hf n (T.sign v)
  have h₂ := A.spectral_bounded E hf n v
  change ∀ᵐ k ∂volume, x.F.wave n (B (T.sign v)) k =
    f (A.value n k) • x.F.wave n (T.sign v) k at h₁
  change ∀ᵐ k ∂volume, x.F.wave n (B v) k = f (A.value n k) • x.F.wave n v k at h₂
  filter_upwards [h₁, h₂, wave_sign T n v, wave_sign T n (B v)] with k hb hv hs hsb
  funext σ
  change x.F.wave n (B (T.sign v)) k σ = x.F.wave n (T.sign (B v)) k σ
  rw [hb, hsb σ, hv]
  change f (A.value n k) * x.F.wave n (T.sign v) k σ =
    weight σ * (f (A.value n k) * x.F.wave n v k σ)
  rw [hs σ]
  ring

/-- Scalar parity reduces every measurable compressed price event. -/
theorem compressed_cut_parity {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hMoving : Commute G.moving (unitaryOp x.θ.boundary.symmetry.sign))
    (even : Bool) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((FixedCompression.spectrum G).P U) (parity x.θ.boundary.symmetry even) := by
  let T := x.θ.boundary.symmetry
  apply FixedCompression.cut_commutes G (parity T even) (parity_isStarProjection T even)
    (fun i => parity_commutes T even (fixedRow_commutes p x G hMoving i)) _ hU
  intro i hi
  exact parity_commutes T even
    (table_bounded_commutes p x G (RowTableBlocks.blockSymbol_bb ((le_max_left 1024 j).trans hi)))

/-- The full fixed row and refined price bin admit an orthogonal parity split. -/
theorem component_parity {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hMoving : Commute G.moving (unitaryOp x.θ.boundary.symmetry.sign))
    (a : BindingHeadBins.Index) (even : Bool) :
    Commute (BindingHeadBins.projection G a) (parity x.θ.boundary.symmetry even) :=
  (compressed_cut_parity p x G hMoving even measurableSet_Ico).mul_left
    (parity_commutes _ _ (fixedRow_commutes p x G hMoving a.1))


/-- The even projection recovers the full scalar-sign operator. -/
theorem sign_eq_parity {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F) :
    unitaryOp T.sign = (2 : ℂ) • parity T true - 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change T.sign v = (2 : ℂ) • parity T true v - v
  simp only [parity_apply, eigenvalue, ite_true, one_smul]
  module

theorem component_sign {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hMoving : Commute G.moving (unitaryOp x.θ.boundary.symmetry.sign))
    (a : BindingHeadBins.Index) :
    Commute (BindingHeadBins.projection G a) (unitaryOp x.θ.boundary.symmetry.sign) := by
  rw [sign_eq_parity]
  exact ((component_parity p x G hMoving a true).smul_right _).sub_right (Commute.one_right _)

theorem momentum_sign {S : Set Space3} (hS : MeasurableSet S) :
    Commute (RowMomentum.cut x S) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := x.θ.boundary.symmetry
  apply ContinuousLinearMap.ext
  intro v
  change RowMomentum.cut x S (T.sign v) = T.sign (RowMomentum.cut x S v)
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [RowMomentum.cut_wave x hS n (T.sign v), RowMomentum.cut_wave x hS n v,
    wave_sign T n v, wave_sign T n (RowMomentum.cut x S v)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (RowMomentum.cut x S (T.sign v)) k σ =
    x.F.wave n (T.sign (RowMomentum.cut x S v)) k σ
  rw [h₁, h₄ σ, h₂]
  by_cases h : Body.momentum c k ∈ S <;>
    simp only [h, ite_true, ite_false, h₃, Pi.zero_apply, mul_zero]

open BindingSourceRotation
open private RowRotation.spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

theorem rotation_sign (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (unitaryOp (x.F.boost A)) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := x.θ.boundary.symmetry
  let R := (vacancyLorentzRotation A hA).val
  apply ContinuousLinearMap.ext
  intro v
  change x.F.boost A (T.sign v) = T.sign (x.F.boost A v)
  apply (RowTableSpectrum.sectors x).ext
  intro n
  let pull := vacancyShellIsometry R.symm n
  filter_upwards [wave_boost_rest x.F A hA n (T.sign v), wave_boost_rest x.F A hA n v,
    wave_sign T n (x.F.boost A v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (wave_sign T n v)] with k hb hv hs hp
  funext σ
  change x.F.wave n (x.F.boost A (T.sign v)) k σ =
    x.F.wave n (T.sign (x.F.boost A v)) k σ
  rw [hb σ, hs σ, hv σ]
  simp only [spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  change spinWeight R σ τ * x.F.wave n (T.sign v) (pull k) τ = _
  change ∀ τ, x.F.wave n (T.sign v) (pull k) τ = weight τ * x.F.wave n v (pull k) τ at hp
  rw [hp τ]
  by_cases h : spinWeight R σ τ = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  · have he : weight σ = weight τ := Finset.prod_congr rfl fun i _ => by
      simp only [RowRotation.spinWeight_scalar_iff R h i]
    rw [he]
    ring

private theorem weight_conj {n : ℕ} (σ : Spins n) : conj (weight σ) = weight σ := by
  rw [weight, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : σ i = sc <;> simp [h]

theorem mate_sign : Function.Commute x.θ.boundary.symmetry.mate x.θ.boundary.symmetry.sign := by
  let T := x.θ.boundary.symmetry
  intro v
  apply (RowTableSpectrum.sectors x).ext
  intro n
  have hneg : MeasurePreserving (fun k : Shell n => -k) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [vacancyFock_wave_mate x.F T (T.sign v) n,
    hneg.quasiMeasurePreserving.ae (wave_sign T n v),
    wave_sign T n (T.mate v), vacancyFock_wave_mate x.F T v n] with k hm hp hs hv
  funext σ
  change x.F.wave n (T.mate (T.sign v)) k σ =
    x.F.wave n (T.sign (T.mate v)) k σ
  rw [congrFun hm σ, hs σ, congrFun hv σ, QG.Boson.mateSector, QG.Boson.mateSector]
  change ∀ τ, x.F.wave n (T.sign v) (-k) τ = weight τ * x.F.wave n v (-k) τ at hp
  rw [hp σ, map_mul, weight_conj]

theorem mate_parity (even : Bool) :
    Function.Commute x.θ.boundary.symmetry.mate (parity x.θ.boundary.symmetry even) := by
  let T := x.θ.boundary.symmetry
  intro v
  have h := mate_sign x v
  let M := RowMate.mateOp T
  change M (parity T even v) = parity T even (M v)
  rw [parity_apply, parity_apply, map_smulₛₗ, map_add, map_smulₛₗ]
  change M (T.sign v) = T.sign (M v) at h
  rw [h]
  rw [show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by
    rw [map_div₀, map_one]; congr 1; exact Complex.conj_ofReal 2]
  cases even <;> norm_num [eigenvalue]

end QG.Scalar.Binding.RowSign
