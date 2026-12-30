import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossScalarRemainder
import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossTensorCommuted
import QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar

/-! The literal affine scalar momentum and configuration-gradient rows
with the frozen wave and shift coefficients outside each spatial word. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientJets RateJets scalarRow)

open private scalarField scalarPrincipal scalar_principal_row from QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private slice_profile_l2 from QG.Scalar.Geometry.Radial.Regularity.RadialNoLossInputs
open private radial_word_add from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_sum radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The order-six scalar principal row applied to a general spatial
word, with the coefficients at the fixed continuation date. -/
def scalarCommutedPrincipal (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (q : Option Axis) (l : List Axis) : Function3 :=
  match q with
  | none => fun x => ∑ i,
      (radialPrincipalWeight A t x sc (some i) *
        spatialDerivative (partialD (partialD (position w sc) i) i) l x +
      (A.a t).2.2 i x * spatialDerivative (partialD (velocity w sc) i) l x)
  | some k => fun x => radialPrincipalWeight A t x sc none *
      spatialDerivative (partialD (velocity w sc) k) l x +
      ∑ i, (A.a t).2.2 i x *
        spatialDerivative (partialD (partialD (position w sc) k) i) l x

private theorem scalar_principal_slots (t : ℝ) (q : Option Axis) (x : Space3)
    (f : Axis → Option Axis → ℝ) :
    (∑ a : Axis × Option Axis, scalarPrincipal (A := A) t q a x * f a.1 a.2) =
      match q with
      | none => ∑ i, (radialPrincipalWeight A t x sc (some i) * f i (some i) +
          (A.a t).2.2 i x * f i none)
      | some k => radialPrincipalWeight A t x sc none * f k none +
          ∑ i, (A.a t).2.2 i x * f i (some k) := by
  rw [Fintype.sum_prod_type]
  cases q with
  | none =>
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option, Finset.sum_eq_single i]
    · simp [scalarPrincipal, add_comm]
    · intro j _ hj
      simp [scalarPrincipal, hj]
    · simp
  | some k =>
    have he (i : Axis) :
        (∑ j : Option Axis, scalarPrincipal (A := A) t (some k) (i,j) x * f i j) =
          (if i = k then radialPrincipalWeight A t x sc none * f k none else 0) +
          (A.a t).2.2 i x * f i (some k) := by
      rw [Fintype.sum_option, Finset.sum_eq_single k]
      · by_cases hi : i = k
        · subst i
          simp [scalarPrincipal]
        · simp [scalarPrincipal, hi, Ne.symm hi]
      · intro j _ hj
        simp [scalarPrincipal, Ne.symm hj]
      · simp
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]

private theorem scalar_principal_commuted_eq (t : ℝ) (w : Amp) (q : Option Axis)
    (l : List Axis) (x : Space3) :
    (∑ a : Axis × Option Axis, scalarPrincipal (A := A) t q a x *
      spatialDerivative (partialD (scalarField w a.2) a.1) l x) =
      scalarCommutedPrincipal A t w q l x := by
  rw [scalar_principal_slots t q x (fun i a =>
    spatialDerivative (partialD (scalarField w a) i) l x)]
  cases q <;> rfl

/-- At order six the frozen terms are the original raw principal matrix
acting on the scalar row's free profile. -/
theorem scalar_commuted_principal_eq_orderSix (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (q : Option Axis) (l : RadialSpatialWordSix)
    (x : Space3) :
    scalarCommutedPrincipal A t w q (List.ofFn l.2) x =
      ∑ k, ∑ a, radialRawPrincipalSix A t k x ((l, sc), q) a *
        partialD (rawRadialProfileSix w a) k x := by
  rw [scalar_principal_row (A := A) t w q l x, ← scalar_principal_commuted_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : ∀ n : ℕ, ContDiff ℝ n (scalarField w a.2) := by
    cases a.2 with
    | none => exact velocity_smooth_order hw sc
    | some k => exact fun n => partialD_smooth (position_smooth_order hw sc (n+1)) k
  rw [radial_word_partialD hs]

private theorem scalar_frozen_coefficients (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ B ≥ 0, ∀ (r : SelectedScalarDirection A K C) q a,
      CoefficientJets m B (scalarPrincipal (A := A) r.t q a) := by
  obtain ⟨Z,hZ,hShift⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK m
  obtain ⟨N,hN,_,hTime⟩ := time_coeff_ray (A := A) hK hC hm
  obtain ⟨F,hF,_,hFlux⟩ := flux_coeff_ray (A := A) hK hC hm 0 0
  let B := max Z (max N F)
  have hB : 0 ≤ B := hZ.trans (le_max_left _ _)
  refine ⟨B,hB,fun r q a => ?_⟩
  have hT : N ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hS : F ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hWave (j : Option Axis) :
      CoefficientJets m B (fun x => radialPrincipalWeight A r.t x sc j) := by
    cases j with
    | none =>
      simpa only [funext (r.time_coeff_zero hK)] using (hTime r).2.1.mono hT
    | some i =>
      have he : r.scalarFluxCoeff 0 0 0 = fun x => radialPrincipalWeight A r.t x sc (some i) :=
        funext fun x => by
          rw [r.flux_coeff_zero hK]
          simp [kr, radialPrincipalWeight, sc]
      exact he ▸ (hFlux r).2.1.mono hS
  by_cases h : q = a.2
  · rw [show scalarPrincipal (A := A) r.t q a = (A.a r.t).2.2 a.1 from
      funext fun x => by simp [scalarPrincipal, h]]
    refine ⟨((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (true,some a.1))).1,
      fun l hl x => ?_⟩
    exact ((hShift r.t r.ht (true,some a.1) l hl).1 x).trans (le_max_left _ _)
  by_cases h' : (q = none ∧ a.2 = some a.1) ∨ (a.2 = none ∧ q = some a.1)
  · rw [show scalarPrincipal (A := A) r.t q a =
      (fun x => radialPrincipalWeight A r.t x sc a.2) from
        funext fun x => by simp [scalarPrincipal, h, h']]
    exact hWave a.2
  · rw [show scalarPrincipal (A := A) r.t q a = 0 from
      funext fun x => by simp [scalarPrincipal, h, h']]
    exact ⟨fun _ => contDiff_const, fun l _ x => by
      simpa only [spatialDerivative_zero, Pi.zero_apply, norm_zero] using hB⟩

private theorem scalar_field_jet_price (m : ℕ) (r : SelectedScalarDirection A K C) (q : Option Axis) :
    RateJets m (2 * weight m r) (scalarField r.w q) := by
  cases q with
  | none => exact ⟨velocity_smooth_order r.hw sc, slice_profile_l2 r.hw none⟩
  | some k => exact ⟨fun n => partialD_smooth (position_smooth_order r.hw sc (n+1)) k,
      slice_profile_l2 r.hw (some k)⟩

private theorem scalar_selected_priced (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (q : Option Axis) :
    ∃ D ≥ 0, ∃ d : SelectedScalarDirection A K C → Function3,
      ∀ r, RateJets m (D * weight m r) (d r) ∧
        ∀ x, HasDerivAt (fun s => scalarRow q r s x)
          (d r x + scalarCommutedPrincipal A r.t r.w q [] x) 0 := by
  cases q with
  | none => exact gen_scalar_momentum_priced hK hC hm
  | some k =>
    simpa only [scalarRow, scalarCommutedPrincipal, spatialDerivative, List.foldr_nil, ← add_assoc]
      using gen_scalar_config_priced (A := A) hK hC hm k

/-- Arbitrary-order no-loss commutation on the original selected ray.
The constant is independent of the scalar row, direction and word. -/
theorem selected_scalar_commuted_price (hK : IsCompact K) (hC : 0 ≤ C)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ 0, ∃ X : Option Axis → SelectedScalarDirection A K C → Function3,
      ∀ q r, (∀ x, HasDerivAt (fun s => scalarRow q r s x) (X q r x) 0) ∧
        (∀ n : ℕ, ContDiff ℝ n (X q r)) ∧
        ∀ l : List Axis, l.length ≤ m →
          let R := spatialDerivative (X q r) l - scalarCommutedPrincipal A r.t r.w q l
          MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * weight m r := by
  choose D hD d hd using scalar_selected_priced (A := A) (C := C) hK hC hm
  obtain ⟨B,hB,hCoefficients⟩ := scalar_frozen_coefficients (A := A) hK hC hm
  let F := ∑ q, D q
  have hF : 0 ≤ F := Finset.sum_nonneg (fun q _ => hD q)
  let L : ℝ := 2 ^ m * (B * 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let V (q : Option Axis) (r : SelectedScalarDirection A K C) (a : Axis × Option Axis) : Function3 :=
    scalarPrincipal (A := A) r.t q a * partialD (scalarField r.w a.2) a.1
  let X (q : Option Axis) (r : SelectedScalarDirection A K C) : Function3 :=
    d q r + ∑ a, V q r a
  refine ⟨F + (Fintype.card (Axis × Option Axis) : ℝ) * L, by positivity, X, fun q r => ?_⟩
  have hs (a : Axis × Option Axis) (n : ℕ) : ContDiff ℝ n (V q r a) :=
    ((hCoefficients r q a).smooth n).mul
      (partialD_smooth ((scalar_field_jet_price m r a.2).smooth (n+1)) a.1)
  have hsum (n : ℕ) : ContDiff ℝ n (∑ a, V q r a) := by
    rw [show (∑ a, V q r a) = (fun x => ∑ a, V q r a x) from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum (fun a _ => hs a n)
  refine ⟨fun x => ((hd q r).2 x).congr_deriv ?_,
    fun n => ((hd q r).1.smooth n).add (hsum n), fun l hl => ?_⟩
  · simp only [X, V, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
    rw [← scalar_principal_commuted_eq (A := A) r.t r.w q [] x]
    rfl
  let e (a : Axis × Option Axis) : Function3 := spatialDerivative (V q r a) l -
    scalarPrincipal (A := A) r.t q a * spatialDerivative (partialD (scalarField r.w a.2) a.1) l
  have hE (a : Axis × Option Axis) :
      MemLp (e a) 2 volume ∧ lpNorm (e a) 2 volume ≤ L * weight m r := by
    have h := radial_principal_leibniz_remainder (hCoefficients r q a)
      (scalar_field_jet_price m r a.2) hB (by positivity [weight_nonneg m r]) a.1 l hl
    exact ⟨h.1, h.2.trans_eq (by dsimp only [L]; ring)⟩
  have he : spatialDerivative (X q r) l - scalarCommutedPrincipal A r.t r.w q l =
      spatialDerivative (d q r) l + ∑ a, e a := by
    dsimp only [X]
    rw [radial_word_add (hd q r).1.smooth hsum l, radial_word_sum _ (fun a _ => hs a)]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, e,
      Finset.sum_sub_distrib]
    rw [← scalar_principal_commuted_eq]
    ring
  have hD' := (hd q r).1.bound l hl
  have hE' := memLp_finsetSum' Finset.univ (fun a _ => (hE a).1)
  change MemLp (spatialDerivative (X q r) l - scalarCommutedPrincipal A r.t r.w q l) 2 volume ∧ _
  rw [he]
  refine ⟨hD'.1.add hE', (lpNorm_add_le hD'.1 (by norm_num)).trans ?_⟩
  calc
    _ ≤ D q * weight m r + ∑ _ : Axis × Option Axis, L * weight m r :=
      add_le_add hD'.2 ((lpNorm_sum_le (s := Finset.univ)
        (fun a _ => (hE a).1) (by norm_num)).trans (Finset.sum_le_sum fun a _ => (hE a).2))
    _ ≤ F * weight m r + ∑ _ : Axis × Option Axis, L * weight m r := by
      refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (weight_nonneg m r)) _
      exact Finset.single_le_sum (fun a _ => hD a) (Finset.mem_univ q)
    _ = (F + (Fintype.card (Axis × Option Axis) : ℝ) * L) * weight m r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The two literal scalar ADM rows, with one compact-date bound for all
ordered words of length at most `m`, in spatial Lebesgue L². -/
theorem radial_affine_scalar_commuted_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ 0, ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ X : Option Axis → Function3,
        (∀ q x, HasDerivAt (fun s => radialAffineScalarRate A t w q s x) (X q x) 0) ∧
        (∀ q (n : ℕ), ContDiff ℝ n (X q)) ∧
        ∀ q (l : List Axis), l.length ≤ m →
          let R := spatialDerivative (X q) l - scalarCommutedPrincipal A t w q l
          MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * xNorm m w := by
  obtain ⟨C,hC,hDirections⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,X,hX⟩ := selected_scalar_commuted_price (A := A) hK hC m hm
  refine ⟨B,hB,fun t ht w hw => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hDirections t ht w hw
  refine ⟨fun q => X q r, fun q x => ?_, fun q => (hX q r).2.1, fun q l hl => ?_⟩
  · rw [← hr, ← hw']
    cases q with
    | none => exact (hX none r).1 x
    | some k => exact (hX (some k) r).1 x
  · rw [← hr, ← hw']
    exact (hX q r).2.2 l hl

end QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
