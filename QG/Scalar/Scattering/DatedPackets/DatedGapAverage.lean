import QG.Scalar.Scattering.DatedPackets.DatedGapDaughterSupport
import QG.Scalar.Scattering.DatedPackets.DatedGapEquivariance

/-! Removing the Haar, charge and reality averages on the full
one-to-two Cartesian matrix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Removal

open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private cartesianShellContact from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private cartesianShellContact_zero_single from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleBose
open private rotation_no_single sign_no_single mate_no_single singleShell_preserving
  pairTotal_pullback from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

/-- The daughter row already restricts the parent to the same shell. -/
theorem datedGapDaughters_clip (p : Packets x) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) {B : ℝ}
    (hB : c.hbar / cutDyad D.first n ≤ B) (v : x.H.E) :
    datedGapDaughters p S cut D n ((S.fock c.hbar).energy.P (Iic B) v) =
      datedGapDaughters p S cut D n v := by
  let A := ShellObservable.charge c.hbar
  let Q := (S.fock c.hbar).energy.P (Iic B)
  have hw := A.spectral_event S (Prod.fst ⁻¹' Iic B) (measurable_fst measurableSet_Iic) 1 v
  apply ext_inner_left ℂ
  intro u
  rw [datedGapDaughters_inner p hF, datedGapDaughters_inner p hF]
  apply sectorInner_congr EventuallyEq.rfl
  filter_upwards [pairTotal_pullback.ae (singleShell_preserving.quasiMeasurePreserving.ae hw)]
    with k hk
  by_cases h : rareReturn_gapShell cut D n (k 0,k 1) = 0
  · rw [datedGapRow_vanish c cut D n _ k h, datedGapRow_vanish c cut D n _ k h]
  have hs : ‖k 0 + k 1‖ < (cutDyad D.first n)⁻¹ := by
    have ha : ‖-k 0 - k 1‖ < (cutDyad D.first n)⁻¹ :=
      ((rareReturn_gapShell_support cut D n _ h).2.2.1 2).2
    rwa [sub_eq_add_neg, ← neg_add, norm_neg] at ha
  let q : Shell 1 := fun _ => k 0 + k 1
  have he : (freeTotal c.hbar q).1 ≤ B := by
    rw [freeTotal_time, Fin.sum_univ_one]
    apply le_trans _ hB
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hs.le c.quantum.le
  change S.wave 1 (Q v) q = if (freeTotal c.hbar q).1 ≤ B then S.wave 1 v q else 0 at hk
  rw [ite_eq_left he] at hk
  change datedGapRow c cut D n (S.wave 1 (Q v)) k = _
  funext b
  dsimp only [q] at hk
  simp only [datedGapRow, hk]

/-- The Hermitian contact has just its raising entry on this test.
Its signed projection has exactly the physical phase iℏ. -/
theorem datedGapDaughters_average (p : Packets x) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (u v : x.H.E) (hu : S.wave 1 u =ᵐ[volume] 0) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    let K (a b : x.H.E) := ∫ q, cartesianShellContact c R D.rho ℓ s
      (S.wave 2 a) (S.wave 1 b) q ∂relativeEntry_wickShellMeasure 0
    let P (a b : x.H.E) := (Real.sqrt s : ℂ) * (K a b + star (K b a))
    let A (a b : x.H.E) := ∫ g : Rotation, P ((wickVertexDyadic_physicalRotation S g).symm a)
      ((wickVertexDyadic_physicalRotation S g).symm b) ∂rotationHaar
    let B (a b : x.H.E) := (A a b + A (S.sign a) (S.sign b)) / 2
    (B u v - star (B (S.mate u) (S.mate v))) / 2 =
      ⟪u, (Complex.I * (c.hbar : ℂ)) • datedGapDaughters p S cut D n v⟫_ℂ := by
  intro s ℓ K P A B
  let T := datedGapDaughters p S cut D n
  let z := Complex.I * (c.hbar : ℂ)
  obtain ⟨hsign,hmate,hrot⟩ :=
    datedGap_equivariance S c cut D n T (datedGapDaughters_wave p hF cut D n)
  have hP (a b : x.H.E) (ha : S.wave 1 a =ᵐ[volume] 0) : P a b = z * ⟪a,T b⟫_ℂ := by
    have hz : K b a = 0 :=
      (integral_congr_ae (cartesianShellContact_zero_single c R D.rho ℓ s (S.wave 2 b) ha)).trans
        (integral_zero _ _)
    dsimp only [P]
    rw [hz, star_zero, add_zero]
    exact datedGapDaughters_matrix p hF cut D n R hR hStage a b
  have hA (a b : x.H.E) (ha : S.wave 1 a =ᵐ[volume] 0) : A a b = z * ⟪a,T b⟫_ℂ := by
    have hPoint (g : Rotation) :
        P ((wickVertexDyadic_physicalRotation S g).symm a)
          ((wickVertexDyadic_physicalRotation S g).symm b) = z * ⟪a,T b⟫_ℂ := by
      simp only [wickVertexDyadic_physicalRotation_symm]
      rw [hP _ _ (rotation_no_single S _ ha), hrot, LinearIsometryEquiv.inner_map_map]
    simpa only [A, integral_const, probReal_univ, one_smul] using
      integral_congr_ae (ae_of_all rotationHaar hPoint)
  have hB (a b : x.H.E) (ha : S.wave 1 a =ᵐ[volume] 0) : B a b = z * ⟪a,T b⟫_ℂ := by
    dsimp only [B]
    rw [hA _ _ ha, hA _ _ (sign_no_single S ha), hsign, S.sign.inner_map_map]
    ring
  rw [hB _ _ hu, hB _ _ (mate_no_single S hu), hmate, S.anti, inner_smul_right]
  change (z * ⟪u,T v⟫_ℂ - conj (z * conj ⟪u,T v⟫_ℂ))/2 = z * ⟪u,T v⟫_ℂ
  simp only [z, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

end QG.Scalar.Scattering
