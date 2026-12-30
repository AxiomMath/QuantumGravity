import QG.Scalar.BlackHoles.Records.Outgoing.FieldGram
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Positive resonance fitting on a band with a strict lower slack.
The correction is the zero extension of the prescribed difference via
the compressed slack inverse. -/

noncomputable section
open scoped InnerProductSpace ComplexOrder

namespace QG.Scalar.Records
open ScalarModel

variable {K H : Hilbert}

/-- The positive pin proposed for the specified grid defect (T) on
a physical isometric housing (V). -/
def calibratedPin (V : Iso K H) (T : Between K H) : Op H :=
  let A := V.toContinuousLinearMap.adjoint.comp T
  T.comp ((cfc (fun x : ℝ => x⁻¹) A).comp T.adjoint)

private theorem pin_inverse_mul (A : Op K) {μ : ℝ} (hμ : 0 < μ)
    (hA : IsSelfAdjoint A) (hgap : algebraMap ℝ (Op K) μ ≤ A) :
    let D := cfc (fun x : ℝ => x⁻¹) A
    0 ≤ D ∧ ‖D‖ ≤ μ⁻¹ ∧ D * A = 1 := by
  have hs : ∀ x ∈ spectrum ℝ A, μ ≤ x :=
    (algebraMap_le_iff_le_spectrum hA).mp hgap
  have hno : ∀ x ∈ spectrum ℝ A, x ≠ 0 := fun x hx => (hμ.trans_le (hs x hx)).ne'
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ A) :=
    continuousOn_id.inv₀ hno
  intro D
  refine ⟨(cfc_nonneg_iff _ A hc hA).mpr ?_, norm_cfc_le (inv_nonneg.mpr hμ.le) ?_, ?_⟩
  · exact fun x hx => inv_nonneg.mpr (hμ.le.trans (hs x hx))
  · intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hμ.le.trans (hs x hx)))]
    exact inv_anti₀ hμ (hs x hx)
  · change cfc (fun x : ℝ => x⁻¹) A * A = 1
    calc
      cfc (fun x : ℝ => x⁻¹) A * A = cfc (fun x : ℝ => x⁻¹) A * cfc (id : ℝ → ℝ) A :=
        congrArg (fun B : Op K => cfc (fun x : ℝ => x⁻¹) A * B) (cfc_id ℝ A hA).symm
      _ = cfc ((fun x : ℝ => x⁻¹) * id) A := (cfc_mul _ _ _ hc continuousOn_id).symm
      _ = cfc (fun _ : ℝ => 1) A := by
        apply cfc_congr
        intro x hx
        exact inv_mul_cancel₀ (hno x hx)
      _ = 1 := cfc_const_one (R := ℝ) A

/-- The correction on one band is positive, acts exactly by the requested
defect on the entire input Hilbert space, and has norm at most the squared
defect norm divided by the slack. It vanishes on any vector orthogonal
to the defect range. -/
theorem calibratedPin_spec (V : Iso K H) (T : Between K H) {μ : ℝ} (hμ : 0 < μ)
    (hA : IsSelfAdjoint (V.toContinuousLinearMap.adjoint.comp T))
    (hgap : algebraMap ℝ (Op K) μ ≤ V.toContinuousLinearMap.adjoint.comp T) :
    0 ≤ calibratedPin V T ∧
      (calibratedPin V T).comp V.toContinuousLinearMap = T ∧
      ‖calibratedPin V T‖ ≤ ‖T‖ ^ 2 / μ ∧
      ∀ v, (∀ u, ⟪T u, v⟫_ℂ = 0) → calibratedPin V T v = 0 := by
  let A := V.toContinuousLinearMap.adjoint.comp T
  let D := cfc (fun x : ℝ => x⁻¹) A
  obtain ⟨hp, hn, hinv⟩ := pin_inverse_mul A hμ hA hgap
  have hadj : T.adjoint.comp V.toContinuousLinearMap = A := by
    calc
      T.adjoint.comp V.toContinuousLinearMap = A.adjoint := by
        dsimp only [A]
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      _ = A := hA.adjoint_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    change (T.comp (D.comp T.adjoint)).IsPositive
    have hh := (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).adjoint_conj T.adjoint
    rwa [ContinuousLinearMap.adjoint_adjoint] at hh
  · ext u
    change T (D (T.adjoint (V u))) = T u
    have hv : T.adjoint (V u) = A u := DFunLike.congr_fun hadj u
    rw [hv]
    exact congrArg T (DFunLike.congr_fun hinv u)
  · change ‖T.comp (D.comp T.adjoint)‖ ≤ ‖T‖ ^ 2 / μ
    calc
      _ ≤ ‖T‖ * (‖D‖ * ‖T.adjoint‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖T‖ ^ 2 / μ := by
        rw [ContinuousLinearMap.adjoint.norm_map, div_eq_mul_inv, pow_two]
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn (norm_nonneg T)) (norm_nonneg T)
        exact hh.trans_eq (by ring)
  · intro v hv
    have hzero : T.adjoint v = 0 := by
      apply ext_inner_left ℂ
      intro u
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right, hv]
    change T (D (T.adjoint v)) = 0
    rw [hzero, map_zero, map_zero]

/-- On a physical housing band the pinned energy agrees with the target
grid if the bare graph gives the compressed map used in the defect. -/
theorem calibratedPin_graph (V : Iso K H) (S : Spectrum H)
    (grid : Op K) (bare : Between K H) {μ : ℝ} (hμ : 0 < μ)
    (hbare : ∀ u, Graph S.operator (V u) (bare u))
    (hA : IsSelfAdjoint (V.toContinuousLinearMap.adjoint.comp
      (V.toContinuousLinearMap.comp grid - bare)))
    (hgap : algebraMap ℝ (Op K) μ ≤ V.toContinuousLinearMap.adjoint.comp
      (V.toContinuousLinearMap.comp grid - bare)) :
    ∀ u, Graph S.operator (V u)
      (V (grid u) - calibratedPin V (V.toContinuousLinearMap.comp grid - bare) (V u)) := by
  let T := V.toContinuousLinearMap.comp grid - bare
  have hT := (calibratedPin_spec V T hμ hA hgap).2.1
  intro u
  have he : calibratedPin V T (V u) = T u := DFunLike.congr_fun hT u
  change Graph S.operator (V u) (V (grid u) - calibratedPin V T (V u))
  rw [he]
  change Graph S.operator (V u) (V (grid u) - (V (grid u) - bare u))
  rw [sub_sub_cancel]
  exact hbare u

section PriceBands

variable {ι : Type*} [Fintype ι] {K : ι → Hilbert}

omit [Fintype ι] in
private theorem pin_range (V : Iso (K i) H) (T : Between (K i) H) {Q : Op H}
    (hT : Q.comp T = T) : Q * calibratedPin V T = calibratedPin V T := by
  unfold calibratedPin
  change Q.comp (T.comp _) = _
  rw [← ContinuousLinearMap.comp_assoc, hT]

private theorem pin_bound_in_band {A Q : Op H} (hA : 0 ≤ A) (hQ : IsStarProjection Q)
    (hleft : Q * A = A) {b : ℝ} (hb : 0 ≤ b) (hnorm : ‖A‖ ≤ b) :
    A ≤ b • Q := by
  have hright : A * Q = A := by
    have h := congrArg star hleft
    rw [star_mul, hQ.isSelfAdjoint.star_eq, (IsSelfAdjoint.of_nonneg hA).star_eq] at h
    exact h
  have hle := (CStarAlgebra.norm_le_iff_le_algebraMap A hb hA).mp hnorm
  have hs := star_left_conjugate_nonneg (sub_nonneg.mpr hle) Q
  rw [hQ.isSelfAdjoint.star_eq, mul_sub, sub_mul, hleft, hright,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
    hQ.isIdempotentElem.eq] at hs
  exact sub_nonneg.mp hs

omit [Fintype ι] in
private theorem mutually_orthogonal_projections_sum (Q : ι → Op H)
    (hQ : ∀ i, IsStarProjection (Q i)) (hdisj : Pairwise fun i j => Q i * Q j = 0)
    (s : Finset ι) : IsStarProjection (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (hQ i).add ih
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => hdisj (fun h => hi (h ▸ hj))

/-- The sum over disjoint physical price bands retains the largest
single-band bound. It corrects every prescribed band simultaneously
and vanishes on inputs outside all the band supports. -/
theorem calibratedPin_sum_spec (V : ∀ i, Iso (K i) H) (T : ∀ i, Between (K i) H)
    (Q : ι → Op H) (hQ : ∀ i, IsStarProjection (Q i))
    (hdisj : Pairwise fun i j => Q i * Q j = 0)
    (hV : ∀ i, (Q i).comp (V i).toContinuousLinearMap = (V i).toContinuousLinearMap)
    (hT : ∀ i, (Q i).comp (T i) = T i) {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i)
    (hA : ∀ i, IsSelfAdjoint ((V i).toContinuousLinearMap.adjoint.comp (T i)))
    (hgap : ∀ i, algebraMap ℝ (Op (K i)) (μ i) ≤
      (V i).toContinuousLinearMap.adjoint.comp (T i))
    {b : ℝ} (hb : 0 ≤ b) (hbudget : ∀ i, ‖T i‖ ^ 2 / μ i ≤ b) :
    let A := ∑ i, calibratedPin (V i) (T i)
    0 ≤ A ∧ ‖A‖ ≤ b ∧ (∀ i u, A (V i u) = T i u) ∧
      ∀ v, (∀ i, Q i v = 0) → A v = 0 := by
  classical
  let A₀ i := calibratedPin (V i) (T i)
  have h₀ i := calibratedPin_spec (V i) (T i) (hμ i) (hA i) (hgap i)
  have hpos : 0 ≤ ∑ i, A₀ i := Finset.sum_nonneg fun i _ => (h₀ i).1
  have hsub i : A₀ i ≤ b • Q i :=
    pin_bound_in_band (h₀ i).1 (hQ i) (pin_range _ _ (hT i)) hb
      ((h₀ i).2.2.1.trans (hbudget i))
  have hnorm : ‖∑ i, A₀ i‖ ≤ b := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hb hpos).mpr
    calc
      ∑ i, A₀ i ≤ ∑ i, b • Q i := Finset.sum_le_sum fun i _ => hsub i
      _ = b • (∑ i, Q i) := Finset.smul_sum.symm
      _ ≤ algebraMap ℝ (Op H) b := by
        rw [Algebra.algebraMap_eq_smul_one]
        have h : (∑ i, Q i) ≤ 1 :=
          (mutually_orthogonal_projections_sum Q hQ hdisj Finset.univ).le_one
        change (b : ℂ) • (∑ i, Q i) ≤ (b : ℂ) • (1 : Op H)
        exact smul_le_smul_of_nonneg_left h (by exact_mod_cast hb)
  have hvanish (i : ι) (v : H.E) (hz : Q i v = 0) : A₀ i v = 0 := by
    apply (h₀ i).2.2.2
    intro u
    have he := ContinuousLinearMap.adjoint_inner_right (Q i) (T i u) v
    have htu : Q i (T i u) = T i u := DFunLike.congr_fun (hT i) u
    rw [(hQ i).isSelfAdjoint.adjoint_eq, hz, inner_zero_right, htu] at he
    exact he.symm
  intro A
  refine ⟨hpos, hnorm, ?_, ?_⟩
  · intro i u
    change (∑ j, A₀ j) (V i u) = _
    rw [sum_apply, Finset.sum_eq_single i]
    · exact DFunLike.congr_fun (h₀ i).2.1 u
    · intro j _ hj
      apply hvanish
      have hv : Q i (V i u) = V i u := DFunLike.congr_fun (hV i) u
      rw [← hv]
      exact DFunLike.congr_fun (hdisj hj) (V i u)
    · simp
  · intro v hv
    change (∑ i, A₀ i) v = _
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => hvanish i v (hv i)

end PriceBands

end QG.Scalar.Records
