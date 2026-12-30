import QG.Scalar.Scattering.Collision.Angular.SubleadingConversionJet
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornTransport
import QG.Scalar.Scattering.Trees.Vertices.Bracket

/-! The subleading scalar-to-tensor Born entry on the physical rest spheres. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding

open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private planeCosine planeSine planeDirection planeCircle axis_inner born_axis_norm incomingOrthonormal
  rotate_spin BornSlots bornSlotsEquiv rotateMomenta rotation_orthonormal
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornTransport

/-- The mass-normalized scalar-to-tensor Born entry with its two-body factor. -/
def subleadingTensorBorn (c : Constants) (l a : Angle) (i j : Hel) : ℂ :=
  (c.mass ^ 2 : ℝ) •
    (treeEntry c (opposite 1 a.val) (opposite 1 l.val) (fun _ => sc) ![.inl i, .inl j] / 2)

private def tensorBornModes (u v : Mode) : BornSlots → Mode := ![u, v, scalarMode, scalarMode]

private theorem tensorBornModes_update_left (u v m : Mode) :
    Function.update (tensorBornModes u v) 0 m = tensorBornModes m v := by
  funext a
  fin_cases a <;> simp [tensorBornModes, Function.update]

private theorem tensorBornModes_update_right (u v m : Mode) :
    Function.update (tensorBornModes u v) 1 m = tensorBornModes u m := by
  funext a
  fin_cases a <;> simp [tensorBornModes, Function.update]

private theorem tensorBornModes_expand (c : Constants) (k : BornSlots → Four)
    (u₁ u₂ v₁ v₂ : Mode) (s₁ s₂ t₁ t₂ : ℝ) :
    tree c k (tensorBornModes (s₁ • u₁ + s₂ • u₂) (t₁ • v₁ + t₂ • v₂)) =
      (s₁ * t₁) • tree c k (tensorBornModes u₁ v₁) +
      (s₁ * t₂) • tree c k (tensorBornModes u₁ v₂) +
      ((s₂ * t₁) • tree c k (tensorBornModes u₂ v₁) +
        (s₂ * t₂) • tree c k (tensorBornModes u₂ v₂)) := by
  obtain ⟨L, hL⟩ := tree_multilinear c k
  have hleft (v : Mode) : L (tensorBornModes (s₁ • u₁ + s₂ • u₂) v) =
      s₁ • L (tensorBornModes u₁ v) + s₂ • L (tensorBornModes u₂ v) := by
    let f := L.toLinearMap (tensorBornModes 0 v) (0 : BornSlots)
    simpa only [f, MultilinearMap.toLinearMap_apply, tensorBornModes_update_left] using
      (show f (s₁ • u₁ + s₂ • u₂) = s₁ • f u₁ + s₂ • f u₂ by simp)
  have hright (u : Mode) : L (tensorBornModes u (t₁ • v₁ + t₂ • v₂)) =
      t₁ • L (tensorBornModes u v₁) + t₂ • L (tensorBornModes u v₂) := by
    let f := L.toLinearMap (tensorBornModes u 0) (1 : BornSlots)
    simpa only [f, MultilinearMap.toLinearMap_apply, tensorBornModes_update_right] using
      (show f (t₁ • v₁ + t₂ • v₂) = t₁ • f v₁ + t₂ • f v₂ by simp)
  simp only [hL, hleft, hright, smul_add, smul_smul]

private theorem tensorBorn_physical_modes (l a : Angle) (x y : Space3)
    (h : Orthonormal ℝ ![x, y, l.val]) (i j : Hel) :
    (Sum.elim (fun k => basisMode (opposite 1 l.val k) (![.inl i, .inl j] k))
      (fun k => basisMode (opposite 1 a.val k) sc)) ∘ bornSlotsEquiv =
        tensorBornModes
          (mixedRestSpinMatrix true x y i.1 i.2 • mixedRestSpinMode true x y +
            mixedRestSpinMatrix false x y i.1 i.2 • mixedRestSpinMode false x y)
          (mixedRestSpinMatrix true x y j.1 j.2 • mixedRestSpinMode true x y +
            mixedRestSpinMatrix false x y j.1 j.2 • mixedRestSpinMode false x y) := by
  funext k
  fin_cases k
  · exact mixedRestBorn_screen_decompose x y l.val h (1 / 2) (by norm_num) i.1 i.2
  · exact mixedRestBorn_screen_decompose x y l.val h (-1 / 2) (by norm_num) j.1 j.2
  · rfl
  · rfl

private theorem tensorBorn_rotated_coefficient (c : Constants) (r : ℝ) (hr : 0 < r)
    (R : VacancyRotation) (p q : Bool) :
    tree c (fun k => (spatialRotationLorentz R).L
        (((2 * MixedRestBornJet.diameter r)⁻¹ • MixedRestBornJet.momenta r) k))
      (tensorBornModes (mixedRestSpinMode p (R.val (axis 0)) (R.val (axis 1)))
        (mixedRestSpinMode q (R.val (axis 0)) (R.val (axis 1)))) =
      ((c.vertex ^ 2 * (r ^ 2 / MixedRestBornJet.diameter r ^ 2) *
        MixedRestBornJet.sign p q / 4 : ℝ) : ℂ) := by
  have hm : (fun k => lorentzMode (spatialRotationLorentz R)
      (SubleadingConversionJet.normalizedMode p q k)) =
      tensorBornModes (mixedRestSpinMode p (R.val (axis 0)) (R.val (axis 1)))
        (mixedRestSpinMode q (R.val (axis 0)) (R.val (axis 1))) := by
    rw [SubleadingConversionJet.normalizedMode_eq]
    funext k
    fin_cases k
    · exact rotate_spin R p _ _
    · exact rotate_spin R q _ _
    · simp [tensorBornModes, lorentzMode, scalarMode]
    · simp [tensorBornModes, lorentzMode, scalarMode]
  simpa only [hm] using (tree_lorentz (spatialRotationLorentz R) c _
    (SubleadingConversionJet.normalizedMode p q)).trans
      (SubleadingConversionJet.common_plane_coefficient c hr p q)

/-- A common screen frame for the tensor pair gives the signed two-polarization
formula at every noncollinear configuration. -/
theorem subleadingTensorBorn_common_plane (c : Constants) (l a : Angle)
    (hlo : -1 < ⟪a.val, l.val⟫_ℝ) (hhi : ⟪a.val, l.val⟫_ℝ < 1) :
    let z := ⟪a.val, l.val⟫_ℝ
    ∃ x y : Space3, Orthonormal ℝ ![x, y, l.val] ∧
      a.val = Real.sqrt (1 - z ^ 2) • x + z • l.val ∧
      ∀ i j : Hel,
        subleadingTensorBorn c l a i j =
          Complex.ofReal (Real.pi * (1 - z ^ 2) *
            (mixedRestSpinMatrix true x y i.1 i.2 * mixedRestSpinMatrix true x y j.1 j.2 -
              mixedRestSpinMatrix false x y i.1 i.2 * mixedRestSpinMatrix false x y j.1 j.2)) := by
  let z := ⟪a.val, l.val⟫_ℝ
  have hlo' : -1 < ⟪l.val, a.val⟫_ℝ := by rwa [real_inner_comm]
  have hhi' : ⟪l.val, a.val⟫_ℝ < 1 := by rwa [real_inner_comm]
  obtain ⟨r, F, hr, hL, hA⟩ := mixedRestBorn_exists_common_plane l a hlo' hhi'
  change F.rotation.val (planeDirection r) = a.val at hA
  let R := F.rotation
  let x := R.val (axis 0)
  let y := R.val (axis 1)
  have horth : Orthonormal ℝ ![x, y, l.val] := by
    rw [← hL]
    exact rotation_orthonormal R _ _ _ incomingOrthonormal
  have hcos : z = planeCosine r := by
    change ⟪a.val, l.val⟫_ℝ = _
    rw [← hA, ← hL, R.val.inner_map_map]
    simp [planeDirection, inner_add_left, real_inner_smul_left, axis_inner, born_axis_norm]
  have hSpos : 0 < planeSine r := by
    unfold planeSine MixedRestBornJet.diameter
    positivity
  have hSsq : planeSine r ^ 2 = 1 - z ^ 2 := by
    rw [hcos]
    linarith [planeCircle r]
  have hsin : Real.sqrt (1 - z ^ 2) = planeSine r := by
    rw [← hSsq, Real.sqrt_sq hSpos.le]
  have hratio : r ^ 2 / MixedRestBornJet.diameter r ^ 2 = (1 - z ^ 2) / 4 := by
    rw [← hSsq, planeSine, div_pow, mul_pow]
    norm_num
    ring
  refine ⟨x, y, horth, ?_, fun i j => ?_⟩
  · change a.val = Real.sqrt (1 - z ^ 2) • x + z • l.val
    rw [hsin, hcos, ← hA]
    simp only [planeDirection, map_add, map_smul, hL, x, R]
  have hentry :
      treeEntry c (opposite 1 l.val) (opposite 1 a.val) ![.inl i, .inl j] (fun _ => sc) =
        ((c.vertex ^ 2 * (r ^ 2 / MixedRestBornJet.diameter r ^ 2) / 4 *
          (mixedRestSpinMatrix true x y i.1 i.2 * mixedRestSpinMatrix true x y j.1 j.2 -
            mixedRestSpinMatrix false x y i.1 i.2 * mixedRestSpinMatrix false x y j.1 j.2) : ℝ) : ℂ) := by
    unfold treeEntry
    rw [tree_relabel bornSlotsEquiv, rotateMomenta l a r R hL hA,
      tensorBorn_physical_modes l a x y horth, tensorBornModes_expand]
    have hspin (p q : Bool) :
        tree c (fun k => (spatialRotationLorentz R).L
            (((2 * MixedRestBornJet.diameter r)⁻¹ • MixedRestBornJet.momenta r) k))
          (tensorBornModes (mixedRestSpinMode p x y) (mixedRestSpinMode q x y)) =
          ((c.vertex ^ 2 * (r ^ 2 / MixedRestBornJet.diameter r ^ 2) *
            MixedRestBornJet.sign p q / 4 : ℝ) : ℂ) :=
      tensorBorn_rotated_coefficient c r hr R p q
    simp only [hspin, MixedRestBornJet.sign, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1
    ring
  have hnormal : c.mass ^ 2 * (c.vertex ^ 2 / 4) = 8 * Real.pi := by
    rw [Constants.mass, Constants.vertex,
      Real.sq_sqrt (div_nonneg c.quantum.le c.gravity.le),
      Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) c.gravity.le) c.quantum.le)]
    field_simp [c.gravity.ne', c.quantum.ne']
    ring
  unfold subleadingTensorBorn
  rw [treeEntry_adjoint, hentry, Complex.conj_ofReal, hratio]
  simp only [Complex.real_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  rw [show c.vertex ^ 2 * ((1 - z ^ 2) / 4) / 4 =
    (c.vertex ^ 2 / 4) * ((1 - z ^ 2) / 4) by ring]
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, hnormal]
  ring

end QG.Scalar.Scattering
