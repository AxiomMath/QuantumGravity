import QG.Scalar.Scattering.LateTime.Waves.LateWhiteJet
import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearPort
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative

/-! Polynomial Cartesian jets of the symmetrically polarized shear,
including the three screen projections and the white-frame turns. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests
open private screen_bound turn_norm from QG.Scalar.Scattering.Trees.Expansion.FastTreeShearPort

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℂ} {x : X} {B D : ℝ}

private theorem lateShear_const (x : X) (a : ℂ) (ha : ‖a‖ ≤ D) :
    LateLabJet (fun _ => a) x D :=
  ⟨contDiffAt_const,ha,by rw [fderiv_const_apply,norm_zero]; exact (norm_nonneg _).trans ha⟩

private theorem lateShear_add (hf : LateLabJet f x B) (hg : LateLabJet g x D) :
    LateLabJet (fun y => f y + g y) x (B+D) := by
  refine ⟨hf.1.add hg.1,(norm_add_le _ _).trans (add_le_add hf.2.1 hg.2.1),?_⟩
  rw [fderiv_fun_add (hf.1.differentiableAt one_ne_zero)
    (hg.1.differentiableAt one_ne_zero)]
  exact (norm_add_le _ _).trans (add_le_add hf.2.2 hg.2.2)

private theorem lateShear_conj (hf : LateLabJet f x B) :
    LateLabJet (fun y => conj (f y)) x B := by
  have hc : LateMotion (fun z : ℂ => conj z) (f x) 1 := by
    refine (LateMotion.linear (Complex.conjCLE : ℂ →L[ℝ] ℂ) _).mono ?_
    exact opNorm_le_bound _ zero_le_one
      (fun z => (Complex.norm_conj z).le.trans_eq (one_mul _).symm)
  have h := (show LateMotion f x B from ⟨hf.1,hf.2.2⟩).comp hc
  exact ⟨h.1,(Complex.norm_conj _).le.trans hf.2.1,by simpa only [one_mul] using h.2⟩

private abbrev Pair := Space3 × Space3

private def lateShear_plane : Pair →L[ℝ] Shell 3 :=
  ContinuousLinearMap.pi ![fst ℝ Space3 Space3, snd ℝ Space3 Space3,
    -(fst ℝ Space3 Space3) - snd ℝ Space3 Space3]

private theorem lateShear_plane_eq :
    (lateShear_plane : Pair → Shell 3) = planeTriple := by
  funext p j
  fin_cases j <;> rfl

private theorem lateShear_white (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p : Pair,
    (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) → ∀ s,
      LateLabJet (fastTreeWhite c s) p (C / δ^3) := by
  obtain ⟨A,hA,hA'⟩ := late_white_jet c
  let M := max 1 ‖lateShear_plane‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_le_one.trans hM
  refine ⟨32*A*M, by positivity, ?_⟩
  intro δ hδ p hp s
  have hp' (i : Fin 3) : ‖(-planeTriple p) i‖ ∈ Icc δ 2 := by
    rw [Pi.neg_apply,norm_neg]
    exact hp i
  have hL : LateMotion planeTriple p M := by
    rw [← lateShear_plane_eq]
    exact (LateMotion.linear _ _).mono (le_max_right _ _)
  have hN : LateMotion (fun z => -planeTriple z) p M := by
    rw [← lateShear_plane_eq]
    exact (LateMotion.linear (-lateShear_plane) _).mono
      ((norm_neg _).le.trans (le_max_right _ _))
  have h₁ := LateLabJet.comp hL (hA' δ hδ _ hp s) hM
  have h₂ := LateLabJet.comp hN (hA' δ hδ _ hp' s) hM
  have hsum := lateShear_add (lateShear_conj h₁) h₂
  have half := lateShear_const p (2 : ℂ)⁻¹ (D := 1) (by norm_num)
  have hturn (a : Component) := lateShear_const p (fastTreeTurn a) (turn_norm a).le
  have h := ((((hsum.mul half).mul (lateShear_conj (hturn (s 0)))).mul
    (lateShear_conj (hturn (s 1)))).mul (hturn (s 2)))
  unfold fastTreeWhite
  simp only [div_eq_mul_inv (G := ℂ)]
  exact h.mono (by exact le_of_eq (by ring))

private theorem lateShear_screen :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (p : Pair) (L : Pair →L[ℝ] Space3),
    ‖L‖ ≤ 2 → δ ≤ ‖L p‖ → ∀ x y,
    LateLabJet (fun q => screenCoordinate x (L q) y) p (C/δ) := by
  obtain ⟨A,hA,hA'⟩ := Geometry.radialMeshScreen_weighted_fderiv_bound
  refine ⟨(2+A)*2,by positivity,?_⟩
  intro δ hδ p L hL hp x y
  have hNe := norm_pos_iff.mp (hδ.1.trans_le hp)
  have h : LateLabJet (fun k => screenCoordinate x k y) (L p) ((2+A)/δ) := by
    refine ⟨(contDiffAt_screenCoordinate x y hNe).of_le (by simp),
      (screen_bound x _ y).trans ((le_div_iff₀ hδ.1).mpr (by linarith [hδ.2])),?_⟩
    apply (le_div_iff₀ hδ.1).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      ((hA' x y _ hNe).trans (le_add_of_nonneg_left (by norm_num)))
  exact (LateLabJet.comp ((LateMotion.linear L p).mono hL) h (by norm_num)).mono
    (by exact le_of_eq (by ring))

/-- Both the value and first derivative cost six inverse powers of the
least leg at unit scale, for the full projected physical coefficient. -/
theorem late_shear_jet (c : Constants) : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    ∀ p : Space3 × Space3, (∀ i, ‖planeTriple p i‖ ∈ Icc δ 2) →
    ∀ x y d, LateLabJet (fastTreeShear c x y d) p (C / δ^6) := by
  obtain ⟨A,hA,hW⟩ := lateShear_white c
  obtain ⟨B,hB,hS⟩ := lateShear_screen
  let Z : ℂ := 6 / ((c.hbar : ℂ) * Real.sqrt 2)
  let N : ℝ := Fintype.card (Spins 3)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨16*‖Z‖*N*A*B^3, by positivity, ?_⟩
  intro δ hδ p hp x y d
  let L := fst ℝ Space3 Space3
  let R := snd ℝ Space3 Space3
  have hL : ‖L‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun q =>
    (norm_fst_le q).trans_eq (one_mul _).symm
  have hR : ‖R‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun q =>
    (norm_snd_le q).trans_eq (one_mul _).symm
  have hP : δ ≤ ‖(L+R) p‖ := by
    change δ ≤ ‖p.1+p.2‖
    rw [← norm_neg,neg_add]
    exact (hp 2).1
  have h₁ := hS δ hδ p L (by linarith) (hp 0).1 x
  have h₂ := hS δ hδ p R (by linarith) (hp 1).1 y
  have h₃ := hS δ hδ p (L+R) ((norm_add_le _ _).trans (by linarith)) hP d
  let F (s : Spins 3) (q : Pair) := fastTreeWhite c s q *
    screenCoordinate x q.1 (s 0) * screenCoordinate y q.2 (s 1) *
    screenCoordinate d (q.1+q.2) (s 2)
  have hF (s : Spins 3) : LateLabJet (F s) p
      (2*(2*(2*(A / δ^3)*(B/δ))*(B/δ))*(B/δ)) :=
    (((hW δ hδ p hp s).mul (h₁ (s 0))).mul (h₂ (s 1))).mul (h₃ (s 2))
  exact ((lateShear_const p Z le_rfl).mul (LateLabJet.sum hF)).mono
    (le_of_eq (by dsimp only [N]; ring))

end QG.Scalar.Scattering
