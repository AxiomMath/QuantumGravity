import QG.Scalar.Scattering.Trees.Vertices.JetTreeTable
import QG.Scalar.Scattering.Trees.Vertices.TreeCoupling
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion
import QG.Scalar.Scattering.PhaseSpace.Fractions
import QG.Scalar.Scattering.Trees.Recoil.RecoilRational

/-! Relate a polynomial calculation of the mixed tree in common-plane
coordinates to the canonical jet and physical rest normalization. -/

namespace QG.Scalar.Scattering.MixedRestBornJet
open ScalarModel
open scoped InnerProductSpace

abbrev Slots := Fin 4

def slots : List Slots := [0,1,2,3]
def diameter {K : Type} [CommRing K] (r : K) : K := 1 + r^2
def denominator {K : Type} [CommRing K] (r : K) : K := 4 * diameter r ^ 2 * r ^ 2

def momentum {K : Type} [CommRing K] (r : K) (a : Slots) (i : Index) : K :=
  let D := diameter r
  let s := 2 * r
  let b := 1 - r^2
  ![![-D, 0, 0, D], ![-D, 0, 0, -D], ![D, -s, 0, -b], ![D, s, 0, b]] a i

def weight {K : Type} [CommRing K] (r : K) (A : Finset Slots) : K :=
  if A = {0,1} ∨ A = {2,3} then -r^2 else
  if A = {0,2} ∨ A = {1,3} then diameter r else
  if A = {0,3} ∨ A = {1,2} then diameter r * r^2 else 0

/-- The outgoing cross tensor has the crossed screen orientation. -/
def rawMode {K : Type} [CommRing K] (r : K) (p q : Bool) (a : Slots) : JetMode K :=
  let D := diameter r
  let y : Index → K := ![0,0,1,0]
  let x : Index → K := ![0,1,0,0]
  let X : Index → K := ![0,1-r^2,0,-2*r]
  if a = 0 ∨ a = 2 then (0, 1) else
    (Matrix.of fun i j => if a = 1 then
        if p then x i * x j - y i * y j else x i * y j + y i * x j
      else
        if q then X i * X j - D^2 * y i * y j else -D * (X i * y j + y i * X j), 0)

def value {K : Type} [CommRing K] (r half : K) (p q : Bool) : K :=
  jetClearedTreeOn slots (denominator r) 1 2 half (-1)
    (fun A i => ∑ a ∈ A, momentum r a i) (weight r) (fun a => denominator r • rawMode r p q a)

def sign {K : Type} [CommRing K] (p q : Bool) : K :=
  if p = q then (if p then 1 else -1) else 0

def target {K : Type} [CommRing K] (r : K) (p q : Bool) : K :=
  denominator r ^ 7 * (8 * diameter r ^ 6) * sign p q


theorem slots_toFinset : slots.toFinset = Finset.univ := by decide

noncomputable section

def momenta (r : ℝ) : Slots → Four :=
  let D := diameter r
  let U := D • axis 2
  let V := (2 * r) • axis 0 + (1 - r ^ 2) • axis 2
  ![(D, U), (D, -U), (-D, -V), (-D, V)]

private theorem diameter_pos (r : ℝ) : 0 < diameter r := by
  unfold diameter
  positivity

private theorem denominator_pos {r : ℝ} (hr : 0 < r) : 0 < denominator r := by
  unfold denominator
  positivity [diameter_pos r]

open private inner_space3 axis_apply from QG.Scalar.Scattering.Trees.Recoil.RecoilRational

private theorem lowered_momenta (r : ℝ) (a : Slots) (i : Index) :
    minkowski (momenta r a) (unit4 i) = momentum r a i := by
  fin_cases a <;> fin_cases i <;>
    norm_num [momenta, show unit4 0 = (1, (0 : Space3)) from rfl,
      show unit4 1 = (0, axis 0) from rfl, show unit4 2 = (0, axis 1) from rfl,
      show unit4 3 = (0, axis 2) from rfl, minkowski, inner_space3, momentum, diameter, axis_apply,
      PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem internal_denominator {r : ℝ} (hr : 0 < r)
    (A : Finset Slots) (hA : A ∈ internal Slots) :
    weight r A = denominator r * (squareMass (momenta r) A)⁻¹ := by
  have hcard : A.card = 2 := by
    have h := (Finset.mem_filter.mp hA).2
    change 2 ≤ A.card ∧ A.card + 2 ≤ 4 at h
    omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hprod : squareMass (momenta r) {a,b} * weight r {a,b} = denominator r := by
    fin_cases a <;> fin_cases b <;> first
    | contradiction
    | (simp (disch := decide) only [squareMass, weight, Finset.sum_pair, ite_eq_left, ite_eq_right]
       simp only [minkowski, inner_space3]
       norm_num [momenta, denominator, diameter, axis_apply,
         Prod.fst_add, Prod.snd_add, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
         smul_eq_mul]; ring)
  have hn : squareMass (momenta r) {a,b} ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact (denominator_pos hr).ne' hprod.symm
  rw [← hprod]
  field_simp

/-- The cleared table evaluator includes eight powers of the denominator.
The momenta and unnormalized spin arrays use the same incoming/outgoing
order as the canonical scalar–tensor tree. -/
theorem value_eq_tree {r : ℝ} (hr : 0 < r) (p q : Bool) :
    ((value r (1/2) p q : ℝ) : ℂ) =
      denominator r ^ 8 • tree unitVertexConstants (momenta r)
        (fun a => jetModeMap Complex.ofRealHom (rawMode r p q a)) := by
  have hd : (fun (A : Finset Slots) i => ∑ a ∈ A, momentum r a i) =
      fun A i => minkowski (∑ a ∈ A, momenta r a) (unit4 i) := by
    funext A i
    rw [minkowski_sum_left]
    simp only [lowered_momenta]
  have hclear := jetClearedTree_eq (denominator r) 1 2 (1/2) (-1)
    (fun A i => minkowski (∑ a ∈ A, momenta r a) (unit4 i)) (weight r)
    (fun A => (squareMass (momenta r) A)⁻¹) (rawMode r p q) (internal_denominator hr)
  rw [value, jetClearedTreeOn_eq _ slots_toFinset, hd, hclear,
    tree_eq_realJetTree, Complex.real_smul, ← Complex.ofReal_mul]
  simp only [unitVertexConstants_vertex, one_pow, div_one, ← one_div, Slots, Fintype.card_fin]
  norm_num [← pow_mul]

private def modeScale (r : ℝ) (a : Slots) : ℝ :=
  if a = 1 then Real.sqrt 2 else if a = 3 then diameter r ^ 2 * Real.sqrt 2 else 1

def normalizedMode (r : ℝ) (p q : Bool) (a : Slots) : Mode :=
  (modeScale r a)⁻¹ • jetModeMap Complex.ofRealHom (rawMode r p q a)

/-- A cleared polynomial identity yields the normalized common-plane
coefficient at unit invariant mass and the physical vertex coupling. -/
theorem unit_mass_coefficient_of_value (c : Constants) {r : ℝ} (hr : 0 < r)
    (p q : Bool) (h : value r (1/2) p q = target r p q) :
    tree c ((2 * diameter r)⁻¹ • momenta r) (normalizedMode r p q) =
      ((c.vertex ^ 2 * sign p q / (4 * r ^ 2) : ℝ) : ℂ) := by
  have hD := (diameter_pos r).ne'
  have hd := (denominator_pos hr).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hraw : tree unitVertexConstants (momenta r)
      (fun a => jetModeMap Complex.ofRealHom (rawMode r p q a)) =
        ((2 * diameter r ^ 4 * sign p q / r ^ 2 : ℝ) : ℂ) := by
    apply (smul_right_inj (pow_ne_zero 8 hd)).mp
    rw [← value_eq_tree hr, h, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    unfold target denominator
    field_simp
    ring
  obtain ⟨L, hL⟩ := tree_multilinear unitVertexConstants (momenta r)
  have hnorm : tree unitVertexConstants (momenta r) (normalizedMode r p q) =
      ((∏ a : Slots, (modeScale r a)⁻¹) : ℝ) • tree unitVertexConstants (momenta r)
        (fun a => jetModeMap Complex.ofRealHom (rawMode r p q a)) := by
    simp only [hL]
    unfold normalizedMode
    exact L.map_smul_univ _ _
  have hprod : (∏ a : Slots, (modeScale r a)⁻¹) = (2 * diameter r ^ 2)⁻¹ := by
    norm_num [Slots, Fin.prod_univ_succ, modeScale]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = (diameter r ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by
        rw [mul_inv]
        ring
      _ = _ := by rw [hsq]; norm_num
  rw [tree_unit_vertex _ _ _ (by simp [Slots]), tree_dilate_nonzero _ _
    (inv_ne_zero (mul_ne_zero (by norm_num) hD)), hnorm, hraw, hprod]
  simp only [Slots, Fintype.card_fin, show 4 - 2 = 2 by decide, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- The diagonal angular factor in the canonical relative cosine. -/
theorem coefficient_angular_factor {r : ℝ} (hr : 0 < r) :
    let b := (1 - r ^ 2) / diameter r
    (1 + b) / (1 - b) = (r ^ 2)⁻¹ := by
  dsimp only
  have hD := (diameter_pos r).ne'
  have hB : 1 - (1 - r ^ 2) / diameter r = 2 * r ^ 2 / diameter r := by
    field_simp
    unfold diameter
    ring
  rw [hB]
  field_simp [hr.ne']
  unfold diameter
  ring

end
end QG.Scalar.Scattering.MixedRestBornJet
