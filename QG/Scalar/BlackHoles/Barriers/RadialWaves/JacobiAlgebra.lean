import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalQuadratic
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiData

/-! Pointwise matrix identities for the vacuum-chart Jacobi coefficients. -/

noncomputable section

open QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open QG.Canonical.BH.Late (lowerPotential product)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

private theorem jacobi_sandwich_symm {G A : Block2} (hG : G.IsSymm) (hA : A.IsSymm) :
    (G * A * G).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hG.eq, hA.eq, Matrix.mul_assoc]

private theorem jacobi_contraction_sandwich {G : Block2} (hG : G.IsSymm) (A V : Block2) :
    contraction (G*A*G) V = contraction A (G*V*G) := by
  simp only [contraction, Matrix.mul_apply, Fin.sum_univ_two, hG.apply 0 1]
  ring

private theorem jacobi_lowerPotential_symm {g : Base} (i : ModeIndex) (h : Radial)
    (p : Plane) (hg : (g p).IsSymm) : (lowerPotential g i h p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro j l
  simp only [lowerPotential, Matrix.of_apply, hg.apply j l]
  ring

/-- The metric coefficient is symmetric in both collar and exterior coordinates. -/
theorem jacobiMetric_symm_at {g : Base} {p : Plane} (hg : (g p).IsSymm)
    (i : ModeIndex) (h : Radial) : (jacobiMetric g i h p).IsSymm := by
  unfold jacobiMetric
  rw [Matrix.IsSymm, Matrix.transpose_neg]
  congr 1
  apply (jacobi_sandwich_symm hg.inv ?_).eq
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    (jacobi_lowerPotential_symm i h p hg).eq, hg.eq]

theorem jacobiMetric_symm {b : ℝ → ℝ} (i : ModeIndex) (h : Radial) (p : Plane) :
    (jacobiMetric (vacMetric 1 b) i h p).IsSymm := jacobiMetric_symm_at (vacMetric_symm p) i h

/-- Contracting the metric coefficient with a symmetric variation expresses
it in terms of the inverse-metric and volume variations. -/
theorem jacobiMetric_contraction_at {g : Base} {p : Plane}
    (hg : (g p).IsSymm) (hUnit : IsUnit (g p).det)
    (i : ModeIndex) (h : Radial) (V : Block2) (hs : V.IsSymm) :
    let G := (g p)⁻¹
    let M := G*V*G
    let T := contraction G V / 2
    contraction (jacobiMetric g i h p) V =
      -h p * potentialSlope g i p * M 1 1 -
      scalarWeight i h p * laplace g Prod.snd p * T -
      ∑ j, part j (scalarWeight i h) p * (T * raised g Prod.snd p j - M j 1) := by
  let G := (g p)⁻¹
  let M := G*V*G
  let T := contraction G V / 2
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd p
  let U := eTerm i.type i.degree (F₂ g Prod.snd p) / p.2^2
  let A := lowerPotential g i h p + (E * h p / 2) • g p
  let H := scalarWeight i h
  let L := laplace g Prod.snd p
  let R := raised g Prod.snd p
  let P := potentialSlope g i p
  let D := (∑ j, part j H p * R j) + H p * L
  have hG : G.IsSymm := hg.inv
  have hM : M.IsSymm := jacobi_sandwich_symm hG hs
  have hInv : G * g p = 1 := Matrix.nonsing_inv_mul _ hUnit
  have hContract : contraction (g p) M = contraction G V := by
    rw [← jacobi_contraction_sandwich hG]
    simp [hInv]
  have hEP : E*h p - U*h p = H p * L := by
    simp only [E, U, H, L, potential, scalarWeight, one_mul]
    split <;> ring
  have hEntry (j l : Idx) :
      A j l = g p j l * D / 2 -
        (part j H p * part l Prod.snd p + part l H p * part j Prod.snd p) / 2 +
        h p * P * part j Prod.snd p * part l Prod.snd p := by
    change lowerPotential g i h p j l + (E * h p / 2) * g p j l = _
    simp only [lowerPotential, Matrix.of_apply]
    change (g p j l * ((∑ j, part j H p * R j) - U * h p) -
      part j H p * part l Prod.snd p - part l H p * part j Prod.snd p) / 2 +
      h p * P * part j Prod.snd p * part l Prod.snd p + E * h p / 2 * g p j l = _
    dsimp only [D]
    linear_combination (g p j l / 2) * hEP
  have h₀ : part 0 Prod.snd p = 0 := by simp [part, planeUnit, fderiv_snd]
  have h₁ : part 1 Prod.snd p = 1 := by simp [part, planeUnit, fderiv_snd]
  have hneg : contraction (-(G*A*G)) V = -contraction (G*A*G) V := by
    simp only [contraction, Fin.sum_univ_two, Matrix.neg_apply]
    ring
  have hAT : contraction A M = T*D -
      ∑ j, part j H p * M j 1 + h p * P * M 1 1 := by
    have hCtr : ∑ j, ∑ l, g p j l * M j l = 2*T := by
      change contraction (g p) M = _
      rw [hContract]
      dsimp [T]
      ring
    simp only [Fin.sum_univ_two] at hCtr
    simp only [contraction, Fin.sum_univ_two, hEntry, h₀, h₁, hM.apply 0 1]
    rw [hM.apply 0 1] at hCtr
    linear_combination (D/2) * hCtr
  change contraction (-(G*A*G)) V = -h p * P * M 1 1 - H p * L * T -
    ∑ j, part j H p * (T * R j - M j 1)
  rw [hneg, jacobi_contraction_sandwich hG, hAT]
  simp only [D, Fin.sum_univ_two]
  ring

theorem jacobiMetric_contraction {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) (h : Radial) (p : Plane) (V : Block2) (hs : V.IsSymm) :
    let g := vacMetric 1 b
    let G := (g p)⁻¹
    let M := G*V*G
    let T := contraction G V / 2
    contraction (jacobiMetric g i h p) V =
      -h p * potentialSlope g i p * M 1 1 -
      scalarWeight i h p * laplace g Prod.snd p * T -
      ∑ j, part j (scalarWeight i h) p * (T * raised g Prod.snd p j - M j 1) :=
  jacobiMetric_contraction_at (vacMetric_symm p) (by rw [vacMetric_det_one_negative hb]; norm_num)
    i h V hs

/-- Lowering the contracted Jacobi response gives the canonical relative
base response before multiplying by its scalar normalization. -/
theorem jacobiMetric_lower {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) (Y : Plane → ℂ) (p : Plane) :
    let g := vacMetric 1 b
    let G := (g p)⁻¹
    let E := potential (fun _ => 1) i.type i.degree g Prod.snd p
    ((G*mixed (product Y) p*G -
      ((contraction G (mixed (product Y) p) + E * product Y p p) / 2) • G -
      jacobiMetric g i (fun q => product Y q q) p) * g p) =
      G * (mixed (product Y) p - (contraction G (mixed (product Y) p)/2) • g p +
        lowerPotential g i (fun q => product Y q q) p) := by
  let g := vacMetric 1 b
  let G := (g p)⁻¹
  let X := mixed (product Y) p
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd p
  let h := fun q => product Y q q
  let A := lowerPotential g i h p
  let c := contraction G X
  have hUnit : IsUnit (g p).det := by
    rw [vacMetric_det_one_negative hb]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hInv : G * g p = 1 := Matrix.nonsing_inv_mul _ hUnit
  change (G*X*G - ((c + E*h p)/2) • G -
    (-(G*(A + (E*h p/2) • g p)*G))) * g p = G*(X - (c/2) • g p + A)
  simp only [sub_neg_eq_add, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc, hInv, Matrix.mul_one, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
  module

end QG.Scalar.Barriers
