import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxContractionBondi

/-! Mixed and traced connection terms of the Komar two-form in Bondi gauge. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply)
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private arealInverse dconst dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private reciprocity_d4_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {g m : Metric4} {p : Four} {k d Q S T R B C : ℝ}

/-- The two mixed columns of the varied inverse density. -/
private theorem seedKomar_mixed (hk : 0 < k) (hQ : 0 < Q)
    (hI : (g p)⁻¹ = arealInverse (-k) (k*d) Q) (hρ : massElement (g p) = -(-k)*Q)
    (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    faceKomarDensityInvRate g m p 1 2 = m p 0 2 ∧ faceKomarDensityInvRate g m p 1 3 = m p 0 3 := by
  constructor
  all_goals
    conv_lhs => rw [faceKomarDensityInvRate,raise,hρ,hI,hm.eq_of_nhds]
    simp [seedRicciChartVariation,flatBondiVariation,arealInverse]
    field_simp [hk.ne',hQ.ne']

private theorem seedKomar_covariant {X : Four → Four}
    (hI : (g p)⁻¹ = arealInverse (-k) (k*d) Q)
    (ht : matrixD g 0 p = !![-T,B,0,0; B,0,0,0; 0,0,0,0; 0,0,0,0])
    (hr : matrixD g 1 p = !![-R,C,0,0; C,0,0,0; 0,0,S,0; 0,0,0,S])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hX : d4 (fun q => at4 (X q) 0) 1 p = 0) :
    faceVectorDerivative g X 1 0 p = 0 ∧
      faceVectorDerivative g X 2 0 p =
        d4 (fun q => at4 (X q) 0) 2 p + S/(2*k) * at4 (X p) 2 ∧
      faceVectorDerivative g X 3 0 p =
        d4 (fun q => at4 (X q) 0) 3 p + S/(2*k) * at4 (X p) 3 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [faceVectorDerivative,connection_eq_sum,Fin.sum_univ_four,hI,connectionNumerator,
      ht,hr,h₂,h₃,hX]
    simp [arealInverse]
  all_goals left; ring

private theorem seedKomar_varied_inverse (hk : 0 < k)
    (hI : (g p)⁻¹ = arealInverse (-k) (k*d) Q)
    (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    -raise (g p) (m p) =
      !![0,-m p 0 1/k^2,0,0;
        -m p 0 1/k^2,(2*d*m p 0 1 - m p 0 0)/k^2,m p 0 2/(k*Q),m p 0 3/(k*Q);
        0,m p 0 2/(k*Q),-m p 2 2/Q^2,-m p 2 3/Q^2;
        0,m p 0 3/(k*Q),-m p 2 3/Q^2,m p 2 2/Q^2] := by
  conv_lhs => rw [raise,hI,hm.eq_of_nhds]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arealInverse,seedRicciChartVariation,flatBondiVariation] <;>
    field_simp [hk.ne']
  all_goals ring

/-- The variation contributes only through the mixed entries and two angular
traces after contraction with the background inverse density. -/
private theorem seedKomar_connection (hk : 0 < k) (hQ : 0 < Q)
    (hI : (g p)⁻¹ = arealInverse (-k) (k*d) Q)
    (ht : matrixD g 0 p = !![-T,B,0,0; B,0,0,0; 0,0,0,0; 0,0,0,0])
    (hr : matrixD g 1 p = !![-R,C,0,0; C,0,0,0; 0,0,S,0; 0,0,0,S])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hm : m =ᶠ[𝓝 p] seedRicciChartVariation m) :
    let A := connectionVariation g m p
    A 0 0 1 = A 0 1 0 ∧ A 1 0 1 = A 1 1 0 ∧
    A 2 2 0 + A 3 3 0 = 0 ∧ A 2 2 1 + A 3 3 1 = 0 ∧
    A 0 1 1 = 0 ∧ A 0 1 2 = 0 ∧ A 0 1 3 = 0 ∧
    k * (A 0 2 2 + A 0 3 3) = S / k * m p 0 1 ∧
    k * (A 1 2 2 + A 1 3 3) =
      S / k * (m p 0 0 - 2*d*m p 0 1) - (matrixD m 2 p 0 2 + matrixD m 3 p 0 3) ∧
    Q * (A 1 1 2 - A 0 0 2) = S / (2*k) * m p 0 2 - Q/k * matrixD m 1 p 0 2 ∧
    Q * (A 1 1 3 - A 0 0 3) = S / (2*k) * m p 0 3 - Q/k * matrixD m 1 p 0 3 := by
  intro A
  have hJ := seedKomar_varied_inverse hk hI hm
  have hD (i : Index) : matrixD m i p = matrixD (seedRicciChartVariation m) i p := by
    ext a b
    simp only [matrixD_apply]
    exact reciprocity_d4_germ (hm.fun_comp fun M => M a b) i
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [A,connectionVariation,hJ,hI,Fin.sum_univ_four,
      connectionNumerator,ht,hr,h₂,h₃,hD]
    simp [arealInverse,matrixD_apply,seedRicciChartVariation,flatBondiVariation,dconst,dneg]
  all_goals field_simp [hk.ne',hQ.ne']
  all_goals ring

end QG.Scalar.Laboratory
