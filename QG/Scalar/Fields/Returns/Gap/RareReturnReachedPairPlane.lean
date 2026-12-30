import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairUpMatrix

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests
open private cutDyad cutDyad_pos gapStageWidth rareGapFactor rareTripleRadius rareSplitGap_smul
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor_scale from QG.Scalar.Fields.Returns.Gap.RareReturnBareScaling
open private splittingSum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet
open private tensorSplitMomenta tensorSplitLeg tensorSplitJetValue tensorSplitRadialFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private plane momentumSquare momentumSquare_ne tensorCoeff from QG.Boson.TensorTests.Screen

private theorem screenCoordinate_positiveScale (a b : Component) {s : ℝ} (hs : 0 < s)
    (k : Space3) : screenCoordinate a (s • k) b = screenCoordinate a k b := by
  by_cases hk : k = 0
  · simp [hk]
  have hM : momentumSquare (s • k) = s ^ 2 * momentumSquare k := by
    unfold momentumSquare
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have h (i j : Axis) : plane (s • k) i j = plane k i j := by
    unfold plane
    simp only [PiLp.smul_apply, smul_eq_mul, hM]
    field_simp [hs.ne', momentumSquare_ne hk]
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨l,m⟩ | b
  · simp [screenCoordinate, smul_ne_zero hs.ne' hk, hk, tensorCoeff, h]
  all_goals rfl

private theorem tensorScalarVertex_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (i j : Axis) (z : Space3 × Space3) :
    rareReturn_tensorScalarVertex c i j (s • z) =
      (Real.sqrt s : ℂ) * rareReturn_tensorScalarVertex c i j z := by
  have hP : ((s • z).1 + (s • z).2, -(s • z).2) = s • (z.1 + z.2, -z.2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_neg, Prod.smul_mk]
  have hS : splittingSum (s • z) = s * splittingSum z := by
    simp only [splittingSum, Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul,
      Real.norm_of_nonneg hs.le]
    ring
  rw [rareReturn_tensorScalarVertex, hP, rarePairPrefactor_scale c hs, Real.sqrt_eq_rpow,
    rareSplitGap_smul hs.le, hS, mul_div_mul_left _ _ hs.ne', rareReturn_tensorScalarVertex]
  ring

private theorem normalizedLeg_scale {s : ℝ} (hs : 0 < s) (r : ℝ) (p : Space3) (f : Fibre) :
    normalizedLeg (s * r) (s • p) f = normalizedLeg r p f := by
  have hratio (a : ℝ) : (↑(s * a) : ℂ) / ↑(s * r) = (a : ℂ) / r := by
    push_cast
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hp (d : Axis) : phaseDirection (s • p) d / (↑(s * r) : ℂ) =
      phaseDirection p d / (r : ℂ) := by
    simp only [phaseDirection, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, hratio, ← mul_div_assoc]
  have hn : (↑‖s • p‖ : ℂ) / ↑(s * r) = (↑‖p‖ : ℂ) / r := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, hratio]
  simp only [normalizedLeg_apply, legJet, hp, hn]

private theorem tensorTensorVertex_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (a : Spins 3) (z : Space3 × Space3) :
    rareReturn_tensorTensorVertex c a (s • z) =
      (Real.sqrt s : ℂ) * rareReturn_tensorTensorVertex c a z := by
  let k := tensorSplitMomenta z
  have hk : tensorSplitMomenta (s • z) = s • k := by
    funext j
    fin_cases j <;> simp [tensorSplitMomenta, k, smul_add, smul_neg]
  have hR : momentumRadius (tensorSplitMomenta (s • z)) = s * momentumRadius k := by
    simp only [hk, momentumRadius, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le, Finset.mul_sum]
  have hLeg (j : Fin 3) : tensorSplitLeg (tensorSplitMomenta (s • z)) a j = tensorSplitLeg k a j := by
    unfold tensorSplitLeg
    rw [hR, hk]
    exact normalizedLeg_scale hs _ _ _
  have hJet : tensorSplitJetValue (s • z) a = tensorSplitJetValue z a := by
    simp only [tensorSplitJetValue, funext hLeg, hR, rareSplitGap_smul hs.le, mul_div_mul_left _ _ hs.ne', k]
  have hFactor : tensorSplitRadialFactor (s • z) = Real.sqrt s * tensorSplitRadialFactor z := by
    dsimp only [tensorSplitRadialFactor]
    rw [hR]
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul, Real.norm_of_nonneg hs.le]
    rw [show (s * ‖z.1‖) * (s * ‖z.2‖) * (s * ‖z.1+z.2‖) =
        (s^2 * s) * (‖z.1‖ * ‖z.2‖ * ‖z.1+z.2‖) by ring,
      Real.sqrt_mul (mul_nonneg (sq_nonneg s) hs.le), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    rw [mul_pow, show s ^ 2 = (s * Real.sqrt s) * Real.sqrt s by
      rw [mul_assoc, Real.mul_self_sqrt hs.le]; ring]
    rw [mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ (mul_pos hs (Real.sqrt_pos.2 hs)).ne']
  simp only [rareReturn_tensorTensorVertex, hFactor, hJet, Complex.ofReal_mul]
  ring

private theorem tensorTensorScreened_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    (i j : Axis) (a b : Component) (z : Space3 × Space3) :
    rareReturn_tensorTensorScreened c i j a b (s • z) =
      (Real.sqrt s : ℂ) * rareReturn_tensorTensorScreened c i j a b z := by
  simp only [rareReturn_tensorTensorScreened, tensorTensorVertex_scale c hs, Prod.smul_fst,
    Prod.smul_snd, screenCoordinate_positiveScale _ _ hs, Finset.mul_sum, mul_assoc]

private theorem scaledPlane (s : ℝ) (z : Space3 × Space3) :
    s • wickVertexPlane z = wickVertexPlane (s • z) := by
  simp only [wickVertexPlane, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_add]

private theorem matchedPlane_cutoff (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n)) (z : Space3 × Space3) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    s * relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) =
      rareReturn_gapShell cut D n z / rareSplitGap z := by
  intro s ℓ
  have hs : 0 < s := cutDyad_pos _ _
  have hP := scaledPlane s z
  let v := rareTripleRadius (planeTriple z)
  let δ := rareSplitGap z
  have hNorm (p : Space3 × Space3) : ‖-p.1-p.2‖ = ‖p.1+p.2‖ := by
    rw [show -p.1-p.2 = -(p.1+p.2) by abel, norm_neg]
  have hRad (p : Space3 × Space3) :
      relativeEntry_wickShellShellRadius (wickVertexPlane p) = rareTripleRadius (planeTriple p) := by
    change √(‖p.1‖^2 + ‖p.2‖^2 + ‖p.1+p.2‖^2) =
      Real.sqrt (∑ i : Fin 3, ‖planeTriple p i‖ ^ 2)
    rw [Fin.sum_univ_three]
    change _ = √(‖p.1‖^2 + ‖p.2‖^2 + ‖-p.1-p.2‖^2)
    rw [hNorm]
  have hScaledRad : relativeEntry_wickShellShellRadius (wickVertexPlane (s • z)) = s * v := by
    rw [← hP]
    simp only [relativeEntry_wickShellShellRadius, Prod.smul_fst, Prod.smul_snd,
      norm_smul, Real.norm_of_nonneg hs.le, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    change s * relativeEntry_wickShellShellRadius (wickVertexPlane z) = s * v
    rw [hRad z]
  have hGap (p : Space3 × Space3) :
      relativeEntry_wickShellSignedGap c.hbar (wickVertexPlane p) = c.hbar * rareSplitGap p := rfl
  rw [hP]
  dsimp only [relativeEntry_wickShellGapCutoff, relativeEntry_wickShellScaledGap]
  rw [hScaledRad, hGap, rareSplitGap_smul hs.le]
  simp only [one_mul, wickVertexPlane, Prod.smul_fst, Prod.smul_snd, norm_smul, ← smul_add,
    Real.norm_of_nonneg hs.le, rareReturn_gapShell, rareGapFactor, hStage, ite_true, hR]
  change s * (D.rho (s*v) *
    ((c.hbar / (c.hbar * (s * δ))) * cut.mu (ℓ * (c.hbar * (s * δ)) / (c.hbar * (s * v)))) *
    (cut.mu (ℓ * (s * ‖z.1‖) / (s*v)) * cut.mu (ℓ * (s * ‖z.2‖) / (s*v)) *
      cut.mu (ℓ * (s * ‖z.1+z.2‖) / (s*v)))) =
    D.rho (s*v) * (cut.mu (ℓ*δ/v) * ∏ a, cut.mu (ℓ*‖planeTriple z a‖/v)) / δ
  have hRamp (w : ℝ) : ℓ * (s*w) / (s*v) = ℓ*w/v := by
    rw [mul_left_comm, mul_div_mul_left _ _ hs.ne']
  rw [show ℓ * (c.hbar * (s * δ)) / (c.hbar * (s * v)) = ℓ*δ/v by
    rw [mul_left_comm, mul_div_mul_left _ _ c.quantum.ne', hRamp]]
  simp only [hRamp, Fin.prod_univ_three]
  change _ = D.rho (s*v) * (cut.mu (ℓ*δ/v) * (cut.mu (ℓ*‖z.1‖/v) *
    cut.mu (ℓ*‖z.2‖/v) * cut.mu (ℓ*‖-z.1-z.2‖/v))) / δ
  rw [hNorm]
  by_cases hδ : δ = 0
  · simp [hδ]
  field_simp [hs.ne', hδ, c.quantum.ne']

private theorem matchedPlane_phase (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n)) (z : Space3 × Space3)
    (v : Space3 × Space3 → ℂ)
    (hv : v (cutDyad D.first n • z) = (Real.sqrt (cutDyad D.first n) : ℂ) * v z) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
      (Complex.I * ((c.hbar : ℂ) * v (s • z))) =
      (Complex.I * (c.hbar : ℂ)) * rareReturn_gapVertexCoefficient cut D n v z := by
  intro s ℓ
  have hs : 0 < s := cutDyad_pos _ _
  have hSqrt : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hs.le)
  have hCut := congrArg Complex.ofReal (matchedPlane_cutoff c cut D n R hR hStage z)
  push_cast at hCut
  rw [show v (s • z) = (Real.sqrt s : ℂ) * v z from hv]
  calc
    _ = ((Real.sqrt s : ℂ) * (Real.sqrt s : ℂ)) *
        (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
        (Complex.I * (c.hbar : ℂ) * v z) := by ring
    _ = _ := by
      rw [hSqrt, hCut]
      simp only [rareReturn_gapVertexCoefficient, Complex.ofReal_div]
      ring

/-- The tensor incident two-scalar entry of the matched dyad before the
incident screen is contracted against the incoming two-particle wave. -/
theorem rareReturn_reachedPair_tensorScalarPlane (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (z : Space3 × Space3) (hz : z.1 + z.2 ≠ 0) (i j : Axis) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c sc sc (tt i j) (s • wickVertexPlane z)) =
      (Complex.I * (c.hbar : ℂ)) *
        rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) z := by
  intro s ℓ
  have hs : 0 < s := cutDyad_pos _ _
  have hz' : (s • z).1 + (s • z).2 ≠ 0 := by
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add]
    exact smul_ne_zero hs.ne' hz
  have hVertex := relativeEntry_wickShell_physicalTensorIncident_plane c (s • z) i j hz'
  rw [← scaledPlane] at hVertex
  rw [hVertex]
  exact matchedPlane_phase c cut D n R hR hStage z _ (tensorScalarVertex_scale c hs i j z)

/-- The tensor incident two-tensor entry of the matched dyad. The two
outgoing Cartesian screens agree with the canonical ordered row. -/
theorem rareReturn_reachedPair_tensorTensorPlane (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (R : WickShellRamp) (hR : R.μ = cut.mu)
    (hStage : D.firstStage ≤ D.stage (cutDyad D.first n))
    (z : Space3 × Space3) (i j u v x y : Axis) :
    let s := cutDyad D.first n
    let ℓ := gapStageWidth D s
    (Real.sqrt s : ℂ) *
      (relativeEntry_wickShellGapCutoff R D.rho c.hbar ℓ 1 (s • wickVertexPlane z) : ℂ) *
      (Complex.I * relativeEntry_wickShell_physicalVertex c (tt u v) (tt x y) (tt i j)
        (s • wickVertexPlane z)) =
      (Complex.I * (c.hbar : ℂ)) *
        rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorTensorScreened c i j
          (tt u v) (tt x y)) z := by
  intro s ℓ
  have hs : 0 < s := cutDyad_pos _ _
  have hVertex := relativeEntry_wickShell_physicalTensor_plane c (s • z) i j u v x y
  rw [← scaledPlane] at hVertex
  rw [hVertex]
  exact matchedPlane_phase c cut D n R hR hStage z _ (tensorTensorScreened_scale c hs i j _ _ z)

end QG.Scalar.Fields
