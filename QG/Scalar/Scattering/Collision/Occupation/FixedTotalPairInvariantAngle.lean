import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Collision.Angular.PairAngles

/-! The angle in every quartic spin entry is unchanged by the common chart. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

theorem pairCos_eq_invariant_transfer (p q : Shell 2) (hP : total p ∈ futureCone)
    (hPQ : total p = total q) (i j : Spins 2) :
    pairCos p q i j = 1 + 4 * minkowski (nullVec (p (lead i))) (nullVec (q (lead j))) /
      invariantMass (total p)^2 := by
  let P := total p
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  obtain ⟨a, ha⟩ := pair_has_restAngle p hP
  have hQ : total q ∈ futureCone := hPQ ▸ hP
  obtain ⟨b, hb⟩ := pair_has_restAngle q hQ
  have hb' : q = boostedRestPair P b := by simpa only [← hPQ] using hb
  change pairCos p q i j = 1 + 4 * minkowski (nullVec (p (lead i))) (nullVec (q (lead j))) / m^2
  rw [ha, hb', pairCos_boostedRestPair P hP]
  let D := pairBoost P hP
  have he (d : Angle) (l : Fin 2) : nullVec (boostedRestPair P d l) =
      D.L (nullVec (opposite m d.val l)) := (momentum_null D _).symm
  rw [he, he, D.metric]
  let av := if lead i = 0 then a.val else -a.val
  let bv := if lead j = 0 then b.val else -b.val
  have ha₀ : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hb₀ : ‖b.val‖ = 1 := mem_sphere_zero_iff_norm.mp b.property
  have ho (d : Angle) (l : Fin 2) : opposite m d.val l =
      (m/2) • (if l = 0 then d.val else -d.val) := by
    fin_cases l
    · simp [opposite]
    · change (-m / 2) • d.val = (m / 2) • -d.val
      rw [neg_div, neg_smul, smul_neg]
  rw [ho, ho]
  change ⟪av, bv⟫_ℝ = 1 + 4 * minkowski (nullVec ((m/2) • av)) (nullVec ((m/2) • bv)) / m^2
  have han : ‖av‖ = 1 := by unfold av; split <;> simp [ha₀]
  have hbn : ‖bv‖ = 1 := by unfold bv; split <;> simp [hb₀]
  simp only [minkowski, nullVec, norm_smul, Real.norm_of_nonneg (half_pos hm).le, han, hbn, mul_one,
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hm.ne']
  ring

theorem pairCos_momentumMap_smul (L : Lorentz) {m : ℝ} (hm : 0 < m) (p q : Shell 2)
    (hP : total p ∈ futureCone) (hPQ : total p = total q) (i j : Spins 2) :
    pairCos (momentumMap L ∘ (m • p)) (momentumMap L ∘ (m • q)) i j = pairCos p q i j := by
  let p' := momentumMap L ∘ (m • p)
  let q' := momentumMap L ∘ (m • q)
  have hpt : total p' = L.L (m • total p) := by
    change total (momentumMap L ∘ (m • p)) = _
    rw [ordinary_total_momentumMap, total_smul m hm.le]
  have hqt : total q' = L.L (m • total q) := by
    change total (momentumMap L ∘ (m • q)) = _
    rw [ordinary_total_momentumMap, total_smul m hm.le]
  have hm' : invariantMass (total p') = m * invariantMass (total p) := by
    rw [hpt, show invariantMass (L.L (m • total p)) = invariantMass (m • total p) from by
      unfold invariantMass; rw [L.metric], invariantMass_smul m hm.le]
  have hP' : total p' ∈ futureCone := ordinary_total_future_of_mass_pos p' (hm' ▸
    mul_pos hm (invariantMass_pos_of_future (total p) hP))
  have hPQ' : total p' = total q' := by rw [hpt,hqt,hPQ]
  change pairCos p' q' i j = pairCos p q i j
  rw [pairCos_eq_invariant_transfer p' q' hP' hPQ', pairCos_eq_invariant_transfer p q hP hPQ, hm']
  have hn (k : Space3) : nullVec (momentumMap L (m • k)) = L.L (m • nullVec k) := by
    rw [← momentum_null L]
    congr 1
    exact Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl
  change 1 + 4 * minkowski (nullVec (momentumMap L (m • p (lead i))))
      (nullVec (momentumMap L (m • q (lead j)))) / (m * invariantMass (total p))^2 = _
  rw [hn, hn, L.metric]
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  field_simp [hm.ne', (invariantMass_pos_of_future (total p) hP).ne']

end QG.Scalar.Scattering
