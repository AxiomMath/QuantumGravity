import QG.Scalar.BlackHoles.Records.Outgoing.HousingBodyBands
import QG.Scalar.BlackHoles.Records.Outgoing.HousingOccupationSupport

/-! Extend retained digit placement and hard-row membership to entire levels. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Witness (pairWith)
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {d : Mesh} {R : ℝ} {s₀ : ℕ} {C δ : ℝ}

/-- The `Housing.orthogonal` Gram law makes the full level column linear at
each fixed soft vector. -/
private def housingLevelColumnLinear (G : Housing M d R s₀ C δ) (s : Fin (s₀+1))
    (w : (housingSoftSpace x R d.ζ).E) : (Level d R s.val).E →ₗ[ℂ] x.H.E := by
  let v := housingSoftIso x R d.ζ w
  let F := fun u : (Level d R s.val).E => G.V s.val u v
  have hsoft : soft x R d.ζ v := by
    have hs : v ∈ Set.range (housingSoftIso x R d.ζ) := ⟨w, rfl⟩
    rwa [housingSoftIso_range] at hs
  have hgram (u t : (Level d R s.val).E) : ⟪F u, F t⟫_ℂ = ⟪u,t⟫_ℂ * ⟪v,v⟫_ℂ :=
    (G.orthogonal s.val (Nat.le_of_lt_succ s.isLt) s.val (Nat.le_of_lt_succ s.isLt)
      u t v v hsoft hsoft).2 t
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro u t
    let e := F (u+t) - (F u + F t)
    apply sub_eq_zero.mp (show e = 0 from ?_)
    have hz (a : (Level d R s.val).E) : ⟪F a, e⟫_ℂ = 0 := by
      simp only [e, inner_sub_right, inner_add_right, hgram, add_mul, sub_self]
    have he : ⟪e,e⟫_ℂ = 0 := by
      change ⟪F (u+t) - (F u + F t),e⟫_ℂ = 0
      simp only [inner_sub_left, inner_add_left, hz, add_zero, sub_zero]
    exact inner_self_eq_zero.mp he
  · intro z u
    let e := F (z • u) - z • F u
    apply sub_eq_zero.mp (show e = 0 from ?_)
    have hz (a : (Level d R s.val).E) : ⟪F a, e⟫_ℂ = 0 := by
      simp only [e, inner_sub_right, inner_smul_right, hgram, mul_assoc, sub_self]
    have he : ⟪e,e⟫_ℂ = 0 := by
      change ⟪F (z • u) - z • F u,e⟫_ℂ = 0
      simp only [inner_sub_left, inner_smul_left, hz, mul_zero, sub_zero]
    exact inner_self_eq_zero.mp he

private def housingHighFockInclusion : Iso (housingHighFock x R) x.H where
  toLinearMap := (QG.Scalar.Fields.sharpOffBand (housingSectors x)
    (housingFrequencyBand (c := c) R)).subtype
  norm_map' _ := rfl

/-- It suffices to identify the actual prepared `G.V` on individual retained
digits for all soft inputs. The entire level and the row closure follow linearly. -/
def housingHighBody_of_digits (G : Housing M d R s₀ C δ)
    (v : LevelIndex d R s₀ → (housingHighFock x R).E) (hv : Orthonormal ℂ v)
    (hidentify : ∀ r (w : (housingSoftSpace x R d.ζ).E),
      (housingFrequencySplit x R).pair (v r) (housingCutToLowFock x R d.ζ w) =
        G.V r.1.val (ket r.2) (housingSoftIso x R d.ζ w))
    (hrow : ∀ r (w : (housingSoftSpace x R d.ζ).E),
      (housingFrequencySplit x R).pair (v r) (housingCutToLowFock x R d.ζ w) ∈
        hardRow p x M.first) : HousingHighBody G := by
  let B := housingLevelBodyIso v hv
  let E := (housingHighFockInclusion (x := x) (R := R)).comp B
  have hB : ∀ u n, ∀ᵐ k : Shell n ∂MeasureTheory.volume,
      (∃ i, frequency c (k i) ≤ 3 * bandwidth R) → x.F.wave n (E u) k = 0 :=
    fun u n => housingHighFock_wave x R (B u) n
  let L := fun s : Fin (s₀ + 1) => B.comp (housingLevelInclusion (d := d) (R := R) s)
  let A (s : Fin (s₀+1)) (w : (housingSoftSpace x R d.ζ).E) :=
    ((pairWith (housingFrequencySplit x R) (housingCutToLowFock x R d.ζ w)).toLinearMap).comp
      (L s).toLinearMap
  have hA (s : Fin (s₀+1)) (w : (housingSoftSpace x R d.ζ).E) :
      A s w = housingLevelColumnLinear G s w := by
    apply (EuclideanSpace.basisFun (Fin (D d R s.val)) ℂ).toBasis.ext
    intro j
    change (housingFrequencySplit x R).pair (B (housingLevelInclusion s (ket j)))
      (housingCutToLowFock x R d.ζ w) = G.V s.val (ket j) (housingSoftIso x R d.ζ w)
    rw [housingLevelInclusion_ket, housingLevelBodyIso_ket]
    exact hidentify ⟨s, j⟩ w
  refine ⟨Register (LevelIndex d R s₀), E, hB, housingLevelInclusion, ?_, ?_⟩
  · intro s u w
    change A s w u = _
    exact LinearMap.congr_fun (hA s w) u
  · intro s u w
    have he := LinearMap.congr_fun (hA s w) u
    change A s w u = G.V s.val u (housingSoftIso x R d.ζ w) at he
    rw [← he]
    let K : Submodule ℂ x.H.E := (Submodule.span ℂ {v | ∃ m ≥ M.first,
      ∃ (n : ℕ) (g : Space3 → Sector n), (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[MeasureTheory.volume] 0) ∧
        x.F.wave (n+3) v =ᵐ[MeasureTheory.volume] Body.sectionWave p x ((m:ℝ)^4) false true Set.univ g}).topologicalClosure
    change u ∈ K.comap (A s w)
    have hspan : Submodule.span ℂ (Set.range (EuclideanSpace.basisFun (Fin (D d R s.val)) ℂ).toBasis) ≤
        K.comap (A s w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change (housingFrequencySplit x R).pair (B (housingLevelInclusion s (ket j)))
        (housingCutToLowFock x R d.ζ w) ∈ hardRow p x M.first
      rw [housingLevelInclusion_ket, housingLevelBodyIso_ket]
      exact hrow ⟨s, j⟩ w
    exact hspan (by rw [Module.Basis.span_eq]; trivial)

end QG.Scalar.Records
