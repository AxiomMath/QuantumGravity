import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkNear
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDual

/-! Exclusion between separated marked neighbourhoods after one cubic operation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fastTreeDual_incident_daughters from QG.Scalar.Scattering.Trees.Expansion.FastTreeDual

private theorem softMarkOne_incident_smul {m : ℕ} (r : ℝ) (k : Shell (m+2)) :
    fastTreeIncident (r • k) = r • fastTreeIncident k := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change r • k 0 + r • k 1 = r • (k 0+k 1)
    rw [smul_add]
  | succ i => rfl

private theorem softMarkOne_walk {ι : Type} {c : Constants} {D : RareGapCut} {n m d : ℕ}
    {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
    {P Q : Set (Shell 2)} {δ : ℝ}
    (hp : ∀ {l : ℕ} (k : Shell (l+2)),
      softMarkNear P δ (fastTreeIncident k) → ¬softMarkNear Q δ k)
    (hq : ∀ {l : ℕ} (k : Shell (l+2)),
      softMarkNear Q δ (fastTreeIncident k) → ¬softMarkNear P δ k)
    (j : ℕ) (b : ι) (r : ℝ)
    (hu : ∀ᵐ k ∂volume, u j b k ≠ 0 → softMarkNear P δ (r • k)) (hd : d ≤ 1) :
    ∀ᵐ k ∂volume, v j b k ≠ 0 →
      if d = 0 then softMarkNear P δ (r • k) else ¬softMarkNear Q δ (r • k) := by
  classical
  induction h with
  | start => simpa using hu
  | zero => exact Eventually.of_forall fun _ hne => (hne rfl).elim
  | @add m d v w _ _ ih ih' =>
    filter_upwards [ih hd, ih' hd] with k hk hk' hne
    by_cases hv : v j b k = 0
    · apply hk'
      simpa only [Pi.add_apply, hv, zero_add] using hne
    · exact hk hv
  | spin _ a ih =>
    filter_upwards [ih hd] with k hk hne
    apply hk
    intro hv
    apply hne
    funext i
    simp only [fastTreeSpin, hv, Pi.zero_apply, mul_zero]
  | @perm m d v _ σ ih =>
    filter_upwards [(shell_perm_preserving σ).quasiMeasurePreserving.ae (ih hd)] with k hk hne
    have hnear := hk (by
      intro hv
      apply hne
      funext i
      simp only [fastTreePerm, hv, Pi.zero_apply])
    by_cases hd₀ : d = 0
    · simp only [ite_eq_left hd₀] at hnear ⊢
      exact (softMarkNear_perm σ (r • k)).mp hnear
    · simp only [ite_eq_right hd₀] at hnear ⊢
      exact fun hQ => hnear ((softMarkNear_perm σ (r • k)).mpr hQ)
  | @split m d v _ V ih =>
    have hd₀ : d = 0 := by omega
    have hprev : ∀ᵐ k ∂volume, v j b k ≠ 0 → softMarkNear P δ (r • k) := by
      simpa only [ite_eq_left hd₀] using ih (by omega)
    simp only [ite_eq_right (Nat.succ_ne_zero d)]
    filter_upwards [(fastTreeIncident_quasi m).ae hprev] with k hk hne
    have hnear := hk (by
      intro hv
      apply hne
      funext i
      simp only [fastTreeSplit, hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero])
    apply hp (r • k)
    simpa only [softMarkOne_incident_smul] using hnear
  | @join m d v _ V ih =>
    have hd₀ : d = 0 := by omega
    have hprev : ∀ᵐ k ∂volume, v j b k ≠ 0 → softMarkNear P δ (r • k) := by
      simpa only [ite_eq_left hd₀] using ih (by omega)
    have hchart := (fastTreeChart_preserving m).symm (fastTreeChart m)
    have hpull : ∀ᵐ z : Shell (m+1) × Space3 ∂((volume : Measure (Shell (m+1))).prod volume),
        v j b (fastTreeDaughters z.1 z.2) ≠ 0 → softMarkNear P δ (r • fastTreeDaughters z.1 z.2) := by
      rw [← Measure.volume_eq_prod]
      simpa only [fastTreeChart_symm] using hchart.quasiMeasurePreserving.ae hprev
    simp only [ite_eq_right (Nat.succ_ne_zero d)]
    filter_upwards [Measure.ae_ae_of_ae_prod hpull] with k hk hne hQ
    apply hne
    funext i
    have hz (x y : Component) :
        (∫ p : Space3, conj (V.kernel c (lateShear c).cut D j x y (i 0) (p,k 0-p)) *
          v j b (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hk] with p hP
      have hv : v j b (fastTreeDaughters k p) = 0 := by
        by_contra hv
        apply hq (r • fastTreeDaughters k p) _ (hP hv)
        simpa only [softMarkOne_incident_smul, fastTreeDual_incident_daughters] using hQ
      simp only [hv, Pi.zero_apply, mul_zero]
    simp only [fastTreeJoin, hz, Finset.sum_const_zero, Pi.zero_apply]
  | congr _ he ih =>
    filter_upwards [ih hd, he j b] with k hk heq hne
    exact hk (heq ▸ hne)

/-- A degree-one walk cannot move between marked neighbourhoods when a
single split excludes each from the other in both orientations. -/
theorem FastTreeWalk.one_away {ι : Type} {c : Constants} {D : RareGapCut} {n m : ℕ}
    {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u 1 v)
    {P Q : Set (Shell 2)} {δ : ℝ}
    (hp : ∀ {l : ℕ} (k : Shell (l+2)),
      softMarkNear P δ (fastTreeIncident k) → ¬softMarkNear Q δ k)
    (hq : ∀ {l : ℕ} (k : Shell (l+2)),
      softMarkNear Q δ (fastTreeIncident k) → ¬softMarkNear P δ k)
    (j : ℕ) (b : ι) (r : ℝ) (hu : ∀ᵐ k ∂volume, u j b k ≠ 0 → softMarkNear P δ (r • k)) :
    ∀ᵐ k ∂volume, v j b k ≠ 0 → ¬softMarkNear Q δ (r • k) := by
  simpa only [ite_eq_right one_ne_zero] using softMarkOne_walk h hp hq j b r hu le_rfl

end QG.Scalar.Scattering
