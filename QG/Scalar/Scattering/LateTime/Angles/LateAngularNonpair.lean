import QG.Scalar.Scattering.LateTime.Angles.LateAngularApplication
import QG.Scalar.Scattering.LateTime.Angles.LateAngularComparison
import QG.Scalar.Scattering.LateTime.Angles.LateAngularOrdinary
import QG.Scalar.Scattering.LateTime.Angles.LateAngularMarked

/-! Fixed-total propagation at the calibrated choice. The positive
ordinary and marked cases cover all arities except two-to-two. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {A : CollisionData} {τ : ℝ} {m l : ℕ}

private theorem late_angular_all_bands (p : Packets x) (n : ℕ) (hR : A.Rs ≤ 1/2)
    (h : m+l ≤ 1 → LateAngularModel c n (latePositiveBands A c canonicalActiveBands m l)) :
    LateAngularPass p A canonicalActiveBands m l n := by
  have ho := (late_angular_ordinary A c hR canonicalActiveBands m l n).prices
  by_cases hm : m+l ≤ 1
  · refine (ho.union (h hm).prices).pass p ?_
    rintro (_ | k)
    · exact Or.inl ⟨0,Or.inl rfl,rfl⟩
    exact Or.inr ⟨k,rfl⟩
  exact ho.pass p (fun k => ⟨k,Or.inr (by omega),rfl⟩)

theorem late_angular_nonpair (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) {x : Realized c}
    (p : Packets x) (m l n : ℕ) (hml : 0 < m+l) :
    LateAngularPass p A canonicalActiveBands m l n :=
  late_angular_all_bands p n hR (fun _ => late_angular_marked A c hA hR m l n (by omega))

theorem SmoothMixedCollision.late_angular_pass (D : SmoothMixedCollision c A τ) (p : Packets x)
    (h : ∀ n, LateAngularModel c n
      (latePositiveBands (adjusted A D.adjustment) c canonicalActiveBands 0 0)) (m l n : ℕ) :
    LateAngularPass p (adjusted A D.adjustment) canonicalActiveBands m l n := by
  by_cases hm : 0 < m+l
  · exact late_angular_nonpair (adjusted A D.adjustment) c D.ratio_eq D.mark p m l n hm
  obtain rfl : m = 0 := by omega
  obtain rfl : l = 0 := by omega
  exact late_angular_all_bands p n D.mark (fun _ => h n)

end QG.Scalar.Scattering
