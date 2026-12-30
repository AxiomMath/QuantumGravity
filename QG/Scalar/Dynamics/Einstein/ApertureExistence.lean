import QG.Scalar.Dynamics.Einstein.ApertureFamily
import QG.Scalar.Dynamics.Einstein.AperturePrice
import QG.Scalar.Fields.Newton.Angular.HighAngularStages

noncomputable section
open Filter Set
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Fields Canonical.CellRegion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- On every sufficiently small shell scale choose the angular profile
of the controlled polynomials before specifying any window cost. -/
theorem exists_aperture_family {c : Constants} (x : Realized c) (C : ℝ) :
    ∃ a₀ > (0:ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ → a ≤ 4 →
    ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → (∀ᶠ j in atTop, b j ≤ j) →
    ∀ (ℓ : ℕ → ℝ), Tendsto ℓ atTop atTop →
    ∃ F, ApertureFamily x a (fun j => b j) ℓ C F := by
  obtain ⟨b₀,hb₀,a₀,ha₀,bmin,hmin,stages⟩ := high_angular_stages x C
  refine ⟨a₀,ha₀,?_⟩
  intro a ha h4 b hb hbj ℓ hℓ
  have hb' : Tendsto (fun j => (b j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop 3).and
    ((hb'.eventually_ge_atTop bmin).and (hbj.and (hℓ.eventually_ge_atTop 1))))
  have hpow (j) (hj : J ≤ j) : (b j : ℝ) ≤ (j : ℝ)^18 := by
    have h₁ : (1 : ℝ) ≤ j := by
      exact_mod_cast (show 1 ≤ j from le_trans (by decide : 1 ≤ 3) (hJ j hj).1)
    exact (show (b j : ℝ) ≤ j by exact_mod_cast (hJ j hj).2.2.1).trans
      (le_self_pow₀ h₁ (by decide))
  have h₃ := (hJ J le_rfl).1
  have hpos (j) (hj : J ≤ j) := hmin.trans_le (hJ j hj).2.1
  have hwidth (j) (hj : J ≤ j) := (hJ j hj).2.2.2
  obtain ⟨F,T,hStep,hTurn,hLambda,smaller,jets,_⟩ :=
    stages ha.1 ha.2 h4 (fun j => b j) ℓ J h₃ hpos
      (fun j hj => (hJ j hj).2.1) hpow hwidth
  refine ⟨F,hStep,hTurn,hLambda,smaller,ha.1,b₀,hb₀,J,h₃,hpos,hpow,
    fun j hj => zero_lt_one.trans_le (hwidth j hj),T,?_⟩
  intro j
  refine ⟨(jets j).1,(aperture_bound_iff c a (h₃.trans j.property) (hpos j j.property)
    (hpow j j.property) (zero_lt_one.trans_le (hwidth j j.property)) (T j).saturation
    (F.epsilon j)).mpr ((jets j).2 _ (F.epsilon_pos j) le_rfl)⟩

end QG.Scalar.Dynamics.Einstein
