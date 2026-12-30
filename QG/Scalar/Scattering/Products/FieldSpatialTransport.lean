import QG.Scalar.Scattering.Products.FieldBlockTransport
import QG.Scalar.Scattering.Delay.FieldSpatialPhase
import QG.Scalar.Scattering.LateTime.Waves.FieldMany

/-! Phase dichotomy for a spatially conserving row. Even two active singleton
blocks give dispersion since the incoming energy is integrated here. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel
open private fieldMember_positive from QG.Scalar.Scattering.Products.FieldBlockTransport

theorem fieldSpatialTransport (c : Constants) {a b n : ℕ}
    {π : SignedPhasePartition (2+a+n)} (hp : FieldMany π) :
    (∀ w : Shell n, (volume : Measure (Shell (2+a))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ)) ∨
    ∃ ρ : SignedPhasePartition (2+b+n), FieldMany ρ ∧
      ∀ (u : Shell (2+a)) (v : Shell (2+b)) (w : Shell n), (total u).2 = (total v).2 →
        signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w) =
          signedPhaseEnergy c ρ (Fin.append (c.hbar⁻¹ • v) w) := by
  obtain ⟨g,hp,hg,_⟩ := hp
  obtain ⟨X,⟨hX,hi⟩,_⟩ := hp.1.2.1 ((0 : Fin (2+a)).castAdd n)
  by_cases hall : ∀ j : Fin (2+a), j.castAdd n ∈ X.1
  · obtain ⟨ρ,hρ,hl,he⟩ := fieldOneTransport c (b := b) hp X hX hall
    exact Or.inr ⟨ρ,⟨g,hρ,hg,hl⟩,he⟩
  obtain ⟨j,hj⟩ := not_forall.mp hall
  obtain ⟨Y,⟨hY,hj'⟩,_⟩ := hp.1.2.1 (j.castAdd n)
  have hne : X.1 ≠ Y.1 := fun h => hj (h.symm ▸ hj')
  exact Or.inl (fieldSpatialPhase_ac c hp (fieldMember_positive hp X hX)
    (fieldMember_positive hp Y hY) hne (0 : Fin (2+a)) j hi hj')

end QG.Scalar.Scattering
