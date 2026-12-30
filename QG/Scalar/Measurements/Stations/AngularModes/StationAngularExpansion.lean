import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWave
import Mathlib.Data.Fintype.Sum

/-! A finite expansion in the same reciprocal lattice with a fixed list
of smooth coefficients, independent of the scale and number of columns. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Each derivative can cost one factor of the frequency bound R. The
absolute coefficient estimate is pointwise in the original lattice index. -/
def StationAngularExpansion (A : Function3) (d : ℕ) (T : Function3 → Function3) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (B : J → Function3),
    (∀ j, ContDiff ℝ ∞ (B j) ∧ tsupport (B j) ⊆ tsupport A) ∧
    ∀ {ι : Type} [Fintype ι] {R p : ℝ} (m : ι → ℕ × ℕ), 1 ≤ R →
      (∀ i, |p*((m i).1:ℝ)| ≤ R ∧ |p*((m i).2:ℝ)| ≤ R) →
      ∀ θ a : ι → ℝ, ∃ ψ b : J → ι → ℝ,
        (∀ j i, |b j i| ≤ R^d * |a i|) ∧
        ∀ x, T (stationAngularWave A p m θ a) x =
          ∑ j, stationAngularWave (B j) p m (ψ j) (b j) x

namespace StationAngularExpansion

variable {A : Function3} {d : ℕ} {T U : Function3 → Function3}

theorem start (hA : ContDiff ℝ ∞ A) : StationAngularExpansion A 0 id := by
  refine ⟨Unit,inferInstance,fun _ => A,fun _ => ⟨hA,Set.Subset.rfl⟩,?_⟩
  intro ι _ R p m _ _ θ a
  exact ⟨fun _ => θ,fun _ => a,fun _ _ => by simp,fun _ => by simp⟩

theorem raise (h : StationAngularExpansion A d T) : StationAngularExpansion A (d+1) T := by
  obtain ⟨J,inst,B,hB,h⟩ := h
  refine ⟨J,inst,B,hB,?_⟩
  intro ι _ R p m hR hm θ a
  obtain ⟨ψ,b,hb,he⟩ := h m hR hm θ a
  refine ⟨ψ,b,fun j i => (hb j i).trans ?_,he⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Nat.le_succ d)) (abs_nonneg _)

theorem add (h : StationAngularExpansion A d T) (g : StationAngularExpansion A d U) :
    StationAngularExpansion A d (fun f x => T f x + U f x) := by
  obtain ⟨J,_,B,hB,h⟩ := h
  obtain ⟨K,_,C,hC,g⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim B C,?_,?_⟩
  · rintro (j|k)
    · exact hB j
    · exact hC k
  intro ι _ R p m hR hm θ a
  obtain ⟨ψ,b,hb,he⟩ := h m hR hm θ a
  obtain ⟨φ,c,hc,hf⟩ := g m hR hm θ a
  refine ⟨Sum.elim ψ φ,Sum.elim b c,?_,?_⟩
  · rintro (j|k) i
    · exact hb j i
    · exact hc k i
  intro x
  simp only [he,hf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mul (h : StationAngularExpansion A d T) {c : Function3} (hc : ContDiff ℝ ∞ c) :
    StationAngularExpansion A d (fun f x => c x * T f x) := by
  obtain ⟨J,inst,B,hB,h⟩ := h
  refine ⟨J,inst,fun j => c * B j,fun j => ⟨hc.mul (hB j).1,
    tsupport_mul_subset_right.trans (hB j).2⟩,?_⟩
  intro ι _ R p m hR hm θ a
  obtain ⟨ψ,b,hb,he⟩ := h m hR hm θ a
  refine ⟨ψ,b,hb,fun x => ?_⟩
  simp only [he,Finset.mul_sum,stationAngularWave,Pi.mul_apply,mul_assoc]

theorem sub (h : StationAngularExpansion A d T) (g : StationAngularExpansion A d U) :
    StationAngularExpansion A d (fun f x => T f x - U f x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    h.add (g.mul (c := fun _ => -1) contDiff_const)

theorem axes {V : Axis → Function3 → Function3}
    (h : ∀ i, StationAngularExpansion A d (V i)) :
    StationAngularExpansion A d (fun f x => ∑ i, V i f x) := by
  simpa only [Axis, Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

end StationAngularExpansion
end QG.Scalar.Measurements.Stations
