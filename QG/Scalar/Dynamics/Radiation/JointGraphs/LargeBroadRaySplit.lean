import QG.Scalar.Fields.Newton.Profiles.NewtonHiddenCoherent
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Integration.LocalTests.RegisteredBandPosition
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent

/-! Additive shell observables split over the band and its spectators. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private split_exp from QG.Scalar.Integration.LocalTests.RegisteredBandLift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The inside projection is a band lift and the outside projection commutes
with every band lift. A vacuum offset belongs to the outside observable. -/
theorem broad_ray_split (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n),
      A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q) :
    ∃ I O : ShellObservable ℝ,
      (∀ n k, A.value n k = I.value n k + O.value n k) ∧
      (∀ n (p : Shell 1) (q : Shell n),
        I.value (1+n) (Fin.append p q) = V.indicator h (p 0) + I.value n q) ∧
      (∀ U, MeasurableSet U → ∃ K, (I.spectral completedSectors).P U = bandLift c hV K) ∧
      (∀ U, MeasurableSet U → ∀ K,
        Commute (bandLift c hV K) ((O.spectral completedSectors).P U)) := by
  let a₀ := A.value 0 (fun i : Fin 0 => i.elim0)
  let I := sharpAdditiveObservable (V.indicator h) (hh.indicator hV)
  let J := sharpAdditiveObservable (Vᶜ.indicator h) (hh.indicator hV.compl)
  let O : ShellObservable ℝ :=
    { value := fun n k => J.value n k + a₀
      measurable := fun n => (J.measurable n).add measurable_const
      perm := fun n e k => congrArg (fun t : ℝ => t + a₀) (J.perm n e k) }
  have hSum : ∀ n (k : Shell n), A.value n k = (∑ i, h (k i)) + a₀ := by
    intro n
    induction n with
    | zero =>
      intro k
      have hk : k = fun i : Fin 0 => i.elim0 := Subsingleton.elim _ _
      simp [hk, a₀]
    | succ n ih =>
      have hStep : ∀ k : Shell (1+n), A.value (1+n) k = (∑ i, h (k i)) + a₀ := by
        intro k
        obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv 1 n).surjective k
        change A.value (1+n) (Fin.append p q) = (∑ i, h (Fin.append p q i)) + a₀
        rw [hA, ih]
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
        exact (add_assoc _ _ _).symm
      exact Eq.mp (congrArg
        (fun m : ℕ => ∀ k : Shell m, A.value m k = (∑ i, h (k i)) + a₀)
        (Nat.add_comm 1 n)) hStep
  have hRead {W : Set Space3} {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n)
      (hRight : ∀ j, k (e (Sum.inr j)) ∉ W) :
      (∑ i : Fin n, W.indicator h (k i)) =
        ∑ i : Fin a, W.indicator h (k (e (Sum.inl i))) := by
    rw [← Equiv.sum_comp e (fun i : Fin n => W.indicator h (k i)), Fintype.sum_sum_type]
    rw [show (∑ j : Fin b, W.indicator h (k (e (Sum.inr j)))) = 0 from
      Finset.sum_eq_zero (fun j _ => indicator_of_notMem (hRight j) _), add_zero]
  refine ⟨I, O, ?_, ?_, ?_, ?_⟩
  · intro n k
    change A.value n k = (∑ i, V.indicator h (k i)) + ((∑ i, Vᶜ.indicator h (k i)) + a₀)
    rw [hSum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : k i ∈ V <;> simp [hi]
  · intro n p q
    change (∑ i : Fin (1+n), V.indicator h (Fin.append p q i)) =
      V.indicator h (p 0) + ∑ i : Fin n, V.indicator h (q i)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
  · intro U hU
    let P := (I.spectral completedSectors).P U
    apply newton_hidden_coherent_bandLift c hV P
    intro f g hf hg
    obtain ⟨hfo, hfi, hF⟩ := split_exp c hV hf
    obtain ⟨hgo, hgi, hG⟩ := split_exp c hV hg
    have hfi' : InRegion (base c) (Vᶜ)ᶜ ((base c).F.expVec (V.indicator f)) := by
      simpa only [compl_compl] using hfi
    have hgi' : InRegion (base c) (Vᶜ)ᶜ ((base c).F.expVec (V.indicator g)) := by
      simpa only [compl_compl] using hgi
    have hF' : (base c).F.expVec f = join hV.compl hfi' hfo := by
      rw [hF]
      apply eq_of_coherent (x := base c)
      intro a ha
      rw [join_coherent hV hfo hfi ha, join_coherent hV.compl hfi' hfo ha, mul_comm]
    have hG' : (base c).F.expVec g = join hV.compl hgi' hgo := by
      rw [hG]
      apply eq_of_coherent (x := base c)
      intro a ha
      rw [join_coherent hV hgo hgi ha, join_coherent hV.compl hgi' hgo ha, mul_comm]
    let hx := inRegion_project hgi' I hU
    have hProj : P (join hV.compl hgi' hgo) = join hV.compl hx hgo :=
      join_project_left hV.compl hgi' hgo I hU
        (fun e k _ hRight => hRead (W := V) e k hRight)
    change ⟪(base c).F.expVec f, P ((base c).F.expVec g)⟫_ℂ =
      ⟪(base c).F.expVec (Vᶜ.indicator f), (base c).F.expVec (Vᶜ.indicator g)⟫_ℂ *
        ⟪(base c).F.expVec (V.indicator f), P ((base c).F.expVec (V.indicator g))⟫_ℂ
    rw [hF', hG', hProj]
    exact (join_inner hV.compl hfi' hfo hx hgo).trans (mul_comm _ _)
  · intro U hU K
    let P := (O.spectral completedSectors).P U
    let T := bandLift c hV K
    change T.comp P = P.comp T
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
    rintro _ ⟨v, w, hv, hw, rfl⟩
    obtain ⟨hz, hLift⟩ := bandLift_join hV K hv hw
    obtain ⟨hzProjected, hLiftProjected⟩ := bandLift_join hV K (inRegion_project hv O hU) hw
    have hProject {z : completedHilbert.E} (hz : InRegion (base c) V z) :
        P (join hV hv hz) = join hV (inRegion_project hv O hU) hz :=
      join_project_left hV hv hz O hU fun e k _ hRight =>
        congrArg (fun t : ℝ => t + a₀) (hRead (W := Vᶜ) e k (fun j hj => hj (hRight j)))
    change T (join hV hv hw) = _ at hLift
    change T (join hV (inRegion_project hv O hU) hw) = _ at hLiftProjected
    change T (P (join hV hv hw)) = P (T (join hV hv hw))
    rw [hProject hw, hLift, hLiftProjected, hProject hz]

end QG.Scalar.Dynamics.Radiation
