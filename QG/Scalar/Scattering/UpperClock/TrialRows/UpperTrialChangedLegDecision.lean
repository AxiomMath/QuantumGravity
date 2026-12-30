import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinSupport

/-! A shell decision is preserved by a measured Wick row when its changed
legs preserve the decision with both spectator lists held fixed. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private TrialChangedSpectators from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

section Support

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private theorem spatialTrialActiveSpinRow_decision_ae (t : ℝ)
    {I : Set (S × Shell (n+2))} {O : Set (S × Shell (m+1))}
    (u v : TrialActiveSpinL2 τ (n+2))
    (hu : ∀ᵐ z ∂τ.prod (volume : Measure (Shell (n+2))), u z = if z ∈ I then v z else 0)
    (hIO : ∀ s k l d e, K d e (k,l) ≠ 0 → ((s,l) ∈ I ↔ (s,k) ∈ O)) :
    let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))), T u z = if z ∈ O then T v z else 0 := by
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  have hU : ∀ᵐ z ∂τ.prod (volume : Measure (Shell (n+2))), z ∉ I → u z = 0 :=
    hu.mono fun _ h hn => h.trans (ite_eq_right hn)
  have hV : ∀ᵐ z ∂τ.prod (volume : Measure (Shell (n+2))), z ∉ Iᶜ → (v-u) z = 0 := by
    filter_upwards [hu, Lp.coeFn_sub v u] with z hz hs hn
    have hi : z ∈ I := not_not.mp hn
    rw [hs]
    change v z - u z = 0
    rw [hz, ite_eq_left hi, sub_self]
  have hOut := spatialTrialActiveSpinRow_support_ae c τ hE hR hmK hC hK t u hU
    (fun s k l d e hkin => (hIO s k l d e hkin).mp)
  have hComp := spatialTrialActiveSpinRow_support_ae c τ hE hR hmK hC hK t
    (I := Iᶜ) (O := Oᶜ) (v-u) hV
    (fun s k l d e hkin => mt (hIO s k l d e hkin).mpr)
  change ∀ᵐ z ∂τ.prod (volume : Measure (Shell (m+1))), T u z = if z ∈ O then T v z else 0
  rw [map_sub] at hComp
  filter_upwards [hOut, hComp, Lp.coeFn_sub (T v) (T u)] with z hz hc hs
  by_cases h : z ∈ O
  · rw [ite_eq_left h]
    have hv := hc (show z ∉ Oᶜ from fun hn => hn h)
    rw [hs] at hv
    exact (sub_eq_zero.mp hv).symm
  · exact (hz h).trans (ite_eq_right h).symm

end Support

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 750000 in
/-- A self-adjoint physical shell decision passes through one Wick slice
if the kernel preserves membership for every pair of changed-leg lists. -/
theorem trialAnnularCartesianSlice_shellDecision (s d : ℕ) (r : ℝ)
    {E : TrialChangedSpectators s d → ℝ} (hE : Measurable E) (t : ℝ)
    (Q : Op x.H) (hQ : IsSelfAdjoint Q) (D : ∀ j, Set (Shell j))
    (hD : ∀ j v, x.F.wave j (Q v) =ᵐ[volume] fun k => if k ∈ D j then x.F.wave j v k else 0)
    (hIO : ∀ (u : Shell s) (v : Shell d) k l a b, K a b (k,l) ≠ 0 →
      (Fin.append (Fin.append u l) v ∈ D (s+(n+2)+d) ↔
       Fin.append (Fin.append u k) v ∈ D (s+(m+1)+d))) :
    Commute (trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV
        (spatialTrialActiveSpinRow c (trialChangedLegSpectators (trialAnnularSpectators V d) s)
          hE hR hmK hC hK t))) Q := by
  let τ := trialChangedLegSpectators (trialAnnularSpectators V d) s
  let A (j : ℕ) := (trialAnnularChangedLegMap s d hV j).comp
    (trialAnnularFockLabelledInput x.F hV (s+j) d)
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK t
  let B (j : ℕ) : Set (TrialChangedSpectators s d × Shell j) :=
    {z | Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1 ∈ D (s+j+d)}
  let U := (A (m+1)).adjoint.comp (T.comp (A (n+2)))
  have hAux (j : ℕ) (v : x.H.E) : ∀ᵐ z ∂τ.prod (volume : Measure (Shell j)),
      A j (Q v) z = if z ∈ B j then A j v z else 0 :=
    trialAnnularChangedLegInput_decision_ae x hV Q D hD s d j v
  have h : Commute U Q := by
    ext v : 1
    change U (Q v) = Q (U v)
    apply ext_inner_left ℂ
    intro w
    have hqw : ⟪w, Q (U v)⟫_ℂ = ⟪Q w, U v⟫_ℂ := by
      simpa only [hQ.adjoint_eq] using Q.adjoint_inner_right w (U v)
    rw [hqw]
    change ⟪w, (A (m+1)).adjoint (T (A (n+2) (Q v)))⟫_ℂ =
      ⟪Q w, (A (m+1)).adjoint (T (A (n+2) v))⟫_ℂ
    rw [(A (m+1)).adjoint_inner_right, (A (m+1)).adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    have hT := spatialTrialActiveSpinRow_decision_ae c τ hE hR hmK hC hK t
      (O := B (m+1)) (A (n+2) (Q v)) (A (n+2) v) (hAux (n+2) v)
      (fun z k l a b hne => hIO z.1.2 z.1.1.1 k l a b hne)
    filter_upwards [hT, hAux (m+1) w] with z hz hw
    change ⟪A (m+1) w z, T (A (n+2) (Q v)) z⟫_ℂ =
      ⟪A (m+1) (Q w) z, T (A (n+2) v) z⟫_ℂ
    change T (A (n+2) (Q v)) z = _ at hz
    rw [hz, hw]
    split_ifs <;> first | rfl | simp only [inner_zero_left, inner_zero_right]
  have hSlice : trialAnnularFockSlice x.F hV (m+1) (n+2) s d r
      (trialAnnularChangedLegRow s d (m+1) (n+2) hV T) =
      (trialDividedLadderFactor r (m+1) (n+2) s : ℂ) • U := by
    simp only [trialAnnularFockSlice, trialAnnularChangedLegRow, compressRow, U, A,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hSlice]
  exact h.smul_left _

end QG.Scalar.Scattering
