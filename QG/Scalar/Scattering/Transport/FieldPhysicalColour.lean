import QG.Scalar.Scattering.DatedPackets.FieldColourAction
import QG.Scalar.Scattering.Transport.FieldContactSupport
import QG.Scalar.Scattering.Transport.FieldContactWindow
import QG.Scalar.Scattering.Products.PoleRotation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPrice

/-! The two groups in the installed splitting rotation act separately
on every finite family of flying labels. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {x : Realized c} {N : ℕ}
  (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
  (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
  (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)

include hF hρ hρ₀ hρ₁

set_option maxHeartbeats 500000 in
/-- The contact limits with both signs give the join rule on the actual
unaveraged energy window. The adjoints of both attachments stay clipped. -/
theorem fieldJoinRule_window {s ℓ D : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (cap : ℕ) (F : ℕ → ℝ) (hCoeff : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (U : Op x.H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    FieldJoinRule x S D (U + U.adjoint) := by
  intro r q L hL u v z hu hv eu ev eJ ez hz
  obtain ⟨ha, hb⟩ := fieldContactWindow_tendsto C c R hρ hρ₀ hρ₁ hs hℓ I hI S hD
    cap F hCoeff hCap U hU hL (hu.dispersed hF) (hv.dispersed hF) hz (by
      rw [← hF]
      exact fun t => ⟨eu t, ev t, eJ t, ez t,
        fieldAttach_adjoint_energy S hF D L (v t) (ez t),
        fieldAttach_adjoint_energy S hF D L (u t) (ez t)⟩)
  have h := ha.add hb
  rw [add_zero] at h
  have hsum (a b : x.H.E) :
      ⟪a, (U + U.adjoint) b⟫_ℂ = ⟪a, U b⟫_ℂ + star ⟪b, U a⟫_ℂ := by
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (_ + ·) (inner_conj_symm _ _).symm
  refine h.congr fun t => ?_
  dsimp only [fieldJoinError]
  rw [inner_sub_right, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left (fieldAttach S L (v t)),
    ← ContinuousLinearMap.adjoint_inner_left (fieldAttach S L (u t))]
  simp only [hsum]
  abel

/-- The two physical limits in a rotation determine its action on
products, including the physical time convention on each colour. -/
theorem SplittingWindows.Rotation.fieldGroupAction {w : SplittingWindows N c}
    (hd : 25 ≤ w.d) {Z : Unitary x.H x.H} (hZ : w.Rotation C R ρ S Z)
    (n : ℕ) (out : Bool) : FieldGroupAction (x := x) S n out Z := by
  obtain ⟨U, W, V, hU, hW, hV, rfl⟩ := hZ
  have hAct (i : Fin 2) : FieldGroupAction (x := x) S n out (V i 1) := by
    obtain ⟨U', hU', W', V', _, hW', _, _, _, hAgree, hV', _, _⟩ :=
      wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd w.J w.stage
        w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
    have hEqU : U' = U i := by
      funext j k
      apply ContinuousLinearMap.ext
      intro v
      exact ext_inner_left ℂ fun u => (hU' j k u v).trans (hU i j k u v).symm
    subst U'
    have hEqW (M : ℕ) (t : ℝ) (u : x.H.E) : W i M t u = W' M t u :=
      tendsto_nhds_unique (hW i M t u) (hW' M t u)
    have hEqV (t : ℝ) (u : x.H.E) : V i t u = V' t u :=
      tendsto_nhds_unique ((hV i u).tendsto_at t)
        (((hV' u).tendsto_at t).congr fun M => (hEqW M (-t/c.hbar) u).symm)
    refine fieldColourAction_of_shells S hF C R hρ hρ₀ hρ₁ hd w.J w.stage
      w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
      (U i) (hU i) (W i) (V i) (hW i) ?_ ?_ n out 1
    · intro M t u hu
      rw [hEqV, hEqW, hAgree M t u hu]
    · intro j k
      have hr : 1 ≤ (2 : ℝ)^(w.d+k) := one_le_pow₀ (by norm_num)
      have hℓ := (wickVertexDyadic_stagePrice hr (w.stage k).1 (w.stage k).2).1
      have hD : 0 ≤ (2*w.C₁+1)*((j : ℝ)+1) :=
        mul_nonneg (by linarith [w.energy, c.quantum]) (by positivity)
      exact fieldJoinRule_window S hF C R hρ hρ₀ hρ₁ (zero_lt_one.trans_le hr) hℓ hD
        (w.I k) (w.meets k) (w.cap k) (w.F k) (w.bounded k) (w.cutoff k) _ (hU i j k)
  exact (hAct 0).trans (hAct 1)

end QG.Scalar.Scattering
