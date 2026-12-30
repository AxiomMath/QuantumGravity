import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadApproxColumn

/-! Joint-column approximation from four possible cofinal regimes. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false

private theorem broad_eventually_four {a b c d t : ℕ → Prop}
    (h : ∀ᶠ n in atTop, a n ∨ b n ∨ c n ∨ d n)
    (ha : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, a (φ n)) → ∀ᶠ n in atTop, t (φ n))
    (hb : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, b (φ n)) → ∀ᶠ n in atTop, t (φ n))
    (hc : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, c (φ n)) → ∀ᶠ n in atTop, t (φ n))
    (hd : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, d (φ n)) → ∀ᶠ n in atTop, t (φ n)) :
    ∀ᶠ n in atTop, t n := by
  have hCase (P : ℕ → Prop)
      (hP : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, P (φ n)) → ∀ᶠ n in atTop, t (φ n)) :
      ∀ᶠ n in atTop, P n → t n := by
    have hUniform := broad_uniform (ι := Unit) (fun n _ => P n) (fun n _ => t n)
      (fun φ hφ _ hSelected => hP φ hφ hSelected)
    exact hUniform.mono fun _ hn => hn ()
  filter_upwards [h,hCase a ha,hCase b hb,hCase c hc,hCase d hd] with n hn ha' hb' hc' hd'
  exact hn.elim ha' (fun h => h.elim hb' (fun h => h.elim hc' hd'))

/-- Joint approximation follows from its cofinal suppliers on four eventually exhaustive regimes. -/
theorem BroadApproxColumn.cases {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {v : ℕ → H.E}
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop) (a b c d : ℕ → Prop)
    (h : ∀ᶠ n in atTop, a n ∨ b n ∨ c n ∨ d n)
    (ha : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, a (φ n)) → BroadApproxColumn E (L ∘ φ) (v ∘ φ))
    (hb : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, b (φ n)) → BroadApproxColumn E (L ∘ φ) (v ∘ φ))
    (hc : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, c (φ n)) → BroadApproxColumn E (L ∘ φ) (v ∘ φ))
    (hd : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ n, d (φ n)) → BroadApproxColumn E (L ∘ φ) (v ∘ φ)) :
    BroadApproxColumn E L v := by
  have hUniform {t : ℕ → Prop}
      (hPull : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → BroadApproxColumn E (L ∘ φ) (v ∘ φ) →
        ∀ᶠ n in atTop, t (φ n)) : ∀ᶠ n in atTop, t n :=
    broad_eventually_four h
      (fun φ hφ hp => hPull φ hφ (ha φ hφ hp))
      (fun φ hφ hp => hPull φ hφ (hb φ hφ hp))
      (fun φ hφ hp => hPull φ hφ (hc φ hφ hp))
      (fun φ hφ hp => hPull φ hφ (hd φ hφ hp))
  apply (BroadApproxColumn.iff hE hL).2
  constructor
  · intro ξ hξ
    exact hUniform fun φ hφ hv => ((BroadApproxColumn.iff hE (hL.comp hφ)).1 hv).1 ξ hξ
  · intro ξ hξ p hp
    exact hUniform fun φ hφ hv => ((BroadApproxColumn.iff hE (hL.comp hφ)).1 hv).2 ξ hξ p hp

end QG.Scalar.Dynamics.Radiation
