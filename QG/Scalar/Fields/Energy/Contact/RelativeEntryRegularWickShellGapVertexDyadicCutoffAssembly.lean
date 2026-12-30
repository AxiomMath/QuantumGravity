import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBandedSum

/-! Convert a local inverse on the support of a shell into the actual
relative commutator of the globally bounded graph cutoff. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition

/-- Spectral events commute with every bounded multiplier of the same spectrum. -/
theorem wickVertexDyadic_event_multiplier {H : Hilbert} (E : Spectrum H)
    {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℂ} (hg : IsBoundedBorel g) (v : H.E) :
    E.P s (E.bounded g v) = E.bounded g (E.P s v) := by
  rw [← boundedInd E hs, boundedMul E (indBB hs) hg, boundedMul E hg (indBB hs), mul_comm]

/-- Each cutoff inverse is needed only on the shell support. The zero
blocks are those of the original shell since every projection commutes
with the two graph multipliers. -/
theorem wickVertexDyadic_relativeCut_of_band {H : Hilbert} {ι : Type*}
    (s : Finset ι) (P : ι → Op H) (T B Q D R : Op H)
    (hD : D.adjoint = D)
    (hQD : ∀ x : H.E, Q (D x) = D (Q x))
    (hQR : ∀ x : H.E, Q (R x) = R (Q x))
    (hPD : ∀ i ∈ s, ∀ x : H.E, P i (D x) = D (P i x))
    (hPR : ∀ i ∈ s, ∀ x : H.E, P i (R x) = R (P i x))
    (hInv : ∀ x : H.E, Q (R (D x)) = Q x)
    (hRep : ∀ x : H.E, ∑ i ∈ s, P i x = Q x)
    (hFull : ∀ x y : H.E, ⟪x, T y⟫_ℂ = ⟪Q x, T (Q y)⟫_ℂ)
    (hBessel : ∀ x : H.E, ∑ i ∈ s, ‖B (P i x)‖ ^ 2 ≤ ‖B x‖ ^ 2)
    (edge : ι → ι → Prop) (L : ℕ)
    (hRow : ∀ i ∈ s, (s.filter (edge i)).card ≤ L)
    (hCol : ∀ j ∈ s, (s.filter (fun i => edge i j)).card ≤ L)
    {C : ℝ} (hC : 0 ≤ C)
    (hZero : ∀ i ∈ s, ∀ j ∈ s, ¬edge i j → ∀ x y : H.E, ⟪P i x, T (P j y)⟫_ℂ = 0)
    (hBlock : ∀ i ∈ s, ∀ j ∈ s, edge i j → ∀ x y : H.E,
      ‖⟪P i x, D (T (R (P j y))) - T (P j y)⟫_ℂ‖ ≤ C * (‖B (P i x)‖ * ‖B (P j y)‖))
    (x y : H.E) : ‖⟪x, D (T y) - T (D y)⟫_ℂ‖ ≤ ((L : ℝ) * C) * (‖B x‖ * ‖B (D y)‖) := by
  let Z := D.comp (T.comp R) - T
  have hZ (u v : H.E) : ⟪u, Z v⟫_ℂ = ⟪D u, T (R v)⟫_ℂ - ⟪u, T v⟫_ℂ := by
    change ⟪u, D (T (R v)) - T v⟫_ℂ = _
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hD]
  have hZFull (u v : H.E) : ⟪u, Z v⟫_ℂ = ⟪Q u, Z (Q v)⟫_ℂ := by
    rw [hZ, hZ, hFull (D u) (R v), hFull u v, hQD, hQR]
  have hZZero (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : ¬edge i j)
      (u v : H.E) : ⟪P i u, Z (P j v)⟫_ℂ = 0 := by
    rw [hZ, ← hPD i hi u, ← hPR j hj v, hZero i hi j hj hij, hZero i hi j hj hij, sub_zero]
  have hTransfer : ⟪x, D (T y) - T (D y)⟫_ℂ = ⟪x, Z (D y)⟫_ℂ := by
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hD, hZ,
      hFull (D x) (R (D y)), hInv, ← hFull]
  rw [hTransfer]
  exact wickVertexDyadic_bandedForm s P Z B Q hRep hZFull hBessel edge L hRow hCol hC hZZero
    (fun i hi j hj he u v => hBlock i hi j hj he u v) x (D y)

/-- The reciprocal can be extended as a bounded symbol away from the
support window. Multiplying by the cutoff recovers the window exactly. -/
theorem wickVertexDyadic_event_inverse {H : Hilbert} (E : Spectrum H)
    {s : Set ℝ} (hs : MeasurableSet s) {g r : ℝ → ℂ}
    (hg : IsBoundedBorel g) (hr : IsBoundedBorel r)
    (h : ∀ x ∈ s, r x * g x = 1) (u : H.E) :
    E.P s (E.bounded r (E.bounded g u)) = E.P s u := by
  rw [← boundedInd E hs, boundedMul E hr hg, boundedMul E (indBB hs) (bbMul hr hg)]
  congr 2
  ext x
  by_cases hx : x ∈ s <;> simp [ind, hx, h]

end QG.Scalar.Fields
