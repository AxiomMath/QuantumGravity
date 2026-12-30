import QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

/-! Graph estimates for successive insertions of the centered square. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_square_graph responseSquareMoment_one
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

variable {H : Hilbert} {c : Constants} (S : Sectors H)

/-- The diagonal insertion loses two shifted cut-energy powers at every
    real nonnegative output order. -/
theorem response_square_diagonal_lift (p : ℝ) (hp : 0 ≤ p) {v u : H.E}
    (hu : Graph ((S.fock c.hbar).energy.power (p + 2)) v u) :
    ∃ d, Graph (responseSquareSpectrum S).operator v d ∧
      (S.fock c.hbar).energy.graphBound p d ((c.hbar ^ 2)⁻¹ * ‖u‖) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨w, hw, hwu⟩ := (powerAdd hE p (by norm_num : (0 : ℝ) ≤ 2) _ _).mp hu
  obtain ⟨d', hd', hnorm⟩ := response_square_graph S hwu
  obtain ⟨u', hu', _⟩ := powerMono hE (show 2 ≤ p + 2 by linarith) hu
  obtain ⟨d, hd, _⟩ := response_square_graph S hu'
  refine ⟨d, hd, d', ?_, hnorm⟩
  have h₁ := (responseSquareObservable.spectral_graph S freqMeas v d).mp hd
  have h₂ := (responseSquareObservable.spectral_graph S freqMeas w d').mp hd'
  refine (S.energy_graph (powerMeas p) d d').mpr fun n => ?_
  filter_upwards [h₁ n, h₂ n, (S.energy_graph (powerMeas p) v w).mp hw n] with k hk₁ hk₂ hk₃
  rw [hk₂, hk₃, hk₁, smul_comm]

/-- The ordinary linear insertion loses one shifted cut-energy power at
    integer output orders, with a coefficient linear in the weighted label norm. -/
theorem response_square_linear_lift (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∀ {v u : H.E}, Graph ((S.fock c.hbar).energy.power ((m : ℝ) + 1)) v u →
      ∃ z, Graph X.operator v z ∧ (S.fock c.hbar).energy.graphBound m z
        (C * normAmp (weightAmp (labelWeight (m + 1)) g) * ‖u‖) := by
  let E := (S.fock c.hbar).energy
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hreal⟩ := response_ordinary_linear_graph (c := c) S m
  refine ⟨C, hC, fun {g} hg hw {X} hX {v u} hu => ?_⟩
  obtain ⟨T, U, _, _, hU, _, hT, hTU, _⟩ := hreal hg hw hX
  have hv := (Removal.graphInverse_iff hE (m+1) v u).mp (by simpa using hu)
  rw [Nat.add_comm, Removal.graphInverse_add hE] at hv
  refine ⟨T (Removal.graphInverse E m u), hv ▸ hT _, U u, ?_, ?_⟩
  · rw [hTU]
    exact (Removal.graphInverse_iff hE m _ _).mpr rfl
  · exact (U.le_opNorm u).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))

/-- Any fixed sequence of diagonal and linear insertions is bounded from the
    graph whose order is the sum of the losses. Addition is implemented on
    the actual graph values, including the intermediate vectors. -/
theorem response_square_mixed_iteration (E A : Spectrum H)
    (U : Unitary H H) (center : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ₂ : ℓ ≤ 2)
    (D F : ℝ) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (N : ℕ)
    (hStep : ∀ (p : ℝ), 0 ≤ p → p ≤ 2 * (N : ℝ) → ∀ {v u w : H.E},
      Graph (E.power (p+2)) v u → Graph (E.power (p+ℓ)) v w →
      ∃ z, Graph (A.mult fun e => ((e-center : ℝ) : ℂ)) (U v) (U z) ∧
        E.graphBound p z (D * ‖u‖ + F * ‖w‖))
    (r : ℝ) (hr : 1 ≤ r)
    {v : H.E} (B : ℝ) (hB : 0 ≤ B)
    (hInit : ∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)), E.graphBound p v (B * r^p)) :
    ∃ z, Graph (A.mult fun e => (((e-center)^N : ℝ) : ℂ)) (U v) (U z) ∧
      ‖z‖ ≤ B * (D * r^2 + F * r^ℓ)^N := by
  let f : ℝ → ℂ := fun e => ((e-center : ℝ) : ℂ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hR : 0 ≤ D * r^2 + F * r^ℓ := by positivity
  have hIter : ∀ n : ℕ, n ≤ N → ∀ (v : H.E) B, 0 ≤ B →
      (∀ p ∈ Set.Icc (0 : ℝ) (2 * (n : ℝ)), E.graphBound p v (B * r^p)) →
      ∃ z, iteratedGraph (A.mult f) n (U v) (U z) ∧
        E.graphBound 0 z (B * (D * r^2 + F * r^ℓ)^n) := by
    intro n
    induction n with
    | zero =>
      intro _ v B _ h
      refine ⟨v, rfl, ?_⟩
      simpa using h 0 (by simp)
    | succ n ih =>
      intro hn v B hB h
      have ht : ∀ p ∈ Set.Icc (0 : ℝ) (2 * (n : ℝ)),
          ∃ z, Graph (A.mult f) (U v) (U z) ∧
            E.graphBound p z ((B * (D * r^2 + F * r^ℓ)) * r^p) := by
        intro p hp
        obtain ⟨u, hu, hnu⟩ := h (p+2) ⟨by linarith [hp.1], by
          push_cast
          linarith [hp.2]⟩
        obtain ⟨w, hw, hnw⟩ := h (p+ℓ) ⟨by linarith [hp.1], by
          push_cast
          linarith [hp.2]⟩
        obtain ⟨z, hz, a, ha, hna⟩ := hStep p hp.1 (hp.2.trans (by gcongr; omega)) hu hw
        refine ⟨z, hz, a, ha, hna.trans ?_⟩
        calc
          _ ≤ D * (B * r^(p+2)) + F * (B * r^(p+ℓ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hnu hD) (mul_le_mul_of_nonneg_left hnw hF)
          _ = _ := by
            rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith),
              show r ^ (2 : ℝ) = r ^ (2 : ℕ) by exact Real.rpow_natCast r 2]
            ring
      obtain ⟨z, hz, _⟩ := ht 0 ⟨le_rfl, by positivity⟩
      obtain ⟨a, ha, han⟩ := ih (by omega) z (B * (D * r^2 + F * r^ℓ)) (mul_nonneg hB hR) fun p hp => by
        obtain ⟨z', hz', hz'p⟩ := ht p hp
        have he := U.injective (graphUnique hz' hz)
        exact he ▸ hz'p
      refine ⟨a, ⟨U z, hz, ha⟩, ?_⟩
      simpa only [pow_succ', ← mul_assoc] using han
  obtain ⟨z, hz, a, ha, han⟩ := hIter N le_rfl v B hB hInit
  rw [powerZero] at ha
  refine ⟨z, ?_, ha.symm ▸ han⟩
  · simpa only [f, Pi.pow_def, Complex.ofReal_pow] using
      (iteratedGraph_iff A hf N (U v) (U z)).mp hz


end QG.Scalar.Fields
