import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad

/-! The sequential broad estimates imply uniform bounds from a single
finite incident graph order for each requested estimate. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants}

def BroadInputs (x : Realized c) (L R D : ℕ → ℝ) (v : ℕ → x.H.E) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ (L n)^(41/100:ℝ) ∧ ‖v n‖ ≤ D n) ∧
    ∀ m : ℕ, ∀ᶠ n in atTop, x.F.energy.graphBound m (v n) (2*D n*(R n)^m)

theorem broad_diagonal (x : Realized c) (L : ℕ → ℝ)
    (P : ℕ → ℝ → ℝ → x.H.E → Prop)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v : ℕ → x.H.E,
      BroadInputs x (L ∘ φ) R D v → ∀ᶠ n in atTop, P (φ n) (R n) (D n) (v n))
    (b : ℕ) : ∃ k : ℕ, b ≤ k ∧ ∀ᶠ n in atTop, ∀ {R : ℝ},
      1 ≤ R → R ≤ (L n)^(41/100:ℝ) → ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D →
      x.F.energy.graphBound k v (D*R^k) → P n R D v := by
  classical
  by_contra hNot
  have hFailure (j : ℕ) : ∃ n ≥ j, ∃ (R D : ℝ) (v : x.H.E),
      1 ≤ R ∧ R ≤ (L n)^(41/100:ℝ) ∧ ‖v‖ ≤ D ∧
        x.F.energy.graphBound ((b+j:ℕ):ℝ) v (D*R^(b+j)) ∧ ¬ P n R D v := by
    have hNo : ¬ ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ (L n)^(41/100:ℝ) →
        ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D →
        x.F.energy.graphBound ((b+j:ℕ):ℝ) v (D*R^(b+j)) → P n R D v :=
      fun hn => hNot ⟨b+j, Nat.le_add_right _ _, hn⟩
    obtain ⟨n, hnj, hn⟩ := frequently_atTop.mp (not_eventually.mp hNo) j
    push Not at hn
    obtain ⟨R, hR, hRange, v, D, hD, hGraph, hP⟩ := hn
    exact ⟨n, hnj, R, D, v, hR, hRange, hD, hGraph, hP⟩
  choose φ hφ R D v hR hRange hD hGraph hP using hFailure
  have hφTop : Tendsto φ atTop atTop := tendsto_atTop.mpr fun j =>
    (eventually_ge_atTop j).mono fun n hn => hn.trans (hφ n)
  have hInput : BroadInputs x (L ∘ φ) R D v := by
    refine ⟨Eventually.of_forall fun j => ⟨hR j, hRange j, hD j⟩, ?_⟩
    intro m
    filter_upwards [eventually_ge_atTop m] with j hj
    have hm : m ≤ b+j := by omega
    have hBound := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive
      (N := b+j) (p := (m:ℝ)) (hR j) (hD j) (hGraph j) (Nat.cast_nonneg m) (by exact_mod_cast hm)
    rwa [Real.rpow_natCast] at hBound
  obtain ⟨j, hj⟩ := (h φ hφTop R D v hInput).exists
  exact hP j hj

/-- Leading graph transport and the actual norm error along every cofinal
sequence of admissible input columns. -/
def BroadSteps (x : Realized c) (L : ℕ → ℝ) (U V : ℕ → Unitary x.H x.H) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v : ℕ → x.H.E,
    BroadInputs x (L ∘ φ) R D v →
    (∀ m : ℕ, 1 ≤ m → ∀ ξ > (0:ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound m (V (φ n) (v n)) ((L (φ n))^ξ*D n*(R n)^m)) ∧
    (∀ ξ > (0:ℝ), ∀ᶠ n in atTop,
      ‖U (φ n) (v n)-V (φ n) (v n)‖ ≤ (L (φ n))^(-93/100+ξ:ℝ)*(R n)^(3/2:ℝ)*D n)

theorem BroadSteps.comparison {x : Realized c} {L : ℕ → ℝ}
    {U V : ℕ → Unitary x.H x.H} (h : BroadSteps x L U V) : BroadComparison x L U V := by
  constructor
  · intro m hm ξ hξ
    exact broad_diagonal x L (fun n R D v => x.F.energy.graphBound m (V n v) ((L n)^ξ*D*R^m))
      (fun φ hφ R D v hv => (h φ hφ R D v hv).1 m hm ξ hξ) m
  · intro ξ hξ
    exact broad_diagonal x L (fun n R D v => ‖U n v - V n v‖ ≤ (L n)^(-93/100+ξ:ℝ)*R^(3/2:ℝ)*D)
      (fun φ hφ R D v hv => (h φ hφ R D v hv).2 ξ hξ) 1

end QG.Scalar.Dynamics.Radiation
