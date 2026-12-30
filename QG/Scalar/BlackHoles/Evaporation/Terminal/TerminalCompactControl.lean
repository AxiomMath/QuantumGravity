import QG.Canonical.BlackHoles.CompactModes

/-! The ordinary terminal transport and the two marked phases use the
same original number graph in the compact-mode control. -/

noncomputable section

open QG.ScalarModel QG.Canonical.CompactModes

namespace QG.Scalar.Evaporation.TerminalCompactControl

variable {c : Constants} {x : Realized c}

/-- For a unitary, the two signed differences have the same norm on
the original vector. -/
theorem symm_sub_norm {H : Hilbert} (U : Unitary H H) (v : H.E) :
    ‖U.symm v - v‖ = ‖U v - v‖ := by
  rw [← U.norm_map (U.symm v - v), map_sub, U.apply_symm_apply, norm_sub_rev]

/-- The physical shell comparison uses the ordinary transport followed
by the full marked phase and the inverse of its local projection. -/
def compactTransport (U P Q : Unitary x.H x.H) : Unitary x.H x.H :=
  (U.trans P).trans Q.symm

theorem compactTransport_error (U P Q : Unitary x.H x.H) (v : x.H.E) :
    ‖compactTransport U P Q v - v‖ ≤ ‖U v - v‖ + ‖P v - Q v‖ := by
  rw [← Q.norm_map (compactTransport U P Q v - v), map_sub]
  change ‖Q (Q.symm (P (U v))) - Q v‖ ≤ _
  rw [Q.apply_symm_apply]
  calc
    ‖P (U v) - Q v‖ ≤ ‖P (U v) - P v‖ + ‖P v - Q v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [← map_sub, P.norm_map]

/-- Construct the canonical compact-list change of coordinates from
the two errors measured on the same ordinary number graph. -/
def control (U P Q : Unitary x.H x.H) {δ₀ δ₁ : ℝ}
    (hU : ∀ v K, numberGraph x v K → ‖U v - v‖ ≤ δ₀ * K)
    (hP : ∀ v K, numberGraph x v K → ‖P v - Q v‖ ≤ δ₁ * K) :
    Control x (δ₀ + δ₁) where
  V := compactTransport U P Q
  close v K hv := by
    have h := (compactTransport_error U P Q v).trans (add_le_add (hU v K hv) (hP v K hv))
    rw [← add_mul] at h
    exact ⟨h, (symm_sub_norm _ _).le.trans h⟩

end QG.Scalar.Evaporation.TerminalCompactControl
