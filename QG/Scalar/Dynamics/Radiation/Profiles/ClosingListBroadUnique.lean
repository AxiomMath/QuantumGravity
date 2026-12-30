import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadParts
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum

/-! Uniqueness of the quadratic remainder and of the finite contact polynomial. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

set_option quotPrecheck false in
local notation "EnergyCore[" c "]" => movingEnergyCore (completedSectors.fock (Constants.hbar c)).energy
local notation "EndE[" c "]" => Module.End ℂ EnergyCore[c]

private theorem stone_graph_unique {H : Hilbert} {U : ℝ → Unitary H H}
    {G G' : Spectrum H} {v u u' : H.E}
    (hG : Stone G U) (hG' : Stone G' U)
    (hu : Graph G.operator v u) (hu' : Graph G'.operator v u') : u = u' :=
  graphUnique hu ((hG.2 v u').mp ((hG'.2 v u').mpr hu'))

theorem BroadLinearPart.unique {c : Constants} {P Q Q' : EndE[c]} {α : ℝ} {g : Amp}
    (h : BroadLinearPart c P Q α g) (h' : BroadLinearPart c P Q' α g) : Q = Q' := by
  apply LinearMap.ext
  intro v
  obtain ⟨G, u, hG, hu, hEq⟩ := h.2 v
  obtain ⟨G', u', hG', hu', hEq'⟩ := h'.2 v
  rw [stone_graph_unique hG hG' hu hu'] at hEq
  have hNonzero : (-1/c.hbar : ℝ) ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hSub := smul_right_injective (M := completedHilbert.E) hNonzero (hEq.trans hEq'.symm)
  exact Subtype.ext (sub_right_inj.mp hSub)

private theorem broad_contractions_unique
    {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f} {T T' Q Q' : EndE[c]}
    (h : BroadContractions C w i hL hf T Q) (h' : BroadContractions C w i hL hf T' Q') :
    T = T' ∧ Q = Q' := by
  obtain ⟨G, hG, hT, hQ⟩ := h
  obtain ⟨G', hG', hT', hQ'⟩ := h'
  exact ⟨LinearMap.ext fun v => Subtype.ext (stone_graph_unique hG hG' (hT v) (hT' v)),
    LinearMap.ext fun v => Subtype.ext ((hQ v).trans (hQ' v).symm)⟩

private theorem profile_additive_unique {H : Hilbert} {S : Sectors H} {c : Constants}
    {L B t : ℝ} {f : Amp} (P P' : NewtonProfileInsertion S c L B t f) :
    P.additive = P'.additive :=
  LinearMap.ext fun v => Subtype.ext (graphUnique (P.additive_graph v) (P'.additive_graph v))

private theorem profile_linear_unique {H : Hilbert} {S : Sectors H} {c : Constants}
    {L B t : ℝ} {f : Amp} (P P' : NewtonProfileInsertion S c L B t f) :
    P.linear = P'.linear :=
  LinearMap.ext fun v => Subtype.ext
    (stone_graph_unique P.stone P'.stone (P.linear_graph v) (P'.linear_graph v))

private theorem broad_taylor_row_unique
    {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {δ a B L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f} {Y Y' : EndE[c]}
    (h : BroadTaylorRow C w i δ a B hL hf Y) (h' : BroadTaylorRow C w i δ a B hL hf Y') :
    Y = Y' := by
  obtain ⟨T, Q, hC, P, V, hY⟩ := h
  obtain ⟨T', Q', hC', P', V', hY'⟩ := h'
  obtain ⟨hT, hQ⟩ := broad_contractions_unique hC hC'
  rw [hY, hY', hT, hQ, profile_linear_unique P P', profile_linear_unique V V',
    profile_additive_unique P P', profile_additive_unique V V']

private theorem broad_low_row_unique
    {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f} {Y Y' : EndE[c]}
    (h : BroadLowRow C w i hL hf Y) (h' : BroadLowRow C w i hL hf Y') :
    Y = Y' := by
  obtain ⟨T, Q, hC, hY⟩ := h
  obtain ⟨T', Q', hC', hY'⟩ := h'
  obtain ⟨hT, hQ⟩ := broad_contractions_unique hC hC'
  rw [hY, hY', hT, hQ]

theorem BroadContactSum.unique
    {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ} {j : ℕ} {b : Bool} {l : ℝ} {hl : 1 ≤ l} {f : Amp} {hf : Amplitude f}
    {P P' : EndE[c]}
    (h : BroadContactSum C w δ a j b hl hf P) (h' : BroadContactSum C w δ a j b hl hf P') :
    P = P' := by
  obtain ⟨I, hI, T, Q, hT, hQ, hP⟩ := h
  obtain ⟨I', hI', T', Q', hT', hQ', hP'⟩ := h'
  have hIndices : I = I' := Finset.ext fun i => (hI i).trans (hI' i).symm
  subst I'
  rw [hP, hP']
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi => broad_taylor_row_unique (hT i hi) (hT' i hi))
    (Finset.sum_congr rfl fun i hi => broad_low_row_unique (hQ i hi) (hQ' i hi))

end QG.Scalar.Dynamics.Radiation
