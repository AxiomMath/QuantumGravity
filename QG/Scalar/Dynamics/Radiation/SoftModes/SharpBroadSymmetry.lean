import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum

/-! Symmetry of the contracted and Taylor contacts on the common energy core. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

section Algebra

variable {H : Hilbert} {E : Spectrum H}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

theorem broad_graph_symmetric {A : Spectrum H} {T : EndE}
    (h : ∀ v, Graph A.operator v.1 (T v).1) : LinearMap.IsSymmetric T :=
  fun u v => symmetricPair (symmetricOfSelfAdjoint (A.real id measurable_id)) (h u) (h v)

private theorem broad_real_smul_symmetric (s : ℝ) {T : EndE} (h : LinearMap.IsSymmetric T) :
    LinearMap.IsSymmetric ((s : ℂ) • T) :=
  h.smul (Complex.conj_ofReal s)

private theorem broad_square_symmetric {T : EndE} (h : LinearMap.IsSymmetric T) :
    LinearMap.IsSymmetric (T*T) := by
  intro u v
  change ⟪T (T u), v⟫_ℂ = ⟪u, T (T v)⟫_ℂ
  rw [h (T u) v, h u (T v)]

private theorem broad_anticommutator_symmetric {T S : EndE}
    (hT : LinearMap.IsSymmetric T) (hS : LinearMap.IsSymmetric S) :
    LinearMap.IsSymmetric (T*S + S*T) := by
  intro u v
  change ⟪T (S u) + S (T u), v⟫_ℂ = ⟪u, T (S v) + S (T v)⟫_ℂ
  rw [inner_add_left, inner_add_right, hT (S u) v, hS (T u) v, hS u (T v), hT u (S v),
    add_comm]

theorem broad_second_symmetric (φ α : ℝ) {B D W Q : EndE}
    (hB : LinearMap.IsSymmetric B) (hD : LinearMap.IsSymmetric D)
    (hW : LinearMap.IsSymmetric W) (hQ : LinearMap.IsSymmetric Q) :
    LinearMap.IsSymmetric (newtonCubicSecond φ α B D W Q) :=
  ((broad_real_smul_symmetric (φ^2) hQ).add
    (broad_real_smul_symmetric φ (broad_anticommutator_symmetric hB hW))).add
    (broad_real_smul_symmetric α
      ((broad_square_symmetric hB).add (broad_real_smul_symmetric (2*φ) hD)))

private theorem broad_contracted_symmetric (L α : ℝ) {W Q : EndE}
    (hW : LinearMap.IsSymmetric W) (hQ : LinearMap.IsSymmetric Q) :
    LinearMap.IsSymmetric (broadContracted L α W Q) :=
  ((broad_real_smul_symmetric (L^2*α) LinearMap.IsSymmetric.one).add
    (broad_real_smul_symmetric L hW)).add hQ

private theorem broad_first_symmetric (φ α : ℝ) {B W : EndE}
    (hB : LinearMap.IsSymmetric B) (hW : LinearMap.IsSymmetric W) :
    LinearMap.IsSymmetric (newtonCubicFirst φ α B W) :=
  (broad_real_smul_symmetric (2*φ*α) hB).add (broad_real_smul_symmetric (φ^2) hW)

private theorem broad_profile_first_symmetric (χ ψ : ℝ → ℝ) (x z : ℝ) {R S : EndE}
    (hR : LinearMap.IsSymmetric R) (hS : LinearMap.IsSymmetric S) :
    LinearMap.IsSymmetric (broadProfileFirst χ ψ x z R S) := by
  simp only [broadProfileFirst, newtonProfileConstantCoefficient, newtonProfileLinearCoefficient,
    smul_mul_smul_comm, one_mul, mul_one, ← Complex.ofReal_mul]
  exact (broad_real_smul_symmetric _ hS).add (broad_real_smul_symmetric _ hR)

private theorem broad_profile_quadratic_symmetric (χ : ℝ → ℝ) (x : ℝ) {A R : EndE}
    (hA : LinearMap.IsSymmetric A) (hR : LinearMap.IsSymmetric R) :
    LinearMap.IsSymmetric (newtonProfileQuadraticCoefficient χ x A R) :=
  (broad_real_smul_symmetric _ hA).add
    (broad_real_smul_symmetric _ (broad_square_symmetric hR))

private theorem broad_profile_second_symmetric (χ ψ : ℝ → ℝ) (x z : ℝ) {A R B S : EndE}
    (hA : LinearMap.IsSymmetric A) (hR : LinearMap.IsSymmetric R)
    (hB : LinearMap.IsSymmetric B) (hS : LinearMap.IsSymmetric S)
    (hRS : LinearMap.IsSymmetric (R*S)) :
    LinearMap.IsSymmetric (broadProfileSecond χ ψ x z A R B S) := by
  unfold broadProfileSecond newtonProfileConstantCoefficient newtonProfileLinearCoefficient
  rw [smul_mul_assoc, one_mul, smul_mul_smul_comm, mul_smul_comm, mul_one, ← Complex.ofReal_mul]
  exact ((broad_real_smul_symmetric _ (broad_profile_quadratic_symmetric ψ z hB hS)).add
    (broad_real_smul_symmetric _ hRS)).add
    (broad_real_smul_symmetric _ (broad_profile_quadratic_symmetric χ x hA hR))

end Algebra

/-- Real weights of a common centre produce commuting ordinary displacements. -/
private theorem broad_weighted_displacement_commute {H : Hilbert} (S : Sectors H) {f : Amp}
    {p q : Space3 → ℝ} (hp : Amplitude (weightAmp p f)) (hq : Amplitude (weightAmp q f))
    (s t : ℝ) (v : H.E) :
    S.displacement (s • (Complex.I • weightAmp p f))
        (S.displacement (t • (Complex.I • weightAmp q f)) v) =
      S.displacement (t • (Complex.I • weightAmp q f))
        (S.displacement (s • (Complex.I • weightAmp p f)) v) := by
  have hWeights : pairAmp (weightAmp p f) (weightAmp q f) =
      pairAmp (weightAmp q f) (weightAmp p f) := by
    rw [pair_move_weight p, pair_move_weight q]
    congr 1
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  let g : Amp := s • (Complex.I • weightAmp p f)
  let h : Amp := t • (Complex.I • weightAmp q f)
  have hPair : pairAmp g h = pairAmp h g := by
    change pairAmp ((s : ℂ) • (Complex.I • weightAmp p f))
      ((t : ℂ) • (Complex.I • weightAmp q f)) = pairAmp ((t : ℂ) • (Complex.I • weightAmp q f))
      ((s : ℂ) • (Complex.I • weightAmp p f))
    simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, hWeights]
    ring
  change S.displacement g (S.displacement h v) = S.displacement h (S.displacement g v)
  have hg : Amplitude g := line_valid (amplitude_smul Complex.I hp) s
  have hh : Amplitude h := line_valid (amplitude_smul Complex.I hq) t
  rw [S.displacement_mul hg hh, S.displacement_mul hh hg]
  simp only [ordinaryPhase_eq, hPair, sub_self, zero_div, Complex.exp_zero, one_smul]
  rw [add_comm g h]

/-- The ordered product is symmetric because the two charge labels are real
weights of the same amplitude. Differentiate the commuting flows in each variable. -/
private theorem broad_profile_product_symmetric {H : Hilbert} (S : Sectors H)
    (c : Constants) {L B p q : ℝ} {f : Amp} (hf : Amplitude f)
    (P : NewtonProfileInsertion S c L B p f) (V : NewtonProfileInsertion S c L B q f) :
    LinearMap.IsSymmetric (P.linear * V.linear) := by
  let Core := movingEnergyCore (S.fock c.hbar).energy
  let U (s : ℝ) := S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B p) f))
  let W (t : ℝ) := S.displacement (t • (Complex.I • weightAmp (newtonChargeWeight c L B q) f))
  have hp : Amplitude (weightAmp (newtonChargeWeight c L B p) f) :=
    weightAmp_of_bound hf (newtonChargeWeight_measurable c L B p) (sq_nonneg (L*p))
      (newtonChargeWeight_abs_le_cap c L B p)
  have hq : Amplitude (weightAmp (newtonChargeWeight c L B q) f) :=
    weightAmp_of_bound hf (newtonChargeWeight_measurable c L B q) (sq_nonneg (L*q))
      (newtonChargeWeight_abs_le_cap c L B q)
  have hComm (s t : ℝ) (v : H.E) : U s (W t v) = W t (U s v) :=
    broad_weighted_displacement_commute S hp hq s t v
  have hGraph (t : ℝ) (v : Core) : Graph P.X.operator (W t v.1) (W t (P.linear v).1) := by
    have hd := ((unitaryOp (W t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((P.stone.2 _ _).mpr (P.linear_graph v))
    change HasDerivAt (fun s => W t (U s v.1)) (W t (Complex.I • (P.linear v).1)) 0 at hd
    rw [map_smul] at hd
    exact (P.stone.2 _ _).mp (hd.congr_of_eventuallyEq (.of_forall fun s => hComm s t v.1))
  have hP := broad_graph_symmetric P.linear_graph
  have hV := broad_graph_symmetric V.linear_graph
  intro u v
  have hForm (t : ℝ) : ⟪(P.linear u).1, W t v.1⟫_ℂ = ⟪u.1, W t (P.linear v).1⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (P.X.real id measurable_id)) (P.linear_graph u) (hGraph t v)
  have h₁ := ((innerSL ℂ (P.linear u).1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((V.stone.2 _ _).mpr (V.linear_graph v))
  have h₂ := ((innerSL ℂ u.1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((V.stone.2 _ _).mpr (V.linear_graph (P.linear v)))
  change HasDerivAt (fun t => ⟪(P.linear u).1, W t v.1⟫_ℂ)
    ⟪(P.linear u).1, Complex.I • (V.linear v).1⟫_ℂ 0 at h₁
  change HasDerivAt (fun t => ⟪u.1, W t (P.linear v).1⟫_ℂ)
    ⟪u.1, Complex.I • (V.linear (P.linear v)).1⟫_ℂ 0 at h₂
  have he := (h₁.congr_of_eventuallyEq (.of_forall fun t => (hForm t).symm)).unique h₂
  simp only [inner_smul_right] at he
  have hOrder : ⟪P.linear u, V.linear v⟫_ℂ = ⟪u, V.linear (P.linear v)⟫_ℂ :=
    mul_left_cancel₀ Complex.I_ne_zero he
  change ⟪P.linear (V.linear u), v⟫_ℂ = ⟪u, P.linear (V.linear v)⟫_ℂ
  rw [hP (V.linear u) v, hV u (P.linear v), ← hOrder, hP u (V.linear v)]

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

theorem BroadContractions.symmetric {T Q : Module.End ℂ EnergyCore}
    (h : BroadContractions C w i hL hf T Q) :
    LinearMap.IsSymmetric T ∧ LinearMap.IsSymmetric Q := by
  obtain ⟨G, _, hT, hQ⟩ := h
  refine ⟨broad_graph_symmetric hT, ?_⟩
  obtain ⟨_, _, hBands⟩ := newton_cubic_bands C w
  let hX := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
  let hLocal := idealColourLocalCenter_amplitude w i hX
  have hBand := (hBands i).2.2.2 hLocal.1 hLocal.2
  let D := completedSectors.scaling L
  let U := newtonCubicScaled c hL
  let A := newtonCubicQuadratic C w i hL hf
  intro u v
  change ⟪(Q u).1, v.1⟫_ℂ = ⟪u.1, (Q v).1⟫_ℂ
  rw [hQ u, hQ v]
  change ⟪D.symm (A (U u)), v.1⟫_ℂ = ⟪u.1, D.symm (A (U v))⟫_ℂ
  rw [← D.inner_map_map (D.symm (A (U u))) v.1,
    ← D.inner_map_map u.1 (D.symm (A (U v))), D.apply_symm_apply, D.apply_symm_apply]
  exact hBand.symmetric (U u) (U v)

theorem BroadLowRow.symmetric {T : Module.End ℂ EnergyCore}
    (h : BroadLowRow C w i hL hf T) : LinearMap.IsSymmetric T := by
  obtain ⟨G, Q, hGQ, rfl⟩ := h
  obtain ⟨hG, hQ⟩ := hGQ.symmetric
  exact broad_contracted_symmetric _ _ (broad_real_smul_symmetric _ hG) hQ

theorem BroadTaylorRow.symmetric {δ a B : ℝ} {T : Module.End ℂ EnergyCore}
    (h : BroadTaylorRow C w i δ a B hL hf T) : LinearMap.IsSymmetric T := by
  obtain ⟨G, Q, hGQ, P, V, rfl⟩ := h
  obtain ⟨hG, hQ⟩ := hGQ.symmetric
  have hW : LinearMap.IsSymmetric (newtonCubicLine c L G) := broad_real_smul_symmetric _ hG
  have hP := broad_graph_symmetric P.linear_graph
  have hV := broad_graph_symmetric V.linear_graph
  let χ := newtonColourLogFactor δ a (w.J i)
  let ψ := newtonColourAffineFactor δ (w.J i)
  let x := newtonProfileCentre c L B (1 / idealColourCutRadius w i) f
  let z := newtonProfileCentre c L B ((w.J i)^32 / idealColourCutRadius w i) f
  have hFirst := broad_profile_first_symmetric χ ψ x z hP hV
  have hSecond := broad_profile_second_symmetric χ ψ x z
    (broad_graph_symmetric P.additive_graph) hP (broad_graph_symmetric V.additive_graph) hV
    (broad_profile_product_symmetric completedSectors c hf P V)
  exact broad_contracted_symmetric _ _ (broad_first_symmetric _ _ hFirst hW)
    (broad_second_symmetric _ _ hFirst hSecond hW hQ)

theorem BroadContactSum.symmetric {δ a : ℝ} {j : ℕ} {b : Bool} {P : Module.End ℂ EnergyCore}
    (h : BroadContactSum C w δ a j b hL hf P) : LinearMap.IsSymmetric P := by
  obtain ⟨I, _, hP⟩ := h
  obtain ⟨T, Q, hT, hQ, rfl⟩ := hP
  exact (LinearMap.isSymmetric_sum _ fun i hi => (hT i hi).symmetric).add
    (LinearMap.isSymmetric_sum _ fun i hi => (hQ i hi).symmetric)

end QG.Scalar.Dynamics.Radiation
