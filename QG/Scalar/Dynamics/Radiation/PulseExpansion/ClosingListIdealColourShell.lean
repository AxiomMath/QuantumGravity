import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShellPrice

/-! The exact individual shell action, its positive energy bound and its physical coherent symbol. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_energyCuts_tendsto from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBlockWindows
open private idealColourUncut_inner_of_block from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutContact
open private idealColourContact_selfAdjoint from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The overlap-normalized symbol of a single reference-shell limit is its
actual projected zero-spectator contact in both adjacent orientations. -/
theorem idealColourShell_coherentSymbol
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) (n : ℕ)
    (T : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    (hT : ∀ v : (idealColourEnergyPower S c).domain,
      Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T v))) :
    ∃ B : Op H,
      (∀ x y : H.E, ⟪x, B y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) ∧
      IsSelfAdjoint (wickVertexDyadic_physicalSymmetry S B) ∧
      IdealColourCoherentSymbol S T (wickVertexDyadic_physicalSymmetry S B) := by
  let E := (S.fock c.hbar).energy
  let J := idealColourEnergyPower S c
  let d (k : ℕ) : ℝ := (2*w.C₁+1)*((k:ℝ)+1)
  let Q (k : ℕ) := E.P (Iic (d k))
  let A (k : ℕ) := idealColourCutShell w S n (V k n)
  have hC : 0 < 2*w.C₁+1 := by linarith [w.energy, c.quantum]
  have hQ (v : H.E) : Tendsto (fun k => Q k v) atTop (𝓝 v) :=
    wickVertexDyadic_energyCuts_tendsto E hC v
  choose B hB hBlock using fun (k m : ℕ) =>
    idealColourCut_reference_plane P R hρ hρ₀ hρ₁ w S (d k) n m (V k n) (hV k n)
  have hMatrix (k m : ℕ) (x y : H.E) :
      ⟪x, B k m y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S m n x y + conj (idealColourContact P R ρ w S m n y x)) :=
    hB k m x y
  have hSame (k m : ℕ) : B k m = B 0 m := by
    ext v
    apply ext_inner_left ℂ
    intro u
    exact (hMatrix k m u v).trans (hMatrix 0 m u v).symm
  let L (m : ℕ) := wickVertexDyadic_physicalSymmetry S (B 0 m)
  refine ⟨B 0 0, hMatrix 0 0, wickVertexDyadic_physicalSymmetry_selfAdjoint S _
    (idealColourContact_selfAdjoint _ _ _ (hMatrix 0 0)), ?_⟩
  have hAdjacent {m a b : ℕ} (hab : (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m))
      {u : H.E} {v : J.domain} (hu : countNumberSector S a u = u)
      (hv : countNumberSector S b (v : H.E) = (v : H.E)) :
      ⟪u, T v⟫_ℂ = ⟪u, L m (v : H.E)⟫_ℂ := by
    have hForm (k : ℕ) : ⟪u, A k (v : H.E)⟫_ℂ = ⟪Q k u, L m (Q k (v : H.E))⟫_ℂ := by
      have h := hBlock k m a b hab
      rw [hSame k m] at h
      have hInner := idealColourUncut_inner_of_block S h hu hv
      change ⟪u, A k (v : H.E)⟫_ℂ = ⟪u, Q k (L m (Q k (v : H.E)))⟫_ℂ at hInner
      have hAdj : (Q k).adjoint = Q k := E.symm _ measurableSet_Iic
      rw [hInner, ← ContinuousLinearMap.adjoint_inner_left, hAdj]
    have hStrong : Tendsto (fun k => ⟪Q k u, L m (Q k (v : H.E))⟫_ℂ) atTop
        (𝓝 ⟪u, L m (v : H.E)⟫_ℂ) :=
      (hQ u).inner ((L m).continuous.tendsto (v : H.E) |>.comp (hQ (v : H.E)))
    exact tendsto_nhds_unique (tendsto_const_nhds.inner (hT v)) (hStrong.congr fun k => (hForm k).symm)
  have hOff {a b : ℕ} (hab : ¬∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m))
      {u : H.E} {v : J.domain} (hu : countNumberSector S a u = u)
      (hv : countNumberSector S b (v : H.E) = (v : H.E)) : ⟪u, T v⟫_ℂ = 0 := by
    have hZero (k : ℕ) : ⟪u, A k (v : H.E)⟫_ℂ = 0 := by
      have h : (countNumberSector S a).comp ((A k).comp (countNumberSector S b)) =
          (countNumberSector S a).comp ((0 : Op H).comp (countNumberSector S b)) := by
        rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
        exact wickVertexDyadic_projectedWindow_nonadjacent P c R ρ (idealColourCutRadius w n)
            (wickVertexDyadicStageLength (w.J n)) (w.I n) S
            (idealColourCutReferenceCap w (d k) n) (idealColourCutReferenceProfile w (d k) n) (d k)
            (w.C₁/idealColourCutRadius w n) (w.C₂/(idealColourCutRadius w n)^2) (V k n) (hV k n) hab
      simpa only [zero_apply, inner_zero_right] using idealColourUncut_inner_of_block S h hu hv
    exact tendsto_nhds_unique (tendsto_const_nhds.inner (hT v))
      (tendsto_const_nhds.congr fun k => (hZero k).symm)
  obtain ⟨C, _, hNorm⟩ := idealColourShell_limit_norm P R hρ hρ₀ hρ₁ w S V hV n T hT
  have hBound (u : J.domain) {z : H.E} (hz : Graph J (u : H.E) z) :
      ‖T u‖ ≤ ‖A 0‖*‖(u : H.E)‖ + C*‖z‖ := by
    have he : J u = z := graphUnique ⟨u.property, rfl⟩ hz
    rw [← he]
    exact hNorm u
  intro a b ha hb hd
  let v : J.domain := ⟨S.expVec b, hd⟩
  obtain ⟨U, hU, hConv⟩ := idealColourSymbol_count_tendsto S c.hbar 253 T hBound v
  have hU' (k : ℕ) : (U k : H.E) = datedGapPower S k b := hU k
  have hFix (k : ℕ) (f : Amp) : countNumberSector S k (datedGapPower S k f) = datedGapPower S k f := by
    change orderedCount S k (orderedCount S k (S.expVec f)) = orderedCount S k (S.expVec f)
    rw [orderedCount_count, ite_eq_left rfl]
  have hFixU (k : ℕ) : countNumberSector S k (U k : H.E) = (U k : H.E) := by
    rw [hU', hFix]
  let p := ⟪datedGapPower S 2 a, L 0 (datedGapPower S 1 b)⟫_ℂ
  let q := ⟪datedGapPower S 1 a, L 0 (datedGapPower S 2 b)⟫_ℂ
  have hUp (m : ℕ) : ⟪datedGapPower S (2+m) a, T (U (1+m))⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * p := by
    rw [hAdjacent (Or.inl ⟨rfl, rfl⟩) (hFix _ _) (hFixU _), hU']
    exact (idealColourContact_projected_blocks P R ρ hρ₀ hρ₁ w S m n (B 0 m) (B 0 0)
      (hMatrix 0 m) (hMatrix 0 0) ha hb).1
  have hDown (m : ℕ) : ⟪datedGapPower S (1+m) a, T (U (2+m))⟫_ℂ =
      (pairAmp a b ^ m / m.factorial) * q := by
    rw [hAdjacent (Or.inr ⟨rfl, rfl⟩) (hFix _ _) (hFixU _), hU']
    exact (idealColourContact_projected_blocks P R ρ hρ₀ hρ₁ w S m n (B 0 m) (B 0 0)
      (hMatrix 0 m) (hMatrix 0 0) ha hb).2
  have hZero (j k : ℕ) (hjk : ¬∃ m : ℕ, (j = 2+m ∧ k = 1+m) ∨ (j = 1+m ∧ k = 2+m)) :
      ⟪datedGapPower S j a, T (U k)⟫_ℂ = 0 := hOff hjk (hFix _ _) (hFixU _)
  have hPair := idealColourSymbol_sum S a b (fun k => T (U k)) (T v) hConv p q hUp hDown hZero
  change ⟪S.expVec a, T v⟫_ℂ / ⟪S.expVec a, S.expVec b⟫_ℂ = p + q
  rw [hPair, S.coherent_pair ha hb, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- A simultaneous choice of the actual individual-shell limits, each graph
bounded, with the uniform smaller-window estimate and physical contact. -/
theorem idealColourShell_actions
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (V : ℕ → ℕ → Op H)
    (hV : ∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
        (idealColourCutReferenceProfile w d n) (V k n)) :
    ∃ (T : ℕ → (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) (B : ℕ → Op H) (K : ℝ),
      0 ≤ K ∧ (∀ n, IdealColourGraphBound S c (T n)) ∧
      (∀ n (v : (idealColourEnergyPower S c).domain),
        Tendsto (fun k => idealColourCutShell w S n (V k n) (v : H.E)) atTop (𝓝 (T n v))) ∧
      (∀ n D, 1 ≤ D → ∀ v : (idealColourEnergyPower S c).domain,
        let r := idealColourCutRadius w n
        let ℓ := wickVertexDyadicStageLength (w.J n)
        (S.fock c.hbar).energy.P (Iic (D/r)) (v : H.E) = (v : H.E) →
        ‖T n v‖ ≤ K*ℓ^122*r⁻¹*D^(3/2 : ℝ)*‖(v : H.E)‖) ∧
      ∀ n, (∀ x y : H.E, ⟪x, B n y⟫_ℂ = (Real.sqrt (idealColourCutRadius w n) : ℂ) *
        (idealColourContact P R ρ w S 0 n x y + conj (idealColourContact P R ρ w S 0 n y x))) ∧
        IsSelfAdjoint (wickVertexDyadic_physicalSymmetry S (B n)) ∧
        IdealColourCoherentSymbol S (T n) (wickVertexDyadic_physicalSymmetry S (B n)) := by
  choose T b hb _ hT hRate using fun n => idealColourShell_limit P R hρ hρ₀ hρ₁ w S V hV n
  choose B hB hSym hSymbol using fun n => idealColourShell_coherentSymbol P R hρ hρ₀ hρ₁ w S V hV n (T n) (hT n)
  obtain ⟨K, hK, hPrice⟩ := idealColourShell_window_price P R hρ hρ₀ hρ₁ w S V hV T hT
  refine ⟨T, B, K, hK, ?_, hT, hPrice, fun n => ⟨hB n, hSym n, hSymbol n⟩⟩
  intro n
  let A := idealColourCutShell w S n (V 0 n)
  refine ⟨‖A‖ + b n 0, by positivity [hb n 0], fun v => ?_⟩
  calc
    ‖T n v‖ = ‖A (v : H.E) - (A (v : H.E) - T n v)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A (v : H.E)‖ + ‖A (v : H.E) - T n v‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖(v : H.E)‖ + b n 0 * ‖idealColourEnergyPower S c v‖ :=
      add_le_add (A.le_opNorm _) (hRate n 0 v)
    _ ≤ _ := by
      rw [add_mul, mul_add, mul_add]
      linarith [mul_nonneg (norm_nonneg A) (norm_nonneg (idealColourEnergyPower S c v)),
        mul_nonneg (hb n 0) (norm_nonneg (v : H.E))]

end QG.Scalar.Dynamics.Radiation
