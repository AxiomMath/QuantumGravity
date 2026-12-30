import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyad
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationUniform

/-! Finite stage labels determine the calibration on the tests for strong precompactness. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Canonical.RadialDelay

variable {c : Constants}

theorem dyad_agree (x : Realized c) {W V : Windows} (start D : ℝ) (first : ℕ) (F : Table c)
    {M N : ℕ} (hh : W.high = V.high) (hf : W.fastStart = V.fastStart)
    (hd : ∀ d : ℕ, d < M → W.stage (2^d) = V.stage (2^d))
    (hn : ∀ n : ℕ, n ≤ N → W.stage ((n : ℝ) ^ (1/4 : ℝ)) = V.stage ((n : ℝ) ^ (1/4 : ℝ))) :
    Agree (x := x) M N (dyad x W start D first F) (dyad x V start D first F) := by
  classical
  intro d hdM v w hv hw
  by_cases hCut : first ≤ d
  · simp only [dyad, ite_eq_left hCut]
    have hStage := hd d hdM
    have hGate (u : x.H.E) (hu : finiteCount x N u) :
        gate x W start D d u = gate x V start D d u := by
      apply wave_extensionality x.F
      intro n
      by_cases hnN : n ≤ N
      · have hFast (k : Shell n) : fastLegs c W k = fastLegs c V k := by
          apply Finset.filter_congr
          intro i _
          simp only [fast, hf]
        have hWindow : windowSet c W n = windowSet c V n := by
          ext k
          simp only [windowSet, mem_ofPred_eq, hh, hFast k, hn n hnN]
        have hValue (k : Shell n) : gateValue c W start D d k = gateValue c V start D d k := by
          unfold gateValue
          apply if_congr
          · simp only [hStage, hWindow, Canonical.CellRegion.carrier, hn n hnN]
          · rw [hStage]
          · rfl
        filter_upwards [gate_wave x W start D d n u, gate_wave x V start D d n u] with k hW hV
        rw [hW, hV, hValue]
      · filter_upwards [gate_wave x W start D d n u, gate_wave x V start D d n u,
          (finiteCount_iff N u).mp hu n (lt_of_not_ge hnN)] with k hW hV hz
        change x.F.wave n u k = (0 : Spins n → ℂ) at hz
        simp only [hW, hV, hz, smul_zero]
    have hScale (U : Windows) (ps : List (BandKernel c (U.stage (2^d)))) :
        atScale x U start D d ps = ((2 : ℝ)^d)^2 •
          (gate x U start D d * (ps.map fun P => P.lab x d).sum * gate x U start D d) := by
      induction ps with
      | nil => simp [atScale]
      | cons P ps ih =>
        rw [atScale, List.map_cons, List.sum_cons, ← atScale, ih, List.map_cons,
          List.sum_cons, mul_add, add_mul, smul_add, BandKernel.entry]
    let T (j : ℕ) := ((F j).map fun P => P.lab x d).sum
    have hPair (U : Windows) :
        ⟪w, atScale x U start D d (F (U.stage (2^d))) v⟫_ℂ =
          ((2 : ℝ)^d)^2 • ⟪gate x U start D d w, T (U.stage (2^d)) (gate x U start D d v)⟫_ℂ := by
      rw [hScale, smul_apply, inner_smul_right_eq_smul, mul_apply_eq_comp, mul_apply_eq_comp,
        ← (gate x U start D d).adjoint_inner_left, (gate_selfAdjoint x U start D d).adjoint_eq]
    rw [hPair W, hPair V, hStage, hGate v hv, hGate w hw]
  · simp only [dyad, ite_eq_right hCut]

theorem dyad_precompact (x : Realized c) {ι : Type*} (W : ι → Windows) (start D : ℝ)
    (first : ℕ) (F : Table c) (hl : ∀ a, ∀ d ≥ first, Late c (W a) d)
    (hh : ∀ a b, (W a).high = (W b).high) (hf : ∀ a b, (W a).fastStart = (W b).fastStart)
    (hs : ∀ r, (range (fun a => (W a).stage r)).Finite)
    (A : ∀ a, Colour (dyad x (W a) start D first F) 0)
    (B : ∀ a, Colour (dyad x (W a) start D first F) 1) :
    AnnularFrame.PrecompactUnitaryFamily
      (range (fun a => product (A a) (B a)) ∪ range (fun a => (product (A a) (B a)).symm)) := by
  apply product_precompact (fun a => dyad_row x (W a) start D first F (hl a)) A B
  intro M N
  let radius : Fin M ⊕ Fin (N+1) → ℝ
    | .inl d => 2^(d : ℕ)
    | .inr n => (n.val : ℝ) ^ (1/4 : ℝ)
  let code (a : ι) (j : Fin M ⊕ Fin (N+1)) := (W a).stage (radius j)
  have hFinite : (range code).Finite := by
    apply (Finite.pi' fun j => hs (radius j)).subset
    rintro f ⟨a, ha⟩ j
    rw [← ha]
    exact mem_range_self a
  have hRep (z : range code) : ∃ a, code a = z.val := z.property
  choose rep hRep using hRep
  let := hFinite.fintype
  refine ⟨range rep, finite_range _, ?_⟩
  intro a
  let z : range code := ⟨code a, mem_range_self a⟩
  have hCode : code a = code (rep z) := (hRep z).symm
  refine ⟨rep z, mem_range_self z,
    dyad_agree x start D first F (hh a (rep z)) (hf a (rep z)) ?_ ?_⟩
  · intro d hd
    exact congrFun hCode (.inl ⟨d, hd⟩)
  · intro n hn
    exact congrFun hCode (.inr ⟨n, Nat.lt_succ_of_le hn⟩)

theorem uniform_dyad_product (x : Realized c) (start D : ℝ) (first : ℕ) (F : Table c)
    {S : Set x.H.E} (hS : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, ∀ (W V : Windows), (∀ d ≥ first, Late c W d) → (∀ d ≥ first, Late c V d) →
      W.high = V.high → W.fastStart = V.fastStart →
      (∀ d : ℕ, d < M → W.stage (2^d) = V.stage (2^d)) →
      (∀ n : ℕ, n ≤ N → W.stage ((n : ℝ) ^ (1/4 : ℝ)) = V.stage ((n : ℝ) ^ (1/4 : ℝ))) →
      ∀ (A₀ : Colour (dyad x W start D first F) 0) (A₁ : Colour (dyad x W start D first F) 1)
        (B₀ : Colour (dyad x V start D first F) 0) (B₁ : Colour (dyad x V start D first F) 1),
        ∀ v ∈ S, dist (product A₀ A₁ v) (product B₀ B₁ v) < ε ∧
          dist ((product A₀ A₁).symm v) ((product B₀ B₁).symm v) < ε := by
  obtain ⟨M, N, hUniform⟩ := uniform_product x hS hε
  refine ⟨M, N, ?_⟩
  intro W V hW hV hh hf hd hn A₀ A₁ B₀ B₁
  exact hUniform (dyad_row x W start D first F hW) (dyad_row x V start D first F hV)
    A₀ A₁ B₀ B₁ (dyad_agree x start D first F hh hf hd hn)

end QG.Scalar.Scattering.ParticleCalibration
