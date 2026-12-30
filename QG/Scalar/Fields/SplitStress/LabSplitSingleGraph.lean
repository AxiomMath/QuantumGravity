import QG.Scalar.Fields.SplitStress.LabSplitSingleAverage
import QG.Scalar.Fields.SplitStress.LabSplitSingleNorm
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals

/-! One free leg of the Wick correction on the laboratory input graphs.
The uniform price holds already on the first shifted energy power. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants}

/-- The actual family of averaged contractions converges in operator norm
on both inverse graph scales, with one price at every positive width. -/
theorem labSplitSingle_convergence (S : Sectors H) {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing) :
    ∃ D ≥ (0 : ℝ), ∀ (ρ : ℝ), 0 < ρ → ∀ (r : Space3) (h : Mat3), h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ (i j : Index) (s : Spins 3) (e b : Bool) (E : Spectrum H),
        E = (S.fock c.hbar).energy ∨ E = S.jointEnergy c.hbar 1 →
        let U := labSplitSingleAverage c K h i j s e b R ρ r
        LabSplitSingleConvergence S E (s 1) e
          (fun n => U (labSplitProbeProfile R n)) (U (fun _ => (labSplitFourierNormalization : ℂ)))
          (D * ρ^(-3 : ℤ)) := by
  obtain ⟨A, hA, bound⟩ := labSplitSingleAverage_limit (c := c) hC hK hlog hzero R
  obtain ⟨B, hB, lift⟩ := labSplitSingle_tendsto S c.quantum
  refine ⟨B * A, mul_nonneg hB.le hA, ?_⟩
  intro ρ hρ r h hh hClose i j s e b E hE U
  obtain ⟨hF, hG, hn, hf, ht, hp, hp'⟩ := bound ρ hρ r h hh hClose i j s e b
  rw [mul_assoc B]
  exact lift E hE (s 1) e _ (by positivity) _ _ hF hG hn hf ht hp hp'

/-- Feed the third free graph value directly into the operators. The fifth
joint value pays the same price, even for the limiting contraction. -/
theorem labSplitSingle_third (S : Sectors H) (c : Constants)
    {i : Component} {e : Bool} {F : ℕ → Space3 → ℂ} {G : Space3 → ℂ} {B : ℝ}
    (hT : LabSplitSingleConvergence S (S.fock c.hbar).energy i e F G B) :
    let E := (S.fock c.hbar).energy
    ∃ (W : ℕ → Op H) (T : Op H), Tendsto W atTop (𝓝 T) ∧ (∀ n, ‖W n‖ ≤ B) ∧
      (∀ n (f g : Amp), Amplitude f → Amplitude g → ∀ y,
        Graph (E.power 3) (S.expVec g) y → ⟪S.expVec f, W n y⟫_ℂ =
          (∫ k, F n k * (if e then conj (f k i) else g k i)) * Complex.exp (pairAmp f g)) ∧
      ∀ v y z, Graph (E.power 3) v y → Graph ((S.jointEnergy c.hbar 1).power 5) v z →
        Tendsto (fun n => W n y) atTop (𝓝 (T y)) ∧ ‖T y‖ ≤ B * ‖z‖ := by
  intro E
  obtain ⟨W, T, ht, hW, hB, hEntry, _⟩ := hT
  have hE := (S.energyScale c.quantum).nonnegative
  let V := graphInverse E 2
  have hV : ‖V‖ ≤ 1 := (inversePowerAt hE (Nat.cast_nonneg 2)).2
  have hPrice (P : Op H) (hP : ‖P‖ ≤ B) : ‖P * V‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hV).trans hP)
  have hLim : Tendsto (fun n => W n * V) atTop (𝓝 (T * V)) := ht.mul_const V
  refine ⟨fun n => W n * V, T * V, hLim, fun n => hPrice _ (hW n), ?_, ?_⟩
  · intro n f g hf hg y hy
    apply hEntry n f g hf hg (V y)
    rw [show graphInverse E 1 (V y) = graphInverse E (1+2) y from
      (graphInverse_add hE 1 2 y).symm]
    exact ((graphInverse_iff hE 3 _ _).mp (by simpa using hy)).symm
  · intro v y z hy hz
    obtain ⟨p, hp, hpN⟩ := (QG.Scalar.Integration.JointOrders.marginals (S := S) c.quantum (by norm_num) hz).2
    obtain ⟨q, hq, hqN⟩ := powerMono hE (by norm_num : (3 : ℝ) ≤ 5) hp
    have hCost : ‖y‖ ≤ ‖z‖ := (graphUnique hy hq) ▸ hqN.trans hpN
    have ev : Continuous (fun A : Op H => A y) := continuous_id.clm_apply continuous_const
    refine ⟨(ev.tendsto _).comp hLim, ?_⟩
    exact ((T * V).le_of_opNorm_le (hPrice _ hB) y).trans
      (mul_le_mul_of_nonneg_left hCost ((norm_nonneg _).trans hB))

end QG.Scalar.Fields
