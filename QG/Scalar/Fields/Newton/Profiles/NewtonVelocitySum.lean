import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Finite linear assembly of the velocity Stone columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- An almost-everywhere identity of velocity labels gives the same real
linear identity for their Stone columns on the common input. -/
theorem newton_velocity_sum {H : Hilbert} (S : Sectors H) {h L : ℝ} (hh : 0 < h)
    (I : Finset ℕ) {g p : Amp} {P : ℕ → Amp}
    (hg : Amplitude g) (hp : Amplitude p) (hP : ∀ i ∈ I, Amplitude (P i))
    (hEq : g =ᵐ[volume] (-(L/h)) • (p + ∑ i ∈ I, P i))
    {G X : Spectrum H} (hG : Stone G (fun r => S.displacement (r • g)))
    (hX : Stone X (fun r => S.displacement (r • p))) {v u l : H.E} {x : ℕ → H.E}
    (hu : Graph G.operator v u) (hl : Graph X.operator v l)
    (hx : ∀ i ∈ I, ∃ Y : Spectrum H,
      Stone Y (fun r => S.displacement (r • P i)) ∧ Graph Y.operator v (x i)) :
    h • u = -L • (l + ∑ i ∈ I, x i) := by
  classical
  have hSum (J : Finset ℕ) (hJ : J ⊆ I) :
      Amplitude (p + ∑ i ∈ J, P i) ∧
        ∃ K : Spectrum H, Stone K (fun r => S.displacement (r • (p + ∑ i ∈ J, P i))) ∧
          Graph K.operator v (l + ∑ i ∈ J, x i) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      exact ⟨hp, X, hX, hl⟩
    | @insert i J hi ih =>
      have hiI : i ∈ I := hJ (Finset.mem_insert_self _ _)
      obtain ⟨hRest, K, hK, hGraph⟩ := ih (fun j hj => hJ (Finset.mem_insert_of_mem hj))
      obtain ⟨Y, hY, hy⟩ := hx i hiI
      have hTotal := amplitude_add (hP i hiI) hRest
      obtain ⟨Z, hZ⟩ := ordinaryStone_exists S hTotal
      have hLabel : p + ∑ j ∈ insert i J, P j = P i + (p + ∑ j ∈ J, P j) := by
        rw [Finset.sum_insert hi, add_left_comm]
      have hValue : l + ∑ j ∈ insert i J, x j = x i + (l + ∑ j ∈ J, x j) := by
        rw [Finset.sum_insert hi, add_left_comm]
      rw [hLabel, hValue]
      exact ⟨hTotal, Z, hZ, ordinary_graph_add S (hP i hiI) hRest hY hK hZ hy hGraph⟩
  obtain ⟨hLabel, K, hK, hGraph⟩ := hSum I (fun _ hi => hi)
  let a : ℝ := -(L/h)
  let q : Amp := p + ∑ i ∈ I, P i
  have hLines : (fun r : ℝ => S.displacement (r • g)) = fun r => S.displacement (r • (a • q)) := by
    funext r
    exact S.displacement_congr (line_valid hg r) (line_valid (line_valid hLabel a) r)
      (hEq.const_smul r)
  have hScaled : Stone G (fun r => S.displacement (r • (a • q))) := hLines ▸ hG
  have hOut := graphUnique hu (ordinary_graph_real_smul S a hK hScaled hGraph)
  have hScalar : h * a = -L := by
    dsimp only [a]
    rw [mul_neg, mul_comm h, div_mul_cancel₀ _ hh.ne']
  rw [hOut, smul_smul, hScalar]

end QG.Scalar.Fields
