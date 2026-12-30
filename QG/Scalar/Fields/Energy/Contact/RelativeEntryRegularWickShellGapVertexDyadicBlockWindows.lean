import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTailReduction
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicColourWindow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPrice

/-! The literal bounded energy windows of each finite square-block prefix. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- The dyads of a colour taken from square blocks with index below `M`. -/
def wickVertexDyadic_colourBlockPrefix (d : ℕ) (i : Fin 2) (M : ℕ) : Finset ℕ :=
  (wickVertexDyadic_colourPrefix d i (M^2)).filter fun n => Nat.sqrt (d+n) < M

theorem wickVertexDyadic_mem_colourBlockPrefix {d M n : ℕ} {i : Fin 2} :
    n ∈ wickVertexDyadic_colourBlockPrefix d i M ↔
      Nat.sqrt (d+n) < M ∧ Nat.sqrt (d+n) % 2 = i.val := by
  simp only [wickVertexDyadic_colourBlockPrefix, wickVertexDyadic_colourPrefix, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · intro h
    exact ⟨⟨(Nat.le_add_left n d).trans_lt (Nat.sqrt_lt'.mp h.1), h.2⟩, h.1⟩

private theorem wickVertexDyadic_energyCuts_tendsto {H : Hilbert} (E : Spectrum H)
    {b : ℝ} (hb : 0 < b) (v : H.E) :
    Tendsto (fun n : ℕ => E.P (Iic (b*((n : ℝ)+1))) v) atTop (𝓝 v) := by
  have hDiv (x : ℝ) : ∃ n : ℕ, x ≤ b*((n : ℝ)+1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (x/b)
    exact ⟨n, (div_le_iff₀ hb).mp (by linarith) |>.trans_eq (mul_comm _ _)⟩
  have hLimit := boundedTendsto E
    (u := fun n : ℕ => ind (Iic (b*((n : ℝ)+1)))) (f := 1) (C := 1)
    (fun _ => indBB measurableSet_Iic) bbOne v
    (Eventually.of_forall fun n => ae_of_all _ fun x => by by_cases h : x ≤ b*((n : ℝ)+1) <;> simp [ind, h])
    (ae_of_all _ fun x => by
      obtain ⟨n, hn⟩ := hDiv x
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
      have hxm := hn.trans (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr hm) le_rfl) hb.le)
      simp [ind, hxm])
  simpa only [boundedInd _ measurableSet_Iic, boundedOne] using hLimit

set_option maxHeartbeats 1100000 in
/-- The bounded literal window generators have exact local stabilization
at one energy step, linear growth for each finite block prefix, and
exact compatibility on the annular vacuum ranges for nested prefixes. -/
theorem wickVertexDyadic_projectedBlockWindows {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {H : Hilbert} (S : Sectors H) {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1) (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let E := (S.fock c.hbar).energy
    let P (j : ℕ) := E.P (Iic (D j))
    let Q := wickVertexDyadic_colourTailVacuum S d J i.val
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) ∧
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, avg n (U j n + (U j n).adjoint)
      (∀ j (v : H.E), P j (P j v) = P j v) ∧
      (∀ v : H.E, Tendsto (fun j => P j v) atTop (𝓝 v)) ∧
      (∀ M j, IsSelfAdjoint (A M j)) ∧
      (∀ M, ∃ K : ℝ, 0 ≤ K ∧ ∀ j, ‖A M j‖ ≤ K*((j : ℝ)+1)) ∧
      (∀ M j k (u : H.E), P j u = u → P (j+1) (A M k u) = A M k u) ∧
      (∀ M j k, j+1 ≤ k → ∀ (u : H.E), P j u = u → A M k u = A M (j+1) u) ∧
      (∀ M j, Commute (Q M) (A M j)) ∧
      (∀ M M' j, M ≤ M' → A M' j * Q M = A M j * Q M) := by
  intro r ℓ D E P Q avg hI hCover
  let b := 2*C₁+1
  have hb : 0 < b := by dsimp [b]; linarith [c.quantum]
  have hD (j : ℕ) : 0 ≤ D j := mul_nonneg hb.le (by positivity)
  have hMon : Monotone D := fun _ _ h => mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr h) le_rfl) hb.le
  have hStep (j : ℕ) : D (j+1) = D j + b := by dsimp [D, b]; push_cast; ring
  have hScale (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hℓ (n : ℕ) : 1 ≤ ℓ n :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (hJ n).1 (hJ n).2).1
  have hWidth (n : ℕ) : 2*(C₁/r n) ≤ b := by
    have hDiv := div_le_self (show 0 ≤ C₁ by linarith [c.quantum])
      (show 1 ≤ r n from one_le_pow₀ (by norm_num))
    dsimp [b]
    linarith
  obtain ⟨K, hK, hWindow⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  choose U _ hMat hB hTransfer _ using fun j n =>
    hWindow (hScale n) (hℓ n) (I n) (hI n) (hCover n) S (hD j) (cap n) (F n) (hF n) (hCap n)
      (div_le_div_of_nonneg_right hC₁ (hScale n).le)
      (div_le_div_of_nonneg_right hC₂ (sq_nonneg (r n)))
  let W (j n : ℕ) := avg n (U j n + (U j n).adjoint)
  let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n
  have hCompress (M j k : ℕ) (hjk : j ≤ k) :
      (P j).comp ((A M k).comp (P j)) = A M j := by
    let L := (ContinuousLinearMap.compL ℂ H.E H.E H.E (P j)).comp
      ((ContinuousLinearMap.compL ℂ H.E H.E H.E).flip (P j))
    change L (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W k n) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedWindowCompatibility C c R ρ
      (r n) (ℓ n) (I n) S (cap n) (F n) (C₁/r n) (C₂/(r n)^2) (hMon hjk) (U j n) (U k n)
      (hMat j n) (hMat k n)
  have hProj (j : ℕ) : (P j).comp (P j) = P j := (wickVertexDyadic_windowAbsorb E (le_rfl (a := D j))).1
  have hOut (M j k : ℕ) : (P (j+1)).comp ((A M k).comp (P j)) = (A M k).comp (P j) := by
    change (E.P (Iic (D (j+1)))).comp ((A M k).comp (P j)) = _
    rw [hStep]
    refine wickVertexDyadic_outputWindow E (A M k) hb.le ?_ (D j)
    intro p q hp hq hSep
    let L := (ContinuousLinearMap.compL ℂ H.E H.E H.E (E.P p)).comp
      ((ContinuousLinearMap.compL ℂ H.E H.E H.E).flip (E.P q))
    change L (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W k n) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun n _ => hTransfer k n hp hq
      (fun x hx y hy => (hWidth n).trans (hSep x hx y hy))
  refine ⟨U, hMat, fun j v => DFunLike.congr_fun (hProj j) v,
    wickVertexDyadic_energyCuts_tendsto E hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M j
    change star (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n) = _
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (C₁/r n) (C₂/(r n)^2) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  · intro M
    let price (n : ℕ) := (∫ t, ‖wickVertexPlateauWindow t‖)^2 *
      (2*K*(ℓ n)^121 * Real.sqrt ((cap n : ℝ)+1))
    let L := (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, price n) * b
    have hPrice (n : ℕ) : 0 ≤ price n := by
      have hLength : 0 ≤ ℓ n := zero_le_one.trans (hℓ n)
      dsimp [price]
      positivity
    refine ⟨L, mul_nonneg (Finset.sum_nonneg (fun n _ => hPrice n)) hb.le, fun j => ?_⟩
    calc
      _ ≤ ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, ‖W j n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, price n * D j := by
        refine Finset.sum_le_sum fun n _ => (hB j n).trans_eq ?_
        dsimp [price]
        ring
      _ = L*((j : ℝ)+1) := by rw [← Finset.sum_mul]; dsimp [L, D, b]; ring
  · intro M j k u hu
    have h := DFunLike.congr_fun (hOut M j k) u
    simpa only [ContinuousLinearMap.comp_apply, hu] using h
  · intro M j k h u hu
    have hc := DFunLike.congr_fun (hCompress M (j+1) k h) u
    have hq := DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (hMon (Nat.le_succ j))).1 u
    change P (j+1) (P j u) = P j u at hq
    rw [hu] at hq
    have ho := DFunLike.congr_fun (hOut M j k) u
    change P (j+1) (A M k (P j u)) = A M k (P j u) at ho
    change P (j+1) (A M k (P (j+1) u)) = A M (j+1) u at hc
    rw [hu] at ho
    rwa [hq, ho] at hc
  · intro M j
    change (Q M).comp (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n) =
      (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n).comp (Q M)
    let L := ContinuousLinearMap.compL ℂ H.E H.E H.E (Q M)
    let B := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip (Q M)
    change L (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n) = B _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hEarlier, hColour⟩ := wickVertexDyadic_mem_colourBlockPrefix.mp hn
    exact (wickVertexDyadic_projectedShell_colourTailVacuum C c R ρ hd J hJ hEarlier hColour
      (I n) (hI n) S (cap n) (F n) (D j) (C₁/r n) (C₂/(r n)^2) (U j n) (hMat j n)).symm
  · intro M M' j h
    have hSub : wickVertexDyadic_colourBlockPrefix d i M ⊆ wickVertexDyadic_colourBlockPrefix d i M' :=
      fun n hn => let hN := wickVertexDyadic_mem_colourBlockPrefix.mp hn
                  wickVertexDyadic_mem_colourBlockPrefix.mpr ⟨hN.1.trans_le h, hN.2⟩
    let L := (ContinuousLinearMap.compL ℂ H.E H.E H.E).flip (Q M)
    change L (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M', W j n) = L (∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, W j n)
    rw [map_sum, map_sum]
    symm
    refine Finset.sum_subset hSub fun n hn hNot => ?_
    have hColour := (wickVertexDyadic_mem_colourBlockPrefix.mp hn).2
    have hLater : M ≤ Nat.sqrt (d+n) := le_of_not_gt fun hh =>
      hNot (wickVertexDyadic_mem_colourBlockPrefix.mpr ⟨hh, hColour⟩)
    let B := {k : Space3 | ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J i.val M}
    have hB : MeasurableSet B :=
      (wickVertexDyadic_colourTailRadii_measurable d J i.val M).preimage continuous_norm.measurable
    have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1 / (24*r n*ℓ n)) (6/r n)} ⊆ B := by
      intro k hk
      change ‖k‖ ∈ wickVertexDyadic_colourTailRadii d J i.val M
      refine mem_iUnion.mpr ⟨n, ?_⟩
      rw [ite_eq_left (show M ≤ Nat.sqrt (d+n) ∧ Nat.sqrt (d+n) % 2 = i.val from ⟨hLater, hColour⟩)]
      exact hk
    exact (wickVertexDyadic_projectedShell_largerVacuum C c R ρ (hScale n) (hℓ n)
      (I n) (hI n) S (cap n) (F n) (hF n) (hCap n) (D j) (C₁/r n) (C₂/(r n)^2)
      (U j n) (hMat j n) hB hAnn).1

end QG.Scalar.Fields
