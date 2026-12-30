import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! Removing occurrences of the physical number window from the graph
mapping hypotheses in the applied word test. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.PhysicalNumberWindow
open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open NativeFractionPairOperator NativeCountLaw
open QG.Canonical.BH (native)
open QG.Canonical.BH.FractionSymbol (nativeVector)
open private lossSymbol loss_apply norm_loss_le number_graph_mono physical_amp_eq
  from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

variable {H : Hilbert} {hbar : ℝ}

open scoped Classical in
private theorem erase_window_word_le (guard : Op H → Prop) [DecidablePred guard]
    (v : H.E) (a : List (Op H))
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) (hNorm : ∀ U ∈ a, ‖U‖ ≤ B)
    (hSub : ∀ s : List (Op H), s.Sublist a → (∀ U ∈ s, ¬ guard U) →
      ∀ U, guard U → ‖U (s.prod v) - s.prod v‖ ≤ B^s.length * ε) :
    let b := a.filter (fun U => decide (¬ guard U))
    ‖a.prod v - b.prod v‖ ≤ (a.length : ℝ) * B^a.length * ε := by
  induction a with
  | nil =>
    simp
  | cons U t ih =>
    let f := t.filter (fun V => decide (¬ guard V))
    have hU := hNorm U List.mem_cons_self
    have hT : ‖t.prod v - f.prod v‖ ≤ (t.length : ℝ) * B^t.length * ε :=
      ih (fun V hV => hNorm V (List.mem_cons_of_mem U hV))
        (fun s hs hn => hSub s (hs.trans (List.sublist_cons_self U t)) hn)
    have hOp : ‖U (t.prod v - f.prod v)‖ ≤ (t.length : ℝ) * B^(t.length+1) * ε := by
      rw [pow_succ]
      convert (U.le_opNorm _).trans (mul_le_mul hU hT (norm_nonneg _) (by linarith)) using 1
      ring
    have hPow : B^f.length * ε ≤ B^(t.length+1) * ε :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB (List.length_filter_le .. |>.trans (Nat.le_succ _))) hε
    have hNext : 0 ≤ B^(t.length+1) * ε := by positivity
    by_cases hUN : guard U
    · have hF : f.Sublist (U :: t) := List.filter_sublist.trans (List.sublist_cons_self U t)
      have hFN : ∀ V ∈ f, ¬ guard V := fun V hV => of_decide_eq_true (List.mem_filter.mp hV).2
      have hE := hSub f hF hFN U hUN
      change ‖(U :: t).prod v - ((U :: t).filter (fun V => decide (¬ guard V))).prod v‖ ≤ _
      rw [List.filter_cons_of_neg (by simp [hUN]), List.prod_cons, mul_apply_eq_comp, List.length_cons,
        Nat.cast_succ]
      calc
        _ = ‖U (t.prod v - f.prod v) + (U (f.prod v) - f.prod v)‖ := by
          rw [map_sub, sub_add_sub_cancel]
        _ ≤ (t.length : ℝ) * B^(t.length+1) * ε + B^(t.length+1) * ε :=
          (norm_add_le _ _).trans (add_le_add hOp (hE.trans hPow))
        _ = _ := by ring
    · change ‖(U :: t).prod v - ((U :: t).filter (fun V => decide (¬ guard V))).prod v‖ ≤ _
      rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using hUN), List.prod_cons,
        List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp, ← map_sub, List.length_cons, Nat.cast_succ]
      refine hOp.trans ?_
      linarith only [hNext, show ((t.length : ℝ) + 1) * B^(t.length+1) * ε =
        (t.length : ℝ) * B^(t.length+1) * ε + B^(t.length+1) * ε by ring]

/-- Any number of contractive window letters can be restored in their
original positions after proving the displaced graph estimates for the
other letters. Each window must have a contractive loss and the same
residual graph price. -/
theorem displaced_product_guards_le (F : Fock H hbar) (f : Amp)
    (guard : Op H → Prop) [DecidablePred guard] {a : List (Op H)} {m ℓ p : ℕ}
    (ha : a.length ≤ m) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hNorm : ∀ U ∈ a, ‖U‖ ≤ B)
    (hLoss : ∀ Q, guard Q → ∀ w : H.E, ‖Q w - w‖ ≤ ‖w‖)
    (hWindow : ∀ Q, guard Q → ∀ w D, F.number.graphBound p w D →
      ‖Q (F.D f w) - F.D f w‖ ≤ D * ε)
    (hLetter : ∀ U ∈ a, ¬guard U → ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D,
      F.number.graphBound (k + ℓ : ℕ) w D →
        F.number.graphBound k ((F.D f).symm (U (F.D f w))) (B * D))
    {v : H.E} (hv : F.number.graphBound (p + m*ℓ : ℕ) v 1) :
    ∀ Q, guard Q →
      let u := a.prod (F.D f v)
      ‖Q u - u‖ ≤ ((m : ℝ) + 1) * B^m * ε := by
  let u := F.D f v
  let a' := a.filter (fun U => decide (¬ guard U))
  have hSub (s : List (Op H)) (hs : s.Sublist a) (hOff : ∀ U ∈ s, ¬guard U)
      (Q : Op H) (hQ : guard Q) : ‖Q (s.prod u) - s.prod u‖ ≤ B^s.length * ε := by
    have hsM := hs.length_le.trans ha
    have hSum : (s.map (fun _ => ℓ)).sum = s.length*ℓ := by simp
    have hProd : (s.map (fun _ => B)).prod = B^s.length := by simp
    have hOrd : p + (s.map (fun _ => ℓ)).sum ≤ p + m*ℓ := by
      rw [hSum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right ℓ hsM) p
    have hMap := displaced_product_graph F f s (fun _ => ℓ) (fun _ => B)
      (fun U hu k hk => hLetter U (hs.subset hu) (hOff U hu) k ⟨hk.1, hk.2.trans hOrd⟩)
      (number_graph_mono F hOrd le_rfl hv)
    rw [hProd, mul_one] at hMap
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hWindow Q hQ _ _ hMap
  have hErase : ‖a.prod u - a'.prod u‖ ≤ (m : ℝ) * B^m * ε :=
    (erase_window_word_le guard u a hB hε hNorm hSub).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast ha) (pow_le_pow_right₀ hB ha) (by positivity) (by positivity)) hε)
  intro Q hQ
  have hErased : ‖Q (a'.prod u) - a'.prod u‖ ≤ B^m * ε :=
    (hSub a' List.filter_sublist (fun U hU => of_decide_eq_true (List.mem_filter.mp hU).2) Q hQ).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (List.filter_sublist.length_le.trans ha)) hε)
  have hEq : Q (a.prod u) - a.prod u =
      (Q (a.prod u - a'.prod u) - (a.prod u - a'.prod u)) + (Q (a'.prod u) - a'.prod u) := by
    rw [map_sub]
    abel
  change ‖Q (a.prod u) - a.prod u‖ ≤ _
  rw [hEq]
  calc
    _ ≤ (m : ℝ) * B^m * ε + B^m * ε := (norm_add_le _ _).trans
      (add_le_add ((hLoss Q hQ _).trans hErase) hErased)
    _ = _ := by ring

/-- The actual number-window letter needs no displaced graph mapping.
Map the other letters only, and pay their ordinary operator norm when
the removed occurrences are restored in their exact positions. -/
theorem displaced_product_window_no_number_map (F : Fock H hbar) (b : Plateau) (j : ℕ)
    {r₀ η : ℝ} (hr : 0 < r₀) (hη : 0 < η)
    {f : Amp} (hf : Amplitude f) (hMean : (normAmp f)^2 ≤ r₀^2 * (b.edge j - η))
    (hMargin : b.edge j ≤ r₀ * η^2)
    {a : List (Op H)} {m ℓ p : ℕ} (ha : a.length ≤ m) {B : ℝ} (hB : 1 ≤ B)
    (hNorm : ∀ U ∈ a, U ≠ b.window F.number j (r₀^2) → ‖U‖ ≤ B)
    (hLetter : ∀ U ∈ a, U ≠ b.window F.number j (r₀^2) → ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D,
      F.number.graphBound (k + ℓ : ℕ) w D →
        F.number.graphBound k ((F.D f).symm (U (F.D f w))) (B * D))
    {v : H.E} (hv : F.number.graphBound (p + m*ℓ : ℕ) v 1) :
    let N := b.window F.number j (r₀^2)
    let u := a.prod (F.D f v)
    ‖N u - u‖ ≤
      ((1+r₀/128)^(-(p : ℝ)) + Real.exp (-(r₀/128))) * (((m : ℝ) + 1) * B^m) := by
  classical
  let N := b.window F.number j (r₀^2)
  let u := F.D f v
  let ε := (1+r₀/128)^(-(p : ℝ)) + Real.exp (-(r₀/128))
  let a' := a.filter (fun U => decide (U ≠ N))
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hE (s : List (Op H)) (hs : s.Sublist a) (hSN : ∀ U ∈ s, U ≠ N) :
      ‖N (s.prod u) - s.prod u‖ ≤ B^s.length * ε := by
    have hsM := hs.length_le.trans ha
    have hOrd : p + s.length*ℓ ≤ p + m*ℓ := Nat.add_le_add_left (Nat.mul_le_mul_right ℓ hsM) p
    have hsMap (U : Op H) (hU : U ∈ s) (k : ℕ) (hk : k ∈ Icc p (p + s.length*ℓ)) :=
      hLetter U (hs.subset hU) (hSN U hU) k ⟨hk.1, hk.2.trans hOrd⟩
    rw [mul_comm]
    exact displaced_product_window_le F b j hr hη hf hMean hMargin le_rfl hB hsMap
      (number_graph_mono F hOrd le_rfl hv)
  have hNorm' (U : Op H) (hU : U ∈ a) : ‖U‖ ≤ B := by
    by_cases hUN : U = N
    · rw [hUN]
      exact (Fields.plateauWindow_spec b F.number j (r₀^2)).2.2.1.trans hB
    · exact hNorm U hU hUN
  have hErase : ‖a.prod u - a'.prod u‖ ≤ (m : ℝ) * B^m * ε :=
    (erase_window_word_le (· = N) u a hB hε hNorm'
      (fun s hs hn Q hQ => hQ.symm ▸ hE s hs hn)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast ha) (pow_le_pow_right₀ hB ha) (by positivity) (by positivity)) hε)
  have hErased : ‖N (a'.prod u) - a'.prod u‖ ≤ B^m * ε :=
    (hE a' List.filter_sublist (fun U hU => of_decide_eq_true (List.mem_filter.mp hU).2)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (List.filter_sublist.length_le.trans ha)) hε)
  let T := F.number.bounded (lossSymbol b j (r₀^2))
  have hT : ‖T‖ ≤ 1 := norm_loss_le F.number b j _
  change ‖N (a.prod u) - a.prod u‖ ≤ ε * _
  rw [norm_sub_rev, ← loss_apply F.number b j]
  change ‖T (a.prod u)‖ ≤ _
  have hSplit : T (a.prod u) = T (a.prod u - a'.prod u) + T (a'.prod u) := by
    rw [← map_add, sub_add_cancel]
  rw [hSplit]
  have h₁ : ‖T (a.prod u - a'.prod u)‖ ≤ (m : ℝ) * B^m * ε :=
    (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans hErase)
  have h₂ : ‖T (a'.prod u)‖ ≤ B^m * ε := by
    dsimp only [T]
    rw [loss_apply, norm_sub_rev]
    exact hErased
  calc
    _ ≤ (m : ℝ) * B^m * ε + B^m * ε := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- The physical number-window estimate for every applied word of bounded length.
Only the four other letters need an ambient bound and a displaced graph bound. -/
theorem physical_window_products_no_number_map_eventually {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J)
    (centres : ℝ → Set Amp) (A : ℕ → Op x.H)
    (hA : ∀ j ≥ d.s.floor, (d.data.windows.fit j).operator = everywhere (A j))
    {m ℓ p n : ℕ} {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 ≤ γ)
    (hGap : (m : ℝ)*γ + n < (p : ℝ))
    (hCentres : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      Amplitude (toAmp units y) ∧ ∃ η > (0 : ℝ),
        rawMean x.F.number (nativeVector (x := x) j (native R j y)) ≤
          (r j)^2 * (d.data.windows.counts.edge j - η) ∧
            d.data.windows.counts.edge j ≤ r j * η^2)
    (hBounds : ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor, active R j →
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      let E := h.energy.window (h.activeEnergy j) j 1
      ∀ U ∈ [A j, h.correction j, h.Z j, E], ‖U‖ ≤ C * R^γ ∧
        ∀ k ∈ Set.Icc p (p + m*ℓ), ∀ w D, x.F.number.graphBound (k + ℓ : ℕ) w D →
          x.F.number.graphBound k ((x.F.D g).symm (U (x.F.D g w))) ((C * R^γ) * D)) :
    ∀ᶠ R : ℝ in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor,
      let g := R • dilate (length c R) (toAmp units y)
      let h := d.data.windows
      let E := h.energy.window (h.activeEnergy j) j 1
      let N := physicalWindow x h.counts j
      (h.fit j).operator = everywhere (A j) ∧
      ∀ a : List (Op x.H), a.length ≤ m → (∀ U ∈ a, U ∈ [A j, h.correction j, h.Z j, E, N]) →
        ∀ v, QG.Canonical.BH.residualBall x R (p + m*ℓ) v →
          active R j → ‖N (a.prod (x.F.D g v)) - a.prod (x.F.D g v)‖ ≤ (R^n)⁻¹ := by
  have hRapid := active_window_price_eventually (C := ((m : ℝ) + 1) * C^m)
    (d := (m : ℝ)*γ) (n := (n : ℝ)) (by positivity) p hGap
  filter_upwards [hCentres, hBounds, hRapid, eventually_ge_atTop (1 : ℝ)] with R hY hP hD hR₁ y hy j hj
  refine ⟨hA j hj, ?_⟩
  intro a ha hMem v hv hActive
  let g := R • dilate (length c R) (toAmp units y)
  let h := d.data.windows
  let E := h.energy.window (h.activeEnergy j) j 1
  let N := physicalWindow x h.counts j
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  obtain ⟨hAmp, η, hη, hMean, hMargin⟩ := hY y hy j hj hActive
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hg : Amplitude g := amplitude_smul (R : ℂ) (dilate_valid hL hAmp)
  have hr : 0 < r j := by unfold r; positivity
  change rawMean x.F.number (x.F.D (r j • dilate (length c (r j)) (native R j y)) x.F.o) ≤ _ at hMean
  rw [physical_amp_eq hR j y, NativeCoherentPlane.coherent_mean_eq x.F hg] at hMean
  have hB : 1 ≤ C * R^γ := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hR₁ hγ)
  have hNonN (U : Op x.H) (hU : U ∈ a) (hUN : U ≠ N) : U ∈ [A j, h.correction j, h.Z j, E] := by
    have hSplit : U ∈ [A j, h.correction j, h.Z j, E] ++ [N] := hMem U hU
    exact (List.mem_append.mp hSplit).resolve_right (by simpa only [List.mem_singleton] using hUN)
  have hBuild (U : Op x.H) (hU : U ∈ a) (hUN : U ≠ N) :=
    hP y hy j hj hActive U (hNonN U hU hUN)
  have hT := displaced_product_window_no_number_map x.F h.counts j hr hη hg hMean hMargin ha hB
    (fun U hU hUN => (hBuild U hU hUN).1) (fun U hU hUN => (hBuild U hU hUN).2) hv.1
  refine hT.trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hR.le, mul_comm γ]
  simpa only [mul_assoc, Real.rpow_neg hR.le, Real.rpow_natCast] using hD j hActive

end QG.Scalar.Geometry.PhysicalNumberWindow
