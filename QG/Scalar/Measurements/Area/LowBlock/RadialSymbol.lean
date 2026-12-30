import QG.Scalar.Measurements.Area.LowBlock.BoxFunctions
import QG.Scalar.Measurements.Area.LowBlock.Window

/-! Polynomial approximation of the windowed radial symbol on one scaled shell. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.LowBlock

open Set

/-- The windowed radial symbol of the physical dyadic cutoff on one scaled shell. -/
def radialSymbol (n : ℕ) (a d X Y Z : ℝ) : ℝ :=
  radialWindow Z * (QG.Boson.dyadicCut n).rho (a * Real.sqrt (X+Y+Z)) *
    (QG.Boson.dyadicCut n).mu (d * Real.sqrt X) *
    (QG.Boson.dyadicCut n).mu (d * Real.sqrt Y) *
    (QG.Boson.dyadicCut n).mu (d * Real.sqrt Z) /
    (Real.sqrt (Real.sqrt X * Real.sqrt Y * Real.sqrt Z) *
      (Real.sqrt X+Real.sqrt Y+Real.sqrt Z))

private def radialBox (N : ℕ) (s : ℝ × ℝ) : Set (Fin 3 → ℝ) :=
  {x | s.1 ∈ Icc 0 (N : ℝ) ∧ s.2 ∈ Icc 0 (N : ℝ) ∧
    x 0 ∈ Icc (1/(N : ℝ)) (N : ℝ) ∧ x 1 ∈ Icc (1/(N : ℝ)) (N : ℝ) ∧
    x 2 ∈ Icc 0 (N : ℝ)}

private theorem powerBound_of_mem {f : ℝ × ℝ → (Fin 3 → ℝ) → ℝ}
    (h : ∀ N s x, x ∈ radialBox N s → f s x ∈ Icc 0 (N : ℝ)) :
    PowerBound radialBox f := by
  refine ⟨1,0,fun N _ s x hx => ?_⟩
  have h' := h N s x hx
  simpa only [pow_one, abs_of_nonneg h'.1] using h'.2

private theorem positive_of_mem {f : ℝ × ℝ → (Fin 3 → ℝ) → ℝ}
    (h : ∀ N s x, x ∈ radialBox N s → f s x ∈ Icc (1/(N : ℝ)) (N : ℝ)) :
    PowerPositive radialBox f :=
  ⟨1,0,fun N _ s x hx => by simpa only [pow_one, one_div] using (h N s x hx).1⟩

private theorem approx_of_coordinate (i : Fin 3) :
    BoxApprox radialBox (fun _ x => x i) := by
  apply BoxApprox.coordinate i (powerBound_of_mem ?_)
  intro N s x hx
  have h : ∀ i : Fin 3, x i ∈ Icc 0 (N : ℝ) := by
    intro i
    fin_cases i
    · exact ⟨(by positivity : 0 ≤ 1/(N : ℝ)).trans hx.2.2.1.1, hx.2.2.1.2⟩
    · exact ⟨(by positivity : 0 ≤ 1/(N : ℝ)).trans hx.2.2.2.1.1, hx.2.2.2.1.2⟩
    · exact hx.2.2.2.2
  exact h i

private theorem approx_radialWindow {A ι : Type*} {D : ℕ → A → Set (ι → ℝ)}
    {f : A → (ι → ℝ) → ℝ} (hf : BoxApprox D f) :
    BoxApprox D (fun a x => radialWindow (f a x)) := by
  exact ((BoxApprox.constant 8).mul (hf.sub (BoxApprox.constant (3/4)))).transition.mul
    (((BoxApprox.constant 8).mul ((BoxApprox.constant (5/4)).sub hf)).transition)

private theorem approx_dyadic_mu {A ι : Type*} {D : ℕ → A → Set (ι → ℝ)}
    {f : A → (ι → ℝ) → ℝ} (hf : BoxApprox D f) (n : ℕ) :
    BoxApprox D (fun a x => (QG.Boson.dyadicCut n).mu (f a x)) :=
  ((BoxApprox.constant 2).mul (hf.sub (BoxApprox.constant (5/4)))).transition

private theorem approx_dyadic_rho {A ι : Type*} {D : ℕ → A → Set (ι → ℝ)}
    {f : A → (ι → ℝ) → ℝ} (hf : BoxApprox D f) (n : ℕ) :
    BoxApprox D (fun a x => (QG.Boson.dyadicCut n).rho (f a x)) :=
  (approx_dyadic_mu ((BoxApprox.constant 2).mul hf) n).sub (approx_dyadic_mu hf n)

private def liftRadialZ (Z : ℝ) : ℝ := Z+Real.smoothTransition (2*(3/4-Z))

private theorem liftRadialZ_le {Z : ℝ} (hZ : 0 ≤ Z) : 1/4 ≤ liftRadialZ Z := by
  by_cases h : 1/4 ≤ Z
  · exact h.trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))
  · unfold liftRadialZ
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(3/4-Z))]
    linarith

private theorem liftRadialZ_eq {Z : ℝ} (hZ : 3/4 ≤ Z) : liftRadialZ Z = Z := by
  rw [liftRadialZ, Real.smoothTransition.zero_of_nonpos (by linarith : 2*(3/4-Z) ≤ 0), add_zero]

private theorem radialSymbol_approx (n : ℕ) :
    BoxApprox radialBox (fun s x => radialSymbol n s.1 s.2 (x 0) (x 1) (x 2)) := by
  have hA := BoxApprox.parameter Prod.fst
    (powerBound_of_mem (f := fun s _ => s.1) fun _ _ _ hx => hx.1)
  have hD := BoxApprox.parameter Prod.snd
    (powerBound_of_mem (f := fun s _ => s.2) fun _ _ _ hx => hx.2.1)
  have hX := approx_of_coordinate 0
  have hY := approx_of_coordinate 1
  have hZ := approx_of_coordinate 2
  have hZ' : BoxApprox radialBox (fun _ x => liftRadialZ (x 2)) :=
    hZ.add (((BoxApprox.constant 2).mul ((BoxApprox.constant (3/4)).sub hZ)).transition)
  have hx : PowerPositive radialBox (fun _ x => x 0) := positive_of_mem fun _ _ _ h => h.2.2.1
  have hy : PowerPositive radialBox (fun _ x => x 1) := positive_of_mem fun _ _ _ h => h.2.2.2.1
  have hz : PowerPositive radialBox (fun _ x => liftRadialZ (x 2)) := by
    refine ⟨1,4,fun N hN _ x hx => ?_⟩
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    rw [pow_one]
    exact ((by norm_num : (4 : ℝ)⁻¹ = 1/4) ▸ inv_anti₀ (by norm_num) hN').trans
      (liftRadialZ_le hx.2.2.2.2.1)
  have hR := (hX.add hY |>.add hZ').sqrt (hx.add hy |>.add hz)
  have hRX := hX.sqrt hx
  have hRY := hY.sqrt hy
  have hRZ := hZ'.sqrt hz
  have hDen := ((hRX.mul hRY |>.mul hRZ).sqrt (hx.sqrt.mul hy.sqrt |>.mul hz.sqrt)).mul
    (hRX.add hRY |>.add hRZ)
  have hDenPos := (hx.sqrt.mul hy.sqrt |>.mul hz.sqrt).sqrt.mul
    (hx.sqrt.add hy.sqrt |>.add hz.sqrt)
  have hNum := (approx_radialWindow hZ).mul (approx_dyadic_rho (hA.mul hR) n) |>.mul
    (approx_dyadic_mu (hD.mul hRX) n) |>.mul
    (approx_dyadic_mu (hD.mul hRY) n) |>.mul
    (approx_dyadic_mu (hD.mul hRZ) n)
  apply (hNum.mul (hDen.inv hDenPos)).congr
  intro N s x h
  rw [← div_eq_mul_inv]
  dsimp [radialSymbol]
  by_cases hZlo : 3/4 ≤ x 2
  · rw [liftRadialZ_eq hZlo]
  · simp only [radialWindow_eq_zero_of_le (le_of_not_ge hZlo), zero_mul, zero_div]

/-- Uniform absolute error on the scaled real box, with a common natural
degree exponent and cutoff-independent threshold. The approximating polynomial
may depend on the two scale parameters. -/
theorem exists_radialSymbolPolynomial :
    ∃ C K : ℕ, ∀ N ≥ K, ∀ n : ℕ, ∀ a d : ℝ,
      a ∈ Icc 0 (N : ℝ) → d ∈ Icc 0 (N : ℝ) →
      ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N^C ∧
        ∀ x : Fin 3 → ℝ, x 0 ∈ Icc (1/(N : ℝ)) (N : ℝ) →
          x 1 ∈ Icc (1/(N : ℝ)) (N : ℝ) → x 2 ∈ Icc 0 (N : ℝ) →
          |MvPolynomial.eval x p-radialSymbol n a d (x 0) (x 1) (x 2)| ≤ Real.exp (-(N : ℝ)) := by
  have heq (n : ℕ) : radialSymbol n = radialSymbol 0 := rfl
  obtain ⟨C,K,h⟩ := (radialSymbol_approx 0).2 1
  refine ⟨C,K,fun N hN n a d ha hd => ?_⟩
  obtain ⟨p,hp,hp'⟩ := h N hN (a,d)
  refine ⟨p,hp,fun x hx hy hz => ?_⟩
  rw [heq n]
  simpa only [pow_one] using hp' x ⟨ha,hd,hx,hy,hz⟩

end QG.Scalar.Measurements.Area.LowBlock
