import QG.Recognition.DampingLimits
import QG.Recognition.Normalize

/-! Recovery of finite joint means in the predual norm. The same global trace
factor applies to every density vector and every reference coordinate. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {R : Type}

theorem scaledReading {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) (a : ℝ) (x : V) :
    (⟪(a : ℂ) • x, T ((a : ℂ) • x)⟫_ℂ).re = a ^ 2 * (⟪x, T x⟫_ℂ).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

theorem recoveryBound {σ τ : Density (Idle H R)} {ρ : Density (Idle K R)} {J : Unitary K H}
    (hi : Included J.toLinearIsometry ρ τ) (B : Spectrum K) {b a : ℝ} (hb : 0 < b)
    (hv : ∀ n, τ.vec n = (a : ℂ) • jointCarry R J B (damp b) (σ.vec n)) :
    jointMean ρ B ≤ ENNReal.ofReal (a ^ 2 * (σ.read (jointCarry R J B (cost b))).re) := by
  rw [meanIncluded hi]
  refine iSup_le fun d => ENNReal.ofReal_le_ofReal ?_
  refine hasSum_le ?_ (Complex.hasSum_re (readSum τ _))
    ((Complex.hasSum_re (readSum σ _)).mul_left _)
  intro n
  rw [hv, scaledReading]
  exact mul_le_mul_of_nonneg_left (jointCost J B hb d.property _) (sq_nonneg _)

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {σ : Density (Idle C.H R)}

theorem recoverState (hc : ColumnLimits A.net C.D.S J) (hm : jointMean σ C.D.energy < ⊤) :
    ∃ ρ : ∀ i, Density (Idle (A.H i) R), IncludedLimit A C (asIso J) ρ σ ∧
      Tendsto (fun i => jointMean (ρ i) (A.osc i).dyn.energy)
        A.grid.tail (𝓝 (jointMean σ C.D.energy)) := by
  obtain ⟨b, δ, hb, hδ, hv, hcost⟩ := selectDamping hc hm
  let F := fun i => jointCarry R (J i) (A.osc i).dyn.energy (damp (b i))
  have hf (i) : ‖F i‖ ≤ 1 := jointBound _ _ _ (dampBB (hb i)) zero_le_one (dampBound (hb i))
  have hk (i) (v : Idle C.H R) : F i v = 0 → v = 0 := jointKernel _ _ (hb i) _
  let τ := fun i => normalized σ (F i) (hf i) (hk i)
  choose ρ hi using fun i => pullDensity (J i) (τ i)
  have hl : IncludedLimit A C (asIso J) ρ σ := ⟨τ, hi, normalizedLimit hf hv hk⟩
  refine ⟨ρ, hl, tendsto_of_le_liminf_of_limsup_le (lowerState hc hl) ?_⟩
  let M := (jointMean σ C.D.energy).toReal
  have hu : Tendsto (fun i => ENNReal.ofReal (traceFactor σ (F i) ^ 2 * (M + δ i)))
      A.grid.tail (𝓝 (jointMean σ C.D.energy)) := by
    simpa only [M, one_pow, add_zero, one_mul, ENNReal.ofReal_toReal hm.ne] using
      ENNReal.tendsto_ofReal (((factorLimit hf hv).pow 2).mul (hδ.const_add M))
  rw [← hu.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hcost] with i hi'
  exact (recoveryBound (σ := σ) (hi i) (A.osc i).dyn.energy (a := traceFactor σ (F i))
    (hb i) (fun _ => rfl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi' (sq_nonneg _)))

theorem compareEnergy (hc : ColumnLimits A.net C.D.S J) : EnergyComparison A C (asIso J) :=
  fun _ _ _ => ⟨fun _ h => lowerState hc h, recoverState hc⟩

end QG.Recognition
