import QG.Cutoffs.EnergyOutput
import QG.Recognition.Functional
import QG.Recognition.Weak

/-! Energy graph limits at varying sites with their own identifications.
The negative power on the higher column is a bounded continuous
function. The higher column itself varies over the compact test. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Recognition Spectral

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {U : ∀ i, Unitary (A.H i) C.H} {X : ∀ i, Values (A.H i)} {Z : Values C.H}
    {n : ℕ} {K : Set (Sample n)}

theorem inverseEnergyLimit (hp : Products A C (asIso U)) {q : ℝ} (hq : 0 ≤ q) (v : C.H.E) :
    Tendsto (fun i => carry (U i) (inversePower (A.osc i).dyn.energy q) v)
      A.grid.tail (𝓝 (inversePower C.D.energy q v)) := by
  let f (e : ℝ) : ℂ := ((1 + |e|) ^ (-q) : ℝ)
  have hc : Continuous f := Complex.continuous_ofReal.comp
    ((continuous_const.add continuous_abs).rpow_const
      (fun e => Or.inl (ne_of_gt (by positivity : 0 < 1 + |e|))))
  have hb : IsBoundedBorel f := by
    refine ⟨hc.measurable,1,fun e => ?_⟩
    rw [show f e = (((1 + |e|) ^ (-q) : ℝ) : ℂ) from rfl,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hq)
  exact includedWord hp [.energy f hc hb] v

theorem RawLimit.energyOutputs (h : RawLimit A.grid.tail U X Z)
    (hp : Products A C (asIso U)) (hz : Runs C.D Z) (L : Terms n) (p : ℝ)
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun i z => U i (energyOutput (A.osc i).dyn (X i) L p z))
      (energyOutput C.D Z L p) A.grid.tail K := by
  let q := (⌈p⌉₊ : ℝ) - p
  have hq : 0 ≤ q := sub_nonneg.mpr (Nat.le_ceil p)
  let T i := inversePower (A.osc i).dyn.energy q
  have hb (i) : ‖carry (U i) (T i)‖ ≤ 1 :=
    (carryBound _ _).trans (inversePowerAt (A.osc i).dyn.positive hq).2
  apply compactUniform hK (hz.energyOutputContinuous L p hK)
  intro z hmem
  have hm := movingInput (A := fun a : A.grid.Index × Sample n => carry (U a.1) (T a.1))
    (fun a => hb a.1) (fun v => (inverseEnergyLimit hp hq v).comp tendsto_fst)
    (h.movingTerms hz (energyTerms L ⌈p⌉₊) hK hmem)
  exact hm.congr fun _ => carryAt _ _ _

end QG.Cutoffs
