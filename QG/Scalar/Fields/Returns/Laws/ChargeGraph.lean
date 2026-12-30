import QG.Scalar.Fields.Operators.Poisson
import QG.Spectral.Core

/-! Joint-charge tests of arbitrary polynomial growth, controlled by one
maximal energy graph. The scaling identity uses the spectral identification. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert} {c : Constants} {x : Realized c} {j : ℝ}
  {h : ℝ} (F : Fock H h)

theorem charge_power (j : ℝ) (v w : H.E) :
    Graph (F.energy.power j) v w ↔
      Graph (F.charge.mult (powerSymbol j ∘ Prod.fst)) v w := by
  have ht := transportMarginal (A := F.charge) (D := F.energy)
    (U := LinearIsometryEquiv.refl ℂ H.E) measurable_fst
    (fun s hs u => congrArg (fun T : Op H => T u) (F.totalEnergy s hs).symm)
  exact (transportGraph ht (powerMeas j) v w).symm.trans
    (marginalGraph _ measurable_fst (powerMeas j) v w)

theorem charge_test (hh : 0 < h) {v w : H.E} (hw : Graph (F.energy.power j) v w)
    {f : Four → ℂ} (hf : BorelWeight j f) :
    Integrable f (F.charge.law v) ∧ ∃ u, Graph (F.charge.mult f) v u ∧ ‖u‖ ≤ ‖w‖ := by
  let := F.charge.finite v
  have hc : ∀ᵐ p ∂F.charge.law v, p ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl v).mpr (by rw [charge_future F hh.le, zero_apply])
  have hb : ∀ᵐ p ∂F.charge.law v, ‖f p‖ ≤ 1 * ‖(powerSymbol j ∘ Prod.fst) p‖ := by
    filter_upwards [hc] with p hp
    simp only [Function.comp_apply, powerSymbol, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hf.2 p hp).trans (le_abs_self _)
  obtain ⟨u,hu,hb'⟩ := graphOfDomination hf.1 ((powerMeas j).comp measurable_fst)
    ((charge_power F j v w).mp hw) zero_le_one hb
  exact ⟨((multMem _ hf.1 v).mp hu.choose).integrable (by norm_num), u, hu, by simpa using hb'⟩

theorem charge_difference (hh : 0 < h) (hj : 0 ≤ j) {v q u z : H.E}
    (hq : Graph (F.energy.power j) q z) (hu : Graph (F.energy.power j) (v - q) u)
    {f : Four → ℂ} (hf : BorelWeight j f) :
    Integrable f (F.charge.law v) ∧ Integrable f (F.charge.law q) ∧
    ‖(∫ p, f p ∂F.charge.law v) - ∫ p, f p ∂F.charge.law q‖ ≤ (‖v‖ + ‖z‖) * ‖u‖ := by
  have hv : Graph (F.energy.power j) v (u + z) := by
    have hg : Graph (F.energy.power j) (v - q + q) (u + z) :=
      graphMem.mpr ((F.energy.power j).graph.add_mem (graphMem.mp hu) (graphMem.mp hq))
    rwa [sub_add_cancel] at hg
  obtain ⟨hi,y,hy,_⟩ := charge_test F hh hv hf
  obtain ⟨hi',b,hb,hb'⟩ := charge_test F hh hq hf
  obtain ⟨_,a,ha,ha'⟩ := charge_test F hh hu hf
  rw [← graphUnique (graphSub hy hb) ha] at ha'
  refine ⟨hi,hi',?_⟩
  rw [← graphDiag F.charge hf.1 hy, ← graphDiag F.charge hf.1 hb,
    show ⟪v,y⟫_ℂ - ⟪q,b⟫_ℂ = ⟪v,y - b⟫_ℂ + ⟪v - q,b⟫_ℂ by
      rw [inner_sub_left, inner_sub_right]; abel, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))) ?_)
  rw [mul_comm ‖z‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (powerExpansive (freeOrbit F hh).positive hj hu) hb'
      (norm_nonneg _) (norm_nonneg _))

theorem charge_tv (hh : 0 < h) (v : ℕ → H.E) (q : H.E)
    (hv : ∀ᶠ n in atTop, ‖v n‖ = 1)
    (hq : ∀ j : ℝ, 0 ≤ j → q ∈ (F.energy.power j).domain)
    (hd : ∀ j : ℝ, 0 ≤ j → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, F.energy.graphBound j (v n - q) δ) :
    WeightedTV (fun n => F.charge.law (v n)) (F.charge.law q) := by
  intro j hj ε hε
  obtain ⟨z,hz⟩ := graphExists.mp (hq j hj)
  have hp : 0 < 1 + ‖z‖ := by positivity
  filter_upwards [hv, hd j hj (ε / 2 / (1 + ‖z‖)) (by positivity)] with n hn h
  intro f hf
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨hi,hi',hb⟩ := charge_difference F hh hj hz hu hf
  refine ⟨hi,hi',hb.trans_lt ?_⟩
  rw [hn, mul_comm]
  exact ((le_div_iff₀ hp).mp he).trans_lt (half_lt_self hε)

theorem scaled_charge_law (c : Constants) (S : Sectors H) {L : ℝ} (hL : 0 < L) (v : H.E) :
    ((S.fock c.hbar).charge.law v).map (fun p => L • p) =
      (S.fock c.hbar).charge.law ((S.scaling L).symm v) := by
  let A := (S.fock c.hbar).charge
  let T := freeOrbit (S.fock c.hbar) c.quantum
  let := A.finite v
  let := A.finite ((S.scaling L).symm v)
  apply charDetermines c.quantum
  intro a
  rw [integral_map (by fun_prop : Measurable (fun p : Four => L • p)).aemeasurable
    (charBB _ _).1.aestronglyMeasurable]
  have he (p : Four) : character c.hbar a (L • p) = character c.hbar (L • a) p := by
    simp only [character, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right]
    ring_nf
  simp_rw [he]
  rw [← boundedDiag A (charBB _ _), ← boundedDiag A (charBB _ _), ← T.spectral, ← T.spectral]
  rw [← (S.scaling L).inner_map_map ((S.scaling L).symm v) (T.V a ((S.scaling L).symm v)),
    S.scaling_translates c.quantum hL, LinearIsometryEquiv.apply_symm_apply]

/-- Physical exit charges in the comoving spectral chart. -/
theorem scaled_exit_law (w : Field x) (d : History) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (b : ℝ) :
    scaledLaw w d L b = x.F.charge.law
      ((x.F.scaling L).symm (x.energyMap (exitRun w d L b x.o))) := by
  unfold scaledLaw exitLaw
  rw [← transportLaw x.Q.charges, hF, show x.θ.boundary.fock = S.fock c.hbar from hF]
  exact scaled_charge_law c S hL _

end QG.Scalar.Fields
