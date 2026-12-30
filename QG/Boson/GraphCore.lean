import QG.Boson.PowerCore
import QG.Boson.Free

/-! Cores in the actual energy, joint energy and number graphs.
The cutoff is on each momentum, with no uniform occupation cutoff. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel

variable {H : Hilbert} {h s p : ℝ}

/-- Each particle costs h |k| plus s, with s=1 for E+N. -/
def shellEnergy (h s : ℝ) : ShellObservable ℝ where
  value _ k := ∑ j, (h * ‖k j‖ + s)
  measurable _ := by fun_prop
  perm _ σ k := Equiv.sum_comp σ fun i => h * ‖k i‖ + s

theorem shellEnergy_value (h s : ℝ) {n : ℕ} (k : Shell n) :
    (shellEnergy h s).value n k = (freeTotal h k).1 + n * s := by
  simp [shellEnergy, Finset.sum_add_distrib, freeTotal_time]

private theorem shellEnergy_growth (hh : 0 < h) (hs : 0 ≤ s) (hp : 0 ≤ p)
    {f : ℝ → ℂ} (hf : ∀ x ≥ 0, ‖f x‖ ≤ (1 + x) ^ p) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n), (∀ j, ‖k j‖ ≤ R) →
      ‖f ((shellEnergy h s).value n k)‖ ≤ C ^ (n+1) := by
  let a := h * |R| + s
  have ha : 0 ≤ a := by unfold a; positivity
  have hone : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  have hc := Real.one_le_rpow hone hp
  refine ⟨_, hc, ?_⟩
  intro n k hk
  let x := (shellEnergy h s).value n k
  have hx : 0 ≤ x := by
    change 0 ≤ ∑ j, (h * ‖k j‖ + s)
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hb : x ≤ n * a := by
    have hi (i : Fin n) : h * ‖k i‖ + s ≤ a :=
      add_le_add_left (mul_le_mul_of_nonneg_left ((hk i).trans (le_abs_self _)) hh.le) _
    change ∑ i, (h * ‖k i‖ + s) ≤ n * a
    apply (Finset.sum_le_sum fun j _ => hi j).trans_eq
    simp
  refine (hf x hx).trans ((Real.rpow_le_rpow (by linarith)
    ((add_le_add_right hb 1).trans (one_add_mul_le_pow (by linarith : -2 ≤ a) n)) hp).trans ?_)
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (n : ℝ), Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_right₀ hc (Nat.le_succ _)

namespace Sectors
variable (S : Sectors H)

def annularSpan (h : ℝ) : Submodule ℂ H.E :=
  Submodule.span ℂ ((fun z => S.expVec (amplitude h z)) '' {z | BoundedLabel h z})

def AnnularCore (h : ℝ) (A : PartialOp H) : Prop :=
  S.annularSpan h ≤ A.domain ∧
    ∀ v : A.domain, ∀ ε > (0 : ℝ), ∃ w : A.domain, (w : H.E) ∈ S.annularSpan h ∧
      ‖(v : H.E) - w‖ ^ 2 + ‖A v - A w‖ ^ 2 < ε ^ 2

private theorem core_of_shellEnergy (hh : 0 < h) (hs : 0 ≤ s) (hp : 0 ≤ p)
    {f : ℝ → ℂ} (hm : Measurable f) (hf : ∀ x ≥ 0, ‖f x‖ ≤ (1+x)^p)
    (A : PartialOp H)
    (hg : ∀ v w, Graph A v w ↔ ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = f ((shellEnergy h s).value n k) • S.wave n v k) :
    S.AnnularCore h A := by
  let r (n : ℕ) := f ∘ (shellEnergy h s).value n
  have hr (n : ℕ) : Measurable (r n) := hm.comp ((shellEnergy h s).measurable n)
  have hperm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : r n (k ∘ σ) = r n k :=
    congrArg f ((shellEnergy h s).perm n σ k)
  have hb := shellEnergy_growth hh hs hp hf
  refine ⟨Submodule.span_le.mpr ?_, PowerCore.graph_approx S hh A r hr hperm hb hg⟩
  rintro _ ⟨z,hz,rfl⟩
  exact PowerCore.expVec_mem_domain S hh A r hr hperm hb hg hz

private theorem norm_power (p : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    ‖(((1+x)^p : ℝ) : ℂ)‖ ≤ (1+x)^p := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) p)]

def jointEnergy (h s : ℝ) : Spectrum H := (shellEnergy h s).spectral S

theorem joint_power_core (hh : 0 < h) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    S.AnnularCore h ((S.jointEnergy h s).power p) := by
  apply S.core_of_shellEnergy hh hs hp (by fun_prop) (norm_power p)
  exact (shellEnergy h s).spectral_graph S (f := fun x => (((1+x)^p : ℝ) : ℂ)) (by fun_prop)

theorem energy_power_core (hh : 0 < h) (hp : 0 ≤ p) :
    S.AnnularCore h ((S.fock h).energy.power p) := by
  apply S.core_of_shellEnergy hh le_rfl hp (s := 0) (by fun_prop) (norm_power p)
  intro v w
  rw [Spectrum.power, S.energy_graph (by fun_prop)]
  simp [shellEnergy_value]

theorem energy_root_core (hh : 0 < h) : S.AnnularCore h (S.fock h).energy.root := by
  have he (x : ℝ) (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ≤ (1+x)^(1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), Real.rpow_one]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  apply S.core_of_shellEnergy hh (s := 0) le_rfl zero_le_one (by fun_prop) he
  intro v w
  rw [Spectrum.root, S.energy_graph (by fun_prop)]
  simp [shellEnergy_value]

theorem annular_dense (hh : 0 < h) : Dense (S.annularSpan h : Set H.E) := by
  intro v
  have hv : Graph ((S.fock h).energy.power 0) v v := by
    rw [Spectrum.power, S.energy_graph (by fun_prop)]
    simp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, he⟩ := (S.energy_power_core hh (le_refl 0)).2 ⟨v,hv.choose⟩ ε hε
  refine ⟨w,hw,?_⟩
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt he)

end Sectors
end QG.Boson
