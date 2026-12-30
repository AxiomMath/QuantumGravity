import QG.Approximation.Symbols.Limits
import QG.Approximation.Symbols.Old
import QG.Approximation.Symbols.RayChange

/-! Annular additions give exactly the homogeneous response at every sufficiently large scale. Truncated old columns can be retained in any of the labels. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {g s a b A K : ℕ} {M : ℝ} {D : Direction} {p q : Columns g s}
  {u : ℝ → Columns g s}

structure Annular (q : Columns g s) : Prop where
  inner : ∃ δ : ℝ, 0 < δ ∧ ∀ j i k, ‖k‖ ≤ δ → unshaped q j i k = 0
  outer : ∃ B : ℝ, 0 < B ∧ BandLimited B q

def Dilates (q : Columns g s) (K : ℕ) (u : ℝ → Columns g s) :=
  ∀ R, 0 < R → ∀ j i k, unshaped (u R) j i k = (R⁻¹^K) • unshaped q j i (R⁻¹ • k)

def ideal (D : Direction) (A : ℕ) (q : Columns g s) : Signals g s a b :=
  fun j i x =>
    let θ := fieldShape j x.1
    ((-‖x.2‖^2)^A) • (Real.sqrt (rayScale D θ x.2 ^ 3) •
      unshaped q j i (rayChange D θ x.2))

theorem Annular.exact (hq : Annular q) (hu : Dilates q K u)
    (D : Direction) (a b A : ℕ) :
    ∀ᶠ R in atTop, (tuned D A K R (u R) : Signals g s a b) = ideal D A q := by
  obtain ⟨δ,hδ,h⟩ := hq.inner
  filter_upwards [eventually_gt_atTop (0:ℝ),exterior_limit D a hδ,exterior_limit D b hδ]
    with R hR ha hb
  funext j i x
  rcases x with ⟨θ,k⟩
  have hs : let t := fieldShape j θ
            let y := D.flow.change (parameter t).val (R • k)
            (R⁻¹ • y = rayChange D t k ∧
              jacobian D (parameter t) (R • k) = Real.sqrt (rayScale D t k ^ 3)) ∨
            (‖R⁻¹ • y‖ ≤ δ ∧ ‖rayChange D t k‖ ≤ δ) := by
    cases j
    · exact ha θ.1 k
    · exact ha θ.1 k
    · exact hb θ.2 k
    · exact hb θ.2 k
  dsimp only at hs
  simp only [tuned,modified,read_channel,hu _ hR,ideal]
  rcases hs with ⟨he,hj⟩|⟨hy,hk⟩
  · rw [he,hj,smul_smul,smul_smul,smul_smul,inv_pow]
    congr 1
    field_simp
  rw [h _ _ _ hy,h _ _ _ hk]
  simp only [smul_zero]

theorem Annular.support (hq : Annular q) (D : Direction) (a b A : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j i, ∀ θ : Box a b, ∀ k : Space3, L < ‖k‖ →
      ideal D A q j i (θ,k) = 0 := by
  obtain ⟨B,hB,hb⟩ := hq.outer
  refine ⟨max (stretch a) (stretch b)*B,mul_nonneg
    ((stretch_pos a).le.trans (le_max_left _ _)) hB.le,fun j i θ k hk => ?_⟩
  have hj : stretch (fieldBox a b j) ≤ max (stretch a) (stretch b) := by
    cases j <;> simp [fieldBox]
  have ht := lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right hj hB.le).trans_lt hk).trans_le
    (ray_bounds D (fieldShape j θ) k).2) (stretch_pos _).le
  simp only [ideal,hb j i _ ht,smul_zero]

theorem Annular.signal (hq : Annular q) (hu : Dilates q K u)
    (hp : BandLimited M p) (hK : K < 2*A) (D : Direction) (a b : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ SignalLimit D A K (fun R => p + u R) (ideal (a := a) (b := b) D A q) L := by
  obtain ⟨L₀,hL₀,hp'⟩ := hp.shaped D a b
  obtain ⟨L₁,_,hq'⟩ := hq.support D a b A
  have hold : ShapedBand D a b L₀ p := hp'
  have he := hq.exact hu D a b A
  have hc (j i) : Continuous (ideal (a := a) (b := b) D A q j i) := by
    obtain ⟨R,hR⟩ := he.exists
    rw [← hR]
    exact tuned_continuous _ _ _ _ _ _ _
  refine ⟨max L₀ L₁,hL₀.trans (le_max_left ..),hc,fun j i x => ?_,?_⟩
  · have ht := (hold.vanish hK j i x).add (((hc j i).tendsto x).comp
      (tendsto_snd (f := atTop (α := ℝ))))
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [he.prod_inl (𝓝 x)] with z hz
    rw [tuned_add,hz]
    rfl
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with R hR hr
  intro j i θ k hk
  rw [tuned_add,hR,hold.support hr _ _ _ _ ((le_max_left ..).trans_lt hk),
    hq' _ _ _ _ ((le_max_right ..).trans_lt hk),add_zero]

end QG.Approximation
