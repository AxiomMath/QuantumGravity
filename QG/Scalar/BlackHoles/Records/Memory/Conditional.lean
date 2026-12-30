import QG.Scalar.BlackHoles.Records.Memory.Jordan
import QG.Scalar.BlackHoles.Records.Memory.Mixture
import QG.Scalar.BlackHoles.Records.Memory.Triangle

/-! Uniform conditional entropy continuity with the dimension of the small leg only. -/

noncomputable section
open Filter
open scoped Classical Topology
namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H K L : Hilbert}

def mixingWeight (t : ℝ) := t / (1+t)

def binaryEntropy (p : ℝ) := entropyWeight p + entropyWeight (1-p)

/-- Modulus at half the unhalved predual budget. -/
def conditionalModulus (k : ℕ) (t : ℝ) :=
  2 * t * Real.log k + 2 * (1+t) * binaryEntropy (mixingWeight t)

theorem conditionalModulus_zero (k : ℕ) : conditionalModulus k 0 = 0 := by
  simp [conditionalModulus, binaryEntropy, mixingWeight, entropyWeight]

theorem conditionalModulus_tendsto (k : ℕ) :
    Tendsto (conditionalModulus k) (𝓝 0) (𝓝 0) := by
  nth_rw 2 [← conditionalModulus_zero k]
  change ContinuousAt (conditionalModulus k) 0
  unfold conditionalModulus binaryEntropy mixingWeight
  rw [show entropyWeight = Real.negMulLog from rfl]
  fun_prop (disch := norm_num)

theorem mixingWeight_mem {t : ℝ} (ht : 0 < t) : mixingWeight t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg ht.le (by positivity), (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)⟩

theorem common_mixture [FiniteDimensional ℂ L.E] {ρ σ : State L} {t : ℝ} (ht : 0 < t)
    (hd : predual ρ σ ≤ 2*t) :
    let p := mixingWeight t
    ∃ u v ω : State L,
      (∀ T, ω.read T = ((1-p:ℝ):ℂ) * ρ.read T + (p:ℂ) * u.read T) ∧
      (∀ T, ω.read T = ((1-p:ℝ):ℂ) * σ.read T + (p:ℂ) * v.read T) := by
  obtain ⟨v,u,h⟩ := signed_states ht hd
  obtain ⟨ω,hω⟩ := binary_mixture ρ u (mixingWeight_mem ht)
  refine ⟨u,v,ω,hω,fun T => ?_⟩
  rw [hω,sub_eq_iff_eq_add.mp (h T)]
  have hne : (1:ℂ) + t ≠ 0 := by exact_mod_cast (show (1:ℝ) + t ≠ 0 by positivity)
  unfold mixingWeight
  push_cast
  field_simp
  ring

variable [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E] [FiniteDimensional ℂ L.E]

theorem conditional_le_rank (J : Split H K L) {ρ : State L} {a : State H}
    (ha : Reduced J.left.pull ρ a) :
    |entropy ρ - entropy a| ≤ Real.log (Module.finrank ℂ K.E) := by
  obtain ⟨b,hb⟩ := channelState J.right ρ
  exact (entropy_triangle J ha (fun T => (hb T).symm)).trans (entropy_le_log_rank (finiteEntropy b))

omit [FiniteDimensional ℂ K.E] in
private theorem conditional_mixture (J : Split H K L) {ρ u ω : State L} {a b c : State H}
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.left.pull u b) (hc : Reduced J.left.pull ω c)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ T, ω.read T = ((1-p:ℝ):ℂ) * ρ.read T + (p:ℂ) * u.read T) :
    |(entropy ω - entropy c) -
      (p * (entropy u - entropy b) + (1-p) * (entropy ρ - entropy a))| ≤ binaryEntropy p := by
  have hm' (T) : c.read T = ((1-p:ℝ):ℂ) * a.read T + (p:ℂ) * b.read T := by
    rw [hc,hm,ha,hb]
  obtain ⟨h₁,h₂⟩ := entropy_mixture hp hm
  obtain ⟨h₃,h₄⟩ := entropy_mixture hp hm'
  unfold binaryEntropy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem modulus_arithmetic {r s x y z k t : ℝ} (ht : 0 < t)
    (hx : |x| ≤ k) (hy : |y| ≤ k)
    (hr : |z - (mixingWeight t * x + (1-mixingWeight t) * r)| ≤ binaryEntropy (mixingWeight t))
    (hs : |z - (mixingWeight t * y + (1-mixingWeight t) * s)| ≤ binaryEntropy (mixingWeight t)) :
    |r-s| ≤ 2 * t * k + 2 * (1+t) * binaryEntropy (mixingWeight t) := by
  have hpos : 0 < 1+t := by positivity
  have scale (a b : ℝ) :
      (1+t) * (z - (mixingWeight t * a + (1-mixingWeight t) * b)) = (1+t)*z - t*a - b := by
    unfold mixingWeight
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_left hr hpos.le
  have h₂ := mul_le_mul_of_nonneg_left hs hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, scale, abs_of_pos hpos] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left hx ht.le
  have h₄ := mul_le_mul_of_nonneg_left hy ht.le
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht] at h₃ h₄
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

/-- The reference dimension controls the modulus even for exponentially large records.
The states can use different presentations and the output leg can vary with the cut. -/
theorem conditional_continuity (J : Split H K L) {ρ σ : State L} {a b : State H}
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.left.pull σ b)
    {t : ℝ} (ht : 0 < t) (hd : predual ρ σ ≤ 2*t) :
    |(entropy ρ - entropy a) - (entropy σ - entropy b)| ≤
      conditionalModulus (Module.finrank ℂ K.E) t := by
  obtain ⟨u,v,ω,hu,hv⟩ := common_mixture ht hd
  obtain ⟨x,hx⟩ := channelState J.left u
  obtain ⟨y,hy⟩ := channelState J.left v
  obtain ⟨w,hw⟩ := channelState J.left ω
  have hu' : Reduced J.left.pull u x := fun T => (hx T).symm
  have hv' : Reduced J.left.pull v y := fun T => (hy T).symm
  have hω' : Reduced J.left.pull ω w := fun T => (hw T).symm
  exact modulus_arithmetic ht (conditional_le_rank J hu') (conditional_le_rank J hv')
    (conditional_mixture J ha hu' hω' (mixingWeight_mem ht) hu)
    (conditional_mixture J hb hv' hω' (mixingWeight_mem ht) hv)

end QG.Scalar.Records
