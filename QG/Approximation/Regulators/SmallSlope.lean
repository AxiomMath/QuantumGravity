import QG.Approximation.Regulators.SlopeEntries
import QG.Approximation.Regulators.BandPowers

/-! At a fixed rectangle compare positive and zero exterior slope. The constants precede the choice of shape, the two spectral realizations and the entire product list. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

namespace BandList

variable {A : Counts} {I : BandList A} {c : Constants} {δ : ℝ} {t : Parameter × Parameter}
    {x : Outcome (oscillatorSpace (A.g+A.s))}

theorem Benchmark.time (h : I.Benchmark c δ t x) :
    FlightOrder (occupationBasis c.quantum (coordinates (A.g+A.s))) 1
      (fun p => bandPower I.r p + 1) x.energy := by
  let b := occupationBasis c.quantum (coordinates (A.g+A.s))
  refine band_flight _ h.positive (fun k hk => ?_)
  obtain ⟨y,hy,he⟩ := h.columns k
  refine ⟨bandSlope I.r δ * level k - bandEnergy I.r δ,?_⟩
  have heq : y = (bandSlope I.r δ * level k - bandEnergy I.r δ) • b k := by
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr y i = b.repr ((bandSlope I.r δ * level k - bandEnergy I.r δ) • b k) i
    rw [show b.repr y i = I.shifted δ t i k from he i,I.high δ t i k hk,
      ← Complex.coe_smul,map_smul,b.repr_self,lp.coeFn_smul,Pi.smul_apply,lp.single_apply]
    by_cases hi : i = k
    · subst i; simp
    simp [diagEntry_ne _ hi,hi]
  exact heq ▸ hy

theorem vector_power (I : BandList A) (c : Constants) (t : Parameter × Parameter) (p : ℕ) :
    InPower (occupationBasis c.quantum (coordinates (A.g+A.s))) p (I.vectorAt c t)
      (bandPower I.r p) := by
  let b := occupationBasis c.quantum (coordinates (A.g+A.s))
  have hu : ‖I.vectorAt c t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,vectorAt,bandVector,basis_sum_norm_sq]
    exact (I.valid t).unit
  apply (weightBoundIff b shiftLevel p _ (bandPower_pos ..).le).mpr
  intro s
  convert low_power b I.r p (I.vectorAt c t) s ?_ using 1
  · rw [hu,mul_one]
  intro i _
  by_cases hi : level i ≤ I.r
  · exact .inl hi
  right
  change b.repr (bandVector b I.r (I.f t)) i = 0
  rw [repr_bandVector,ite_eq_right hi]

theorem small_slope (I : BandList A) (c : Constants) (j : ℕ) (v : WordTest)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (θ : Box j j) x y,
      I.Benchmark c δ (boxParameters θ) x → I.Benchmark c 0 (boxParameters θ) y →
        MixedCost (g := A.g) (s := A.s) c.quantum (coordinates (A.g+A.s)) x.energy y.energy
          x.vacuum y.vacuum v.k v.m v.α v.R ε := by
  obtain ⟨C,hC,h⟩ := I.orders j
  obtain ⟨K,hK,hk⟩ := polynomial_test (g := A.g) (s := A.s) c.quantum (coordinates _)
    I.r 1 v.k v.m le_rfl C (fun p => bandPower I.r p + 1) v.pos v.radius
  let R := bandPower I.r (productOrder 1 v.k v.m)
  have hR : 0 < R := bandPower_pos ..
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h1,small_cost he (K*C*max 1 R)] with δ hd hl hb θ x y hx hy
  have hδ : 0 < δ := hd
  have h₀ := h 0 ⟨le_rfl,zero_le_one⟩ θ
  have h₁ := h δ ⟨hδ.le,hl⟩ θ
  dsimp only at h₁
  rw [← I.shift_zero (boxParameters θ)] at h₁
  have hs := I.vector_power c (boxParameters θ) (productOrder 1 v.k v.m)
  rw [hx.vacuum,hy.vacuum]
  refine (hk ⟨⟨h₁.1,hx.columns,hx.time⟩,⟨h₀.1,hy.columns,hy.time⟩,h₁.2⟩ hs
    (by rw [sub_self]; exact .zero _ _ (mul_nonneg (mul_nonneg hC.le hδ.le) hR.le))).mono
      le_rfl le_rfl le_rfl ?_
  exact (show K * (C * δ) * max 1 R = δ * (K*C*max 1 R) by ring).trans_le hb.le

end BandList
end QG.Approximation
