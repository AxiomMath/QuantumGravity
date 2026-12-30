import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalRest

/-! Pointwise local extensions on common rest totals and their spin
pullbacks. Conjugating the two slots gives the other orientation without
any second regularization. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

variable {r s : ℕ} {K R : KernelRS r s} {ρ B C : ℝ}

def lateReverse (K : KernelRS r s) : KernelRS s r :=
  fun q p j i => conj (K p q i j)

def LateRestTransport (K R : KernelRS r s) : Prop :=
  ∀ p q, massShell p → massShell q → total p = total q → ∀ i j,
    K p q i j = ∑ a, ∑ b, lateRestSpin (total q) q j b *
      R (latePhysicalRest p) (latePhysicalRest q) a b * lateRestSpin (total p) p i a

def LateRestExtension (R : KernelRS r s) (ρ B : ℝ) : Prop :=
  ∀ p q M, total p = (M,0) → total q = (M,0) → M ∈ Icc ρ 1 →
    (∀ a, ρ ≤ ‖p a‖) → (∀ a, ρ ≤ ‖q a‖) → ∀ i j,
      ∃ f : Shell r × Shell s → ℂ,
        (∀ᶠ z in 𝓝 (p,q), ∀ m : ℝ, 0 < m → total z.1 = (m,0) → total z.2 = (m,0) →
          f z = R z.1 z.2 i j) ∧ LateLabJet f (p,q) B

theorem LateRestExtension.mono (h : LateRestExtension R ρ B) (hb : B ≤ C) :
    LateRestExtension R ρ C := by
  intro p q M hp hq hm hl hr i j
  obtain ⟨f,he,hf⟩ := h p q M hp hq hm hl hr i j
  exact ⟨f,he,hf.mono hb⟩

private theorem late_rest_spin_conj {p : Shell r} (hp : massShell p) (i j : Spins r) :
    conj (lateRestSpin (total p) p i j) = lateRestSpin (total p) p i j :=
  boostSpin_conj (inverseBoost (pairBoost (total p) (future_total_of_massShell hp))) p i j

theorem LateRestTransport.reverse (h : LateRestTransport K R) :
    LateRestTransport (lateReverse K) (lateReverse R) := by
  intro q p hq hp he j i
  rw [lateReverse,h p q hp hq he.symm i j]
  simp only [lateReverse,map_mul,map_sum,late_rest_spin_conj hp,late_rest_spin_conj hq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem late_jet_reverse {p : Shell r} {q : Shell s} {f : Shell r × Shell s → ℂ}
    (h : LateLabJet f (p,q) B) :
    LateLabJet (fun z : Shell s × Shell r => conj (f z.swap)) (q,p) B := by
  have hl : LipschitzWith 1 (Prod.swap : Shell s × Shell r → _) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Prod.dist_eq,NNReal.coe_one,one_mul,Prod.fst_swap,Prod.snd_swap,max_comm,le_refl]
  have hs : LateMotion Prod.swap (q,p) 1 :=
    ⟨contDiffAt_snd.prodMk contDiffAt_fst,
      by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=(q,p)) hl⟩
  have hc : LateMotion (fun z : ℂ => conj z) (f (p,q)) 1 := by
    refine (LateMotion.linear (Complex.conjCLE : ℂ →L[ℝ] ℂ) _).mono ?_
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun z => (Complex.norm_conj z).le.trans_eq (one_mul _).symm)
  have hd := hs.comp (show LateMotion f (p,q) B from ⟨h.1,h.2.2⟩)
  have hj := hd.comp hc
  exact ⟨hj.1,(Complex.norm_conj _).le.trans h.2.1,by simpa only [one_mul,mul_one] using hj.2⟩

theorem LateRestExtension.reverse (h : LateRestExtension R ρ B) :
    LateRestExtension (lateReverse R) ρ B := by
  intro q p M hq hp hm hq' hp' j i
  obtain ⟨f,he,hf⟩ := h p q M hp hq hm hp' hq' i j
  refine ⟨fun z => conj (f z.swap),?_,late_jet_reverse hf⟩
  filter_upwards [continuous_swap.continuousAt.eventually he] with z hz
  exact fun m hm hq hp => congrArg conj (hz m hm hp hq)

end QG.Scalar.Scattering
