import QG.Scalar.Scattering.Products.PoleDomination
import QG.Scalar.Scattering.Products.PoleLebesgue

/-! Local residue relations at fixed momenta and reality from scalar parity. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

/-- On a common conull set of momentum points, every linear relation with
two continuous transforms fixing the momentum transfers to the residue. -/
theorem residue_local_relation (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hm : ∀ g, Amplitude g → ∀ χ : Space3 → ℂ, IsBoundedBorel χ →
      z (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • z g k)
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    {C : ℝ} (hb : ∀ g, Amplitude g → normAmp (z g) ≤ C * normAmp g)
    (g : Amp) (hg : Amplitude g) :
    ∀ᵐ p ∂volume, ∀ U V : Space3 ≃ₗᵢ[ℝ] Space3, U p = p → V p = p →
      ∀ R S : Fibre → Fibre, Continuous R → Continuous S →
        ∀ u v : Amp, Amplitude u → Amplitude v →
          (u =ᵐ[volume] fun k => R (g (U k))) →
          (v =ᵐ[volume] fun k => S (g (V k))) →
          (z u =ᵐ[volume] fun k => R (z g (U k))) →
          (z v =ᵐ[volume] fun k => S (z g (V k))) →
          ∀ a b : ℂ, g p = a • R (g p) + b • S (g p) →
            z g p = a • R (z g p) + b • S (z g p) := by
  filter_upwards [ae_fixed_isometry_relation g (z g) hg (hz g hg)] with
    p hp U V hU hV R S hR hS u v hu hv huCov hvCov hzuCov hzvCov a b hrel
  let E := (Fibre × Fibre) × (Fibre × Fibre) × (Fibre × Fibre)
  let F (t : E) : ℝ :=
    ∑ i, ‖t.1.2 i - (a * R t.2.1.2 i + b * S t.2.2.2 i)‖^2
  let G (t : E) : ℝ :=
    ∑ i, ‖t.1.1 i - (a * R t.2.1.1 i + b * S t.2.2.1 i)‖^2
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hG : Continuous G := by dsimp only [G]; fun_prop
  have hclosed : IsClosed {t : E | F t ≤ C^2 * G t} :=
    isClosed_le hF (continuous_const.mul hG)
  have ha : ∀ᵐ k ∂volume, ((g k, z g k), (g (U k), z g (U k)), (g (V k), z g (V k))) ∈
      {t : E | F t ≤ C^2 * G t} := by
    filter_upwards [residue_pointwise_relation z hz hm hl hb g u v hg hu hv a b,
      huCov, hvCov, hzuCov, hzvCov] with k hk hku hkv hkzu hkzv
    rw [hku, hkv, hkzu, hkzv] at hk
    exact hk
  have hdiag := hp U V hU hV _ hclosed ha
  change (∑ i, ‖z g p i - (a * R (z g p) i + b * S (z g p) i)‖^2) ≤
    C^2 * ∑ i, ‖g p i - (a * R (g p) i + b * S (g p) i)‖^2 at hdiag
  have hcomp (i : Component) : g p i = a * R (g p) i + b * S (g p) i := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrel i
  simp only [hcomp, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, mul_zero] at hdiag
  funext i
  let err (j : Component) := ‖z g p j - (a * R (z g p) j + b * S (z g p) j)‖^2
  have hi : err i ≤ 0 := (Finset.single_le_sum (f := err)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hdiag
  have hzi : err i = 0 := le_antisymm hi (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzi))

/-- If the residue commutes with scalar parity, reality on pure scalar and
pure tensor amplitudes implies reality on every physical amplitude. -/
theorem residue_real_of_pure (z : Amp → Amp)
    (hz : ∀ g, Amplitude g → Amplitude (z g))
    (hl : ∀ g h, Amplitude g → Amplitude h → ∀ a : ℂ,
      z (a • g + h) =ᵐ[volume] a • z g + z h)
    (hs : ∀ g, Amplitude g → z (signAmp g) =ᵐ[volume] signAmp (z g))
    (hp : ∀ g, Amplitude g → ((∀ k, g k sc = 0) ∨ (∀ k i j, g k (tt i j) = 0)) →
      (pairAmp g (z g)).im = 0) :
    ∀ g, Amplitude g → (pairAmp g (z g)).im = 0 := by
  intro g hg
  have hsg := sign_valid hg
  have hzg := hz g hg
  have hszg := sign_valid hzg
  have hplus := amplitude_add hg hsg
  have hminus := amplitude_sub hg hsg
  have hzplus : z (g + signAmp g) =ᵐ[volume] z g + signAmp (z g) := by
    have he := hl g (signAmp g) hg hsg 1
    rw [one_smul, one_smul] at he
    exact he.trans (EventuallyEq.rfl.add (hs g hg))
  have hzminus : z (g - signAmp g) =ᵐ[volume] z g - signAmp (z g) := by
    simpa only [neg_one_smul, sub_eq_neg_add] using
      (hl (signAmp g) g hsg hg (-1)).trans (((hs g hg).const_smul (-1)).add EventuallyEq.rfl)
  have hTensor : ∀ k, (g + signAmp g) k sc = 0 := by
    intro k
    simp [signAmp]
  have hScalar : ∀ k i j, (g - signAmp g) k (tt i j) = 0 := by
    intro k i j
    have he : tt i j ≠ sc := by simp [tt, sc]
    simp [signAmp, he]
  have hT := hp _ hplus (Or.inl hTensor)
  have hS := hp _ hminus (Or.inr hScalar)
  rw [realFrame_pair_congr EventuallyEq.rfl hzplus,
    ← ampLp_inner hplus (amplitude_add hzg hszg), ampLp_add hg hsg, ampLp_add hzg hszg] at hT
  rw [realFrame_pair_congr EventuallyEq.rfl hzminus,
    ← ampLp_inner hminus (amplitude_sub hzg hszg), ampLp_sub hg hsg, ampLp_sub hzg hszg] at hS
  have hDiag : ⟪ampLp (signAmp g), ampLp (signAmp (z g))⟫_ℂ = ⟪ampLp g, ampLp (z g)⟫_ℂ := by
    rw [ampLp_inner hsg hszg, sign_pair, ampLp_inner hg hzg]
  simp only [inner_add_left, inner_add_right, Complex.add_im, hDiag] at hT
  simp only [inner_sub_left, inner_sub_right, Complex.sub_im, hDiag] at hS
  rw [← ampLp_inner hg hzg]
  linarith only [hT, hS]

end QG.Scalar.Scattering
