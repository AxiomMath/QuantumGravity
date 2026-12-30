import QG.Boson.Products
import QG.Scalar.Scattering.Delay.DelaySectorFourier

/-! Spin-indexed Cartesian products in the physical position coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering Canonical.RadialDelay
open private toShell toShell_preserving from QG.Canonical.RadialDelay

set_option autoImplicit false

abbrev HitLeg := PiLp 2 (fun _ : Component => Lp ℂ 2 (volume : Measure Space3))

abbrev HitTuple (n : ℕ) :=
  PiLp 2 (fun _ : Spins n => Lp ℂ 2 (volume : Measure (Position n)))

private theorem hitProduct_shell_memLp {n : ℕ} (f : Fin n → HitLeg) (s : Spins n) :
    MemLp (fun k : Shell n => ∏ i, f i (s i) (k i)) 2 volume := by
  have hMeas : AEStronglyMeasurable (fun k : Shell n => ∏ i, f i (s i) (k i)) volume := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun i _ => ?_
    exact (Lp.memLp (f i (s i))).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i)
  rw [memLp_two_iff_integrable_sq_norm hMeas]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod fun i =>
    (Lp.memLp (f i (s i))).integrable_norm_pow (by decide)

private theorem hitProduct_memLp {n : ℕ} (f : Fin n → HitLeg) (s : Spins n) :
    MemLp (fun z : Position n => ∏ i, f i (s i) (positionLeg z i)) 2 volume :=
  (hitProduct_shell_memLp f s).comp_measurePreserving (toShell_preserving n)

/-- The product of the labelled one-leg vectors, in the flattened position space. -/
def hitProduct {n : ℕ} (f : Fin n → HitLeg) : HitTuple n :=
  WithLp.toLp 2 fun s => (hitProduct_memLp f s).toLp _

theorem hitProduct_ae {n : ℕ} (f : Fin n → HitLeg) (s : Spins n) :
    ⇑(hitProduct f s) =ᵐ[volume] fun z => ∏ i, f i (s i) (positionLeg z i) :=
  (hitProduct_memLp f s).coeFn_toLp

theorem hitProduct_inner {n : ℕ} (f g : Fin n → HitLeg) :
    ⟪hitProduct f, hitProduct g⟫_ℂ = ∏ i, ⟪f i, g i⟫_ℂ := by
  let F (i : Fin n) : Amp := fun k s => f i s k
  let G (i : Fin n) : Amp := fun k s => g i s k
  calc
    _ = ∑ s : Spins n, ∫ k : Shell n,
        conj (productSector F k s) * productSector G k s := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [L2.inner_def, ← delayToShell_integral]
      apply integral_congr_ae
      filter_upwards [hitProduct_ae f s, hitProduct_ae g s] with z hf hg
      simp only [RCLike.inner_apply', hf, hg, productSector, F, G, positionLeg, toShell]
    _ = sectorInner (productSector F) (productSector G) := by
      rw [sectorInner, integral_finsetSum]
      intro s _
      exact (hitProduct_shell_memLp f s).star.integrable_mul (hitProduct_shell_memLp g s)
    _ = ∏ i, pairAmp (F i) (G i) := product_inner F G
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pairAmp, PiLp.inner_apply, integral_finsetSum]
      · simp only [L2.inner_def, RCLike.inner_apply', F, G]
      · intro s _
        exact (Lp.memLp (f i s)).star.integrable_mul (Lp.memLp (g i s))

end QG.Scalar.Integration.RegisteredNearby
