import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk
import QG.Scalar.Scattering.Radial.FastRadialFixed

/-! Exact Cartesian flight at an arbitrary occupation. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {n : ℕ} {c : Constants} {x : Realized c} {S : Sectors x.H}

theorem fastTreeClock_total (k : Shell n) : (total k).1 = ∑ i, ‖k i‖ := by
  simp only [total,Prod.fst_sum,nullVec]

theorem fastTreeClock_wave (hF : x.F = S.fock c.hbar) (t : ℝ) (n : ℕ) (v : x.H.E) :
    S.wave n (x.F.free t v) =ᵐ[volume] labTimedSector t (S.wave n v) := by
  have h := fock_energy_bounded_wave x.F (forwardBB c.hbar t) n v
  change x.F.wave n (x.F.free t v) =ᵐ[volume] fun k =>
    forward c.hbar t (freeTotal c.hbar k).1 • x.F.wave n v k at h
  rw [show x.F.wave = S.wave by rw [hF]; rfl] at h
  filter_upwards [h] with k hk
  have he : (freeTotal c.hbar k).1 = c.hbar * (total k).1 := by
    simp only [freeTotal,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,fastTreeClock_total,Finset.mul_sum]
  funext i
  rw [hk,he]
  simp only [forward,labTimedSector,cis,Pi.smul_apply,smul_eq_mul,
    mul_left_comm t c.hbar, mul_div_cancel_left₀ _ c.quantum.ne',Complex.ofReal_neg,
    mul_neg,neg_mul]

theorem fastTreeClock_product (t : ℝ) (g : Fin n → Amp) :
    labTimedSector t (productLabel g) = productLabel (fun i => freeFlight t (g i)) := by
  funext k s
  simp only [labTimedSector,cis,fastTreeClock_total,productLabel,freeFlight,Finset.prod_mul_distrib,
    ← Complex.exp_sum,Finset.mul_sum,Complex.ofReal_neg,Complex.ofReal_sum,neg_mul,mul_neg,
    Finset.sum_neg_distrib]

theorem fastTreeClock_l2 (t : ℝ) {u : Sector n} (hu : FastTreeL2 u) :
    FastTreeL2 (labTimedSector t u) := by
  intro i
  have he : Measurable (fun k : Shell n => cis (-(t * (total k).1))) := by
    simp only [cis,fastTreeClock_total]
    fun_prop
  refine (hu i).norm.mono' (he.aestronglyMeasurable.mul (hu i).aestronglyMeasurable) ?_
  exact ae_of_all _ fun _ => by simp only [labTimedSector,norm_mul,cis,Complex.norm_exp_I_mul_ofReal,one_mul,le_refl]

theorem fastTreeClock_dual (r s : ℝ) (u v : Sector n) :
    sectorInner (labTimedSector (-s) v) (labTimedSector (-r) u) =
      sectorInner v (labTimedSector (s-r) u) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [labTimedSector,cis,map_mul,← Complex.exp_conj,Complex.conj_I,
    Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.exp_add]
  push_cast
  ring_nf

end QG.Scalar.Scattering
