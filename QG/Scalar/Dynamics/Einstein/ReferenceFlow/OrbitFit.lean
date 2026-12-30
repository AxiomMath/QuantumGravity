import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCompact
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSubsequence

/-! `sp:II:dy:fit-theorem`. At every restart carry closeness through all fixed orders. This
includes an exact cancellation at the kick and the default zero kick beyond a shortened
history. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

structure OrbitFit (c : Constants) (L : ℕ → ℝ) (y z : ℕ → Amp) : Prop where
  fitted : FittedCentre c L y
  close : ∀ m, Tendsto (fun n => xNorm m (y n - z n)) atTop (𝓝 0)

theorem OrbitFit.subseq (hy : OrbitFit c L y z) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrbitFit c (L ∘ φ) (y ∘ φ) (z ∘ φ) :=
  ⟨hy.fitted.subseq hφ,fun m => (hy.close m).comp hφ.tendsto_atTop⟩

theorem OrbitFit.zero (c : Constants) (hL : Tendsto L atTop atTop) :
    OrbitFit c L (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨fun _ => x_zero,fun _ => by rw [toAmp_zero]; exact zero_amplitude,?_⟩,?_⟩
  · intro m ε hε
    filter_upwards [hL.eventually_ge_atTop 0] with n hn
    rw [toAmp_zero,normAmp_zero,xNorm_zero,add_zero,abs_zero]
    exact Real.rpow_nonneg hn _
  · intro m
    simp only [sub_self,xNorm_zero]
    exact tendsto_const_nhds

theorem OrbitFit.kick (hU : Canonical.GoodFamily e U) (hL : Tendsto L atTop atTop)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (i : ℕ)
    (hy : OrbitFit c L y (fun n => Canonical.follow e ((h n).take i))) :
    OrbitFit c L (fun n => y n + energyData c ((h n)[i]?.getD (0,0)).1)
      (fun n => Canonical.restart e (h n) i) := by
  refine ⟨hy.fitted.kick hU hL hd hm i,?_⟩
  intro m
  simpa only [Canonical.restart,add_sub_add_right_eq_sub] using hy.close m

theorem OrbitFit.restart_mark (hU : Canonical.GoodFamily e U) (hL : Tendsto L atTop atTop)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (i : ℕ)
    (hy : OrbitFit c L y (fun n => Canonical.follow e ((h n).take i))) :
    ∃ k : ℕ → History, (∀ n, Mark (d n) (k n)) ∧
      (∀ n, Canonical.follow e (k n) =ᵐ[MeasureTheory.volume] Canonical.restart e (h n) i) ∧
      OrbitFit c L (fun n => y n + energyData c ((h n)[i]?.getD (0,0)).1)
        (fun n => Canonical.follow e (k n)) := by
  choose k hk he using fun n => marked_restart e (regular_of_goodFamily e hU (hd n)) (hm n) i
  have ha := hy.kick hU hL hd hm i
  refine ⟨k,hk,he,ha.fitted,fun m => (ha.close m).congr fun n => ?_⟩
  exact xNorm_eq_of_ae m (Filter.EventuallyEq.rfl.sub (he n).symm)

/-- A common limit with an exact marked point in every fixed
energy norm. Only the good-family hypothesis enters the compactness
argument, including for a regular singleton at the time boundary. -/
theorem OrbitFit.limit (he : OrbitStability e) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hy : OrbitFit c L y (fun n => Canonical.follow e (h n))) :
    ∃ (φ : ℕ → ℕ) (u : Amp), StrictMono φ ∧ SmoothEnergy u ∧ xNorm 6 u ≤ e.bound * e.small ∧
      (∀ m, Tendsto (fun n => xNorm m (Canonical.follow e (h (φ n)) - u)) atTop (𝓝 0)) ∧
      (∀ m, Tendsto (fun n => xNorm m (y (φ n) - u)) atTop (𝓝 0)) := by
  obtain ⟨φ,u,hφ,hu,hSize,hTwo,_⟩ := fitted_mark_subseq he hU hd hm hy.fitted (hy.close 6)
  let z (n : ℕ) := Canonical.follow e (h (φ n))
  have hz (n : ℕ) : SmoothEnergy (z n) := (mark_bound e hU (hd (φ n)) (hm (φ n))).1
  have hAll : ∀ m, Tendsto (fun n => xNorm m (z n - u)) atTop (𝓝 0) := by
    refine xNorm_tendsto_zero_of_normAmp (fun n m => x_sub (hz n m) (hu m)) ?_
      (squeeze_zero (fun _ => Real.sqrt_nonneg _)
        (fun n => (amplitude_norm_of_X (x_sub (hz n 2) (hu 2))).2) hTwo)
    intro m
    obtain ⟨K,_,hK⟩ := marked_follow_xNorm_bound e hU m
    exact ⟨K+xNorm m u, fun n => (xNorm_sub_le_add (hz n m) (hu m)).trans
      (add_le_add (hK _ (hd (φ n)) _ (hm (φ n))) le_rfl)⟩
  refine ⟨φ,u,hφ,hu,hSize,hAll,?_⟩
  intro m
  have hSum := ((hy.close m).comp hφ.tendsto_atTop).add (hAll m)
  rw [add_zero] at hSum
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
  change xNorm m (y (φ n) - u) ≤ xNorm m (y (φ n) - z n) + xNorm m (z n - u)
  simpa only [sub_add_sub_cancel] using xNorm_add_le (x_sub (hy.fitted.smooth (φ n) m) (hz n m))
    (x_sub (hz n m) (hu m))

end QG.Scalar.Dynamics.Einstein
