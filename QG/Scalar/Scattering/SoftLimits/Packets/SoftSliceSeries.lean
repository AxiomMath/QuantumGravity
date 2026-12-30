import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceFactor
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticFinite

/-! One fixed range of angular bands works for the sliced series at
every spectator. This allows integration against a moving ordered test. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.LogMass Canonical.ActiveBands Canonical.RadialForms
open private softQuartic_symmetrize_zero from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticRead

variable {c : Constants} {x : Realized c}

def softSliceBand (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (a s : ℝ) (u v : Sector 2) (n : ℕ) : ℂ :=
  active p ϑ (some (width d n)) (block d A c n 2 2)
    (softSliceTimed c a s u) (softSliceTimed c a s v) / ((a^2 : ℝ) : ℂ)

def softSlicePair (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (a s : ℝ) (u v : Sector 2) : ℂ :=
  ∑' n, softSliceBand p A d ϑ a s u v n

def softSliceRead (r R : ℝ) (T : Sector 2 → Sector 2 → ℂ)
    (U : Shell 1 → Spins 1 → Sector 2) (v : Sector 3) (j : Spins 1) (k : Shell 1) : ℂ :=
  if ‖k 0‖ ∈ Icc r R then (onShell k : ℂ) * T (U k j) (softSlice v k j) else 0

theorem softSlice_range (p : Packets x) (A : CollisionData) (d : Data)
    {P V : Set (Shell 2)} (h : Hard P V) :
    ∃ N : ℕ, ∀ ϑ (a : ℝ), 0 < a → ∀ s (u v : Sector 2),
      (∀ k ∉ P, ∀ i, u k i = 0) → (∀ k ∉ V, ∀ j, v k j = 0) →
      ∀ n, N ≤ n → softSliceBand p A d ϑ a s u v n = 0 := by
  obtain ⟨N,hN⟩ := softQuartic_tail p A d (hard_permutedShellSet h)
  refine ⟨N,?_⟩
  intro ϑ a ha s u v hu hv n hn
  have H {u' v' : Sector 2} := hN a ha n (.inr (.inl hn)) (softQuartic_symmetrize_zero hu)
     (softQuartic_symmetrize_zero hv) (u' := u') (v' := v')
  have hw := (width_bounds d n).1
  have hl := H (SoftRadialFrom.lab hw.le (s/c.hbar) _) (SoftRadialFrom.timed ϑ hw (s/c.hbar) _)
  have hr := H (SoftRadialFrom.timed ϑ hw (s/c.hbar) _) (SoftRadialFrom.lab hw.le (s/c.hbar) _)
  unfold softSliceBand softSliceTimed active entry
  rw [integral_congr_ae hl,integral_congr_ae hr,sub_self,zero_div,zero_div]

private theorem softSlice_change {a : ℝ} (ha : 0 < a) (b : ℝ) (hb : 0 < b)
    (z : ℂ) {f g : Shell 1 → ℂ} (hf : Integrable f volume)
    (he : ∀ᵐ k ∂volume, z * ((b^3 : ℝ) : ℂ) * f (b • k) / ((a^3 : ℝ) : ℂ) = g k) :
    Integrable g volume ∧ z * (∫ k, f k) / ((a^3 : ℝ) : ℂ) = ∫ k, g k := by
  refine ⟨(((hf.comp_smul hb.ne').const_mul _).div_const _).congr he,?_⟩
  have hdim : Module.finrank ℝ (Shell 1) = 3 := by simp [Shell,Module.finrank_pi_fintype]
  rw [← integral_congr_ae he,integral_div,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume f _ (hR := hb.le),hdim,Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hb.ne',Complex.ofReal_ne_zero.mpr ha.ne']

theorem softSlice_integrate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ)
    {f g : ℕ → Spins 1 → Shell 1 → ℂ} {G : Spins 1 → Shell 1 → ℂ} {y : ℂ}
    (hf : ∀ n j, Integrable (f n j) volume)
    (he : ∀ n j, ∀ᵐ k ∂volume, z * ((b^3 : ℝ) : ℂ) * f n j (b • k) / ((a^3 : ℝ) : ℂ) = g n j k)
    (hs : HasSum (fun n => z * ∑ j, ∫ k, f n j k) y)
    {N : ℕ} (hN : ∀ j, ∀ᵐ k ∂volume,
      (∀ n, N ≤ n → g n j k = 0) ∧ G j k = ∑' n, g n j k) :
    (∀ j, Integrable (G j) volume) ∧ y / ((a^3 : ℝ) : ℂ) = ∑ j, ∫ k, G j k := by
  have h (n j) := softSlice_change ha b hb z (hf n j) (he n j)
  have hG (j) : G j =ᵐ[volume] fun k => ∑ n ∈ Finset.range N, g n j k := by
    filter_upwards [hN j] with k hk
    exact hk.2.trans (tsum_eq_sum fun n hn => hk.1 n (le_of_not_gt (mt Finset.mem_range.mpr hn)))
  have hs' : HasSum (fun n => ∑ j, ∫ k, g n j k) (y / ((a^3 : ℝ) : ℂ)) := by
    refine (hs.div_const _).congr_fun fun n => ?_
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (h n j).2.symm
  have htail (n) (hn : n ∉ Finset.range N) : (∑ j, ∫ k, g n j k) = 0 := by
    refine Finset.sum_eq_zero fun j _ => integral_eq_zero_of_ae ?_
    exact (hN j).mono fun _ hk => hk.1 n (le_of_not_gt (mt Finset.mem_range.mpr hn))
  refine ⟨fun j => (integrable_finsetSum _ (fun n _ => (h n j).1)).congr (hG j).symm,?_⟩
  rw [hs'.unique (hasSum_sum_of_ne_finset_zero htail),Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (hG j),integral_finsetSum _ (fun n _ => (h n j).1)]

end QG.Scalar.Scattering
