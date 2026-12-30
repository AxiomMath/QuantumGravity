import QG.Scalar.Scattering.LateTime.Angles.LateAngularBound
import QG.Scalar.Scattering.LateTime.Angles.LateRestExtension

/-! First secants of the laboratory kernel on a fixed conserving fibre. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem late_angular_rest_bound (r s : ℕ) :
    ∃ a : ℕ, ∃ C ≥ (1:ℝ), ∃ b : ℕ,
    ∀ {δ ρ e B : ℝ} {K R : KernelRS r s}, δ ∈ Ioc (0:ℝ) 1 →
      ρ ≤ δ^2/2 → e ≤ 1 → C/δ^a ≤ B → LateRestTransport K R →
      LateRestExtension R ρ B → LateAngularBound K δ e (B^b) := by
  obtain ⟨a, A, hA, hSpinL⟩ := late_lab_spin_jet r
  obtain ⟨d, D, hD, hSpinR⟩ := late_lab_spin_jet s
  obtain ⟨k, H, hH, hRest⟩ := late_physical_motion r
  let N := a + d + k
  let C := 2 + A + D + H + 2 * latePullCost r s
  have hCost := late_pull_cost_nonneg r s
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨N, C, hC, 5, ?_⟩
  intro δ ρ e B K R hδ hρ he hB hTransport hExtension
  have hB₁ := (late_one_le_price hδ hC).trans hB
  have hB₀ : 0 < B := zero_lt_one.trans_le hB₁
  have hPrice {G : ℝ} {n : ℕ} (hG : 0 ≤ G) (hGC : G ≤ C) (hn : n ≤ N) : G/δ^n ≤ B :=
    (late_lab_enlarge hδ hG hGC hn).trans hB
  have hA' := hPrice hA (by dsimp only [C]; linarith) (show a ≤ N by dsimp only [N]; omega)
  have hD' := hPrice hD (by dsimp only [C]; linarith) (show d ≤ N by dsimp only [N]; omega)
  have hH' := hPrice (zero_le_one.trans hH) (by dsimp only [C]; linarith)
    (show k ≤ N by dsimp only [N]; omega)
  have hCB : C ≤ B := by
    simpa only [pow_zero, div_one] using hPrice (zero_le_one.trans hC) le_rfl (Nat.zero_le N)
  have hStrict : latePullCost r s * B^4 < B^5 := by
    calc
      _ < B * B^4 := mul_lt_mul_of_pos_right (by dsimp only [C] at hCB; linarith) (pow_pos hB₀ _)
      _ = _ := by ring
  have hρδ : ρ ≤ δ := hρ.trans ((half_le_self (sq_nonneg _)).trans
    (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0)))
  intro p q ht hq hLeg i j
  have hq' : LateLabRegion δ 1 q := ⟨hq.energy.trans he, hq.mass, hq.leg⟩
  have hp : LateLabRegion δ 1 p := ⟨ht.symm ▸ hq'.energy, ht.symm ▸ hq.mass, hLeg⟩
  have hP := hp.future hδ.1
  have hQ := hq'.future hδ.1
  let M := invariantMass (total q)
  have hM : 0 < M := hδ.1.trans_le hq.mass
  have hShellQ : massShell q := ⟨fun a => norm_pos_iff.mp (hδ.1.trans_le (hq.leg a)), hM⟩

  let S (v : Shell r) := (latePhysicalRest v, latePhysicalRest q)
  have hS : LateMotion S p B := ((hRest _ hδ p hp).mono hH').prod
    (show LateMotion (fun _ : Shell r => latePhysicalRest q) p B from
      ⟨contDiffAt_const, by rw [fderiv_const_apply, norm_zero]; exact hB₀.le⟩)
  have hRestQ : total (latePhysicalRest q) = (M,0) := late_physical_total hQ
  have hRestP : total (latePhysicalRest p) = (M,0) := by
    rw [late_physical_total hP, ht]
  have hExtensions (a : Spins r) (b : Spins s) :=
    hExtension (latePhysicalRest p) (latePhysicalRest q) M hRestP hRestQ
      ⟨hρδ.trans hq.mass, (mass_le_lab_energy _ hQ).trans hq'.energy⟩
      (fun a => hρ.trans (late_physical_floor hδ.1 hp a))
      (fun b => hρ.trans (late_physical_floor hδ.1 hq' b)) a b
  choose f hfEq hfJet using hExtensions
  let G (v : Shell r) (a : Spins r) (b : Spins s) := f a b (S v)
  have hG (a : Spins r) (b : Spins s) : LateLabJet (fun v => G v a b) p (B^2) :=
    (LateLabJet.comp hS (hfJet a b) hB₁).mono (le_of_eq (by ring))
  have hAgree : ∀ᶠ v in 𝓝 p, ∀ (a : Spins r) (b : Spins s) (m : ℝ), 0 < m →
      total (latePhysicalRest v) = (m,0) → total (latePhysicalRest q) = (m,0) →
      G v a b = R (latePhysicalRest v) (latePhysicalRest q) a b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact hS.1.continuousAt.eventually (hfEq a b)

  have hL (u : Spins r) : LateLabJet (fun v => lateRestSpin (total v) v i u) p B :=
    LateLabJet.mono ((hSpinL δ hδ p hP hp.energy hp.mass hp.leg).2 i u) hA'
  have hR (b : Spins s) : LateLabJet (fun _ : Shell r => lateRestSpin (total q) q j b) p B := by
    have hqJet : LateLabJet (fun v => lateRestSpin (total v) v j b) q (D/δ^d) :=
      (hSpinR δ hδ q hQ hq'.energy hq.mass hq.leg).2 j b
    refine ⟨contDiffAt_const, hqJet.2.1.trans hD', ?_⟩
    rw [fderiv_const_apply, norm_zero]
    exact hB₀.le
  let E := lateFramePull (fun v : Shell r => lateRestSpin (total v) v i)
    (fun _ => lateRestSpin (total q) q j) G
  have hE : LateLabJet E p (latePullCost r s * B^4) :=
    (late_frame_pull_jet hL hR hG).mono (le_of_eq (by ring))
  have hNear : ∀ᶠ v in 𝓝 p, ∀ a, v a ≠ 0 := by
    refine eventually_all.mpr fun a => (continuous_apply a).continuousAt.eventually_ne ?_
    exact norm_pos_iff.mp (hδ.1.trans_le (hLeg a))
  have hTransfer : ∀ᶠ v in 𝓝 p, total v = total q → K v q i j = E v := by
    filter_upwards [hNear, hAgree] with v hLegV hEq hv
    have hFuture : total v ∈ futureCone := hv.symm ▸ hQ
    have hShellV : massShell v := ⟨hLegV, hv.symm ▸ hM⟩
    have hRestV : total (latePhysicalRest v) = (M,0) := by
      rw [late_physical_total hFuture, hv]
    rw [hTransport v q hShellV hShellQ hv i j]
    unfold E lateFramePull
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hEq a b M hM hRestV hRestQ]
  have hAt : K p q i j = E p := hTransfer.self_of_nhds ht
  have hMotion : LateMotion E p (latePullCost r s * B^4) := ⟨hE.1, hE.2.2⟩
  refine ⟨?_, ?_⟩
  · rw [hAt]
    exact hE.2.1.trans hStrict.le
  · filter_upwards [hTransfer, hMotion.secant hStrict] with v hv hSec htv
    rw [hAt, hv htv]
    exact hSec

end QG.Scalar.Scattering
