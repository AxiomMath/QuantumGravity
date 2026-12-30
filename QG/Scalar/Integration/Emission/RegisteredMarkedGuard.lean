import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard
import QG.Scalar.Integration.Emission.RegisteredMarkedProjection
import QG.Scalar.Integration.Emission.RegisteredInsertedGuard
import QG.Scalar.Integration.Emission.RegisteredPolygonSlots

/-! Exclude all polygon depths from the original principal projection.
The sharp event acts on the ordered configurations before the extra
selector in the installed guard. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

/-- One floor suffices for the guard chosen at any later compression. -/
theorem eventually_markedGuard (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {IZ : Iso x.H x.H}
      (D : RawCopies x IZ C₀ N) {z : Schedule} {J : ℝ} (g : Guard.Cut x z J),
      ∀ d j u, u ∈ D.waves d j → g.Pg u = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hPrice := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hr).eventually_ge_atTop C₀
  obtain ⟨first, ready⟩ := eventually_atTop.mp
    ((eventually_inserted_guard QG.Scalar.Binding.radiusCalibration).and hPrice)
  filter_upwards [eventually_ge_atTop first] with N hN
  intro c x IZ D z J g d j u hu
  obtain ⟨hj, s, μ, shape, A, initial, e, τ, C, F, f, hs, hmass, _, hC, hτ, hF, hPlaced⟩ :=
    D.tuples d j u hu
  obtain ⟨reject, price⟩ := ready j (hN.trans hj)
  let E := fun n => {k : Shell n | Guard.sharp c z g.base J k}
  let P := Fields.sharpProjection c z g.base J (formSectors x)
  have hw (n : ℕ) : x.F.wave n (P u) =ᵐ[volume] fun k => if k ∈ E n then x.F.wave n u k else 0 :=
    Fields.sharpProjection_wave c z g.base J (formSectors x) u n
  have hp : P u = 0 := by
    apply placed_event_zero P E hw hPlaced.1
    intro odd
    filter_upwards [QG.Scalar.Binding.HardLarge.placed_wave_support hF hPlaced odd] with a ha hdom n
    filter_upwards [ha hdom n] with k hk σ t hn
    exact reject hs hmass hdom (hC.trans (max_le price le_rfl)) hτ (hk σ t hn).2 z g.base J
  apply Fields.sharp_principal_projection_zero g
  intro n
  have hz : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := Fields.wave_zero (formSectors x) n
  have he := hw n
  rw [hp] at he
  filter_upwards [he, hz] with k hk hk₀ σ hn hcut
  rw [ite_eq_left (show k ∈ E n from hcut), hk₀] at hk
  exact hn ((congrFun hk σ).symm)

end QG.Scalar.Integration.RegisteredEmission
