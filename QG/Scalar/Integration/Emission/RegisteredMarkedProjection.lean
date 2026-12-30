import QG.Scalar.Integration.Emission.RegisteredAdmittedFraction

/-! Passing from ordered supports to the diagonal events of the original placement. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied orderedWave ordered_sampling chart_push_ae)
open QG.Scalar.Microscopic.PhysicalPolygonReconstruction (determines)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c}
    {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

/-- The ordered polygon read detects a diagonal event on the entire
placed vector. The chart inverse transfers the two conull sets. -/
theorem placed_event_zero {u : x.H.E} (P : Op x.H) (E : ∀ n, Set (Shell n))
    (hWave : ∀ n, x.F.wave n (P u) =ᵐ[volume] fun k => if k ∈ E n then x.F.wave n u k else 0)
    (hocc : IsOccupied A u)
    (h : ∀ odd, ∀ᵐ row ∂rows μ odd, row ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        orderedWave odd n u (A.momenta row) k σ t ≠ 0 →
        insertMomenta c odd (A.momenta row) k ∉ E (16 + scalarCount odd + n)) :
    P u = 0 := by
  have hZero (n : ℕ) : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 :=
    Fields.wave_zero (formSectors x) n
  have h₀ : IsOccupied A (0 : x.H.E) := by
    intro n
    filter_upwards [hZero n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  have h₁ : IsOccupied A (P u) := by
    intro n
    filter_upwards [hocc n, hWave n] with k hk hp σ hn
    exact hk σ (fun he => hn (by rw [hp]; split_ifs <;> simp [he]))
  apply determines A _ _ h₁ h₀
  intro odd
  let T := A.momenta '' A.domain odd
  have hSample (n : ℕ) := Measure.ae_ae_of_ae_prod ((ordered_sampling c odd n T).ae
    ((hWave (16 + scalarCount odd + n)).and (hZero (16 + scalarCount odd + n))))
  filter_upwards [chart_push_ae A (h odd), ae_restrict_mem (A.measurable odd).1,
    ae_all_iff.mpr hSample] with q hq hm hS
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  intro n
  filter_upwards [hq n, hS n] with k hk hw σ t
  unfold orderedWave
  rw [hw.1, hw.2]
  split_ifs with he
  · exact not_ne_iff.mp fun hne => hk σ t hne he
  · rfl

end QG.Scalar.Integration.RegisteredEmission
