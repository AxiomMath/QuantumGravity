import QG.Scalar.Integration.Propagation.RegisteredQuietProjection
import QG.Scalar.Integration.Emission.RegisteredInsertedLarge
import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.Integration.Placement.RegisteredOccupiedProtection

/-! At the inserted chart the entire carrier energy is distributed
over at most seventeen legs. The strict exponent margin excludes the
central low-band input on every original and unused depth. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied orderedWave ordered_sampling chart_push_ae)
open QG.Scalar.Microscopic.PhysicalPolygonReconstruction (determines)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open RegisteredEmission (eventually_inserted_large PhysicalTuples admitted_level_zero)
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {a b R : ℝ}
    {s : IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem keep_placed_zero {v : x.H.E} (hocc : IsOccupied A v)
    (h : ∀ odd, ∀ᵐ row ∂rows μ odd, row ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        orderedWave odd n v (A.momenta row) k σ t ≠ 0 →
        insertMomenta c odd (A.momenta row) k ∉ quiet c a b R (16 + scalarCount odd + n)) :
    keep x a b R v = 0 := by
  have hz (n : ℕ) : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 :=
    Fields.wave_zero (formSectors x) n
  have h₀ : IsOccupied A (0 : x.H.E) := by
    intro n
    filter_upwards [hz n] with k hk σ hn
    exact (hn (congrFun hk σ)).elim
  have h₁ : IsOccupied A (keep x a b R v) := by
    intro n
    filter_upwards [hocc n, keep_wave x a b R n v] with k hkv hk σ hn
    exact hkv σ (fun he => hn (by rw [hk]; split_ifs <;> simp [he]))
  apply determines A _ _ h₁ h₀
  intro odd
  let T := A.momenta '' A.domain odd
  have hs (n : ℕ) := Measure.ae_ae_of_ae_prod ((ordered_sampling c odd n T).ae
    ((keep_wave x a b R (16 + scalarCount odd + n) v).and (hz (16 + scalarCount odd + n))))
  filter_upwards [chart_push_ae A (h odd), ae_restrict_mem (A.measurable odd).1,
    ae_all_iff.mpr hs] with q hq hm hS
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  intro n
  filter_upwards [hq n, hS n] with k hk hw σ t
  unfold orderedWave
  rw [hw.1, hw.2]
  split_ifs with he
  · exact not_ne_iff.mp fun hne => hk σ t hne he
  · rfl

def Admitted (C : ℝ) (N : ℕ) : Prop :=
  ∀ {a : ℝ}, 0 < a → ∀ᶠ R : ℝ in atTop, ∀ b : ℝ,
    ∀ {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
      (Y : AdmittedEnclosure E), PhysicalTuples x C N Y.generators →
        ∀ d j v, E.source.level d (j, true) (keep x a b R v) = 0

theorem eventually_admitted (C : ℝ) : ∀ᶠ N : ℕ in atTop, Admitted C N := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_inserted_large radiusCalibration).and
    (hr.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop C)))
  filter_upwards [eventually_ge_atTop M] with N hN a ha
  filter_upwards [eventually_small ha] with R hR b c x S E Y hgen d j v
  have h : keep x a b R * E.source.level d (j, true) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    refine admitted_level_zero Y (T := keep x a b R) d j ?_ w
    intro u hu
    obtain ⟨hj, _, _, _, _, _, _, _, _, _, _, hs, hmass, he, hC, hτ, hF, hv⟩ := hgen d j u hu
    obtain ⟨hLarge, hcost⟩ := hM j (hN.trans hj)
    apply keep_placed_zero hv.1
    intro odd
    filter_upwards [QG.Scalar.Binding.HardLarge.placed_wave_support hF hv odd] with row hrow hdom n
    filter_upwards [hrow hdom n] with k hk σ t hne hquiet
    obtain ⟨i, hi⟩ := hLarge hs hmass he hdom (hC.trans (max_le hcost le_rfl)) hτ (hk σ t hne).2
    exact ((hR b hquiet).2 i).2.not_ge hi
  have h' : E.source.level d (j, true) * keep x a b R = 0 := by
    simpa only [star_mul, (keep_project x a b R).1.star_eq,
      (E.source.projection d (j,true)).1.star_eq, star_zero] using congrArg star h
  exact DFunLike.congr_fun h' v

end QG.Scalar.Integration.RegisteredQuiet
