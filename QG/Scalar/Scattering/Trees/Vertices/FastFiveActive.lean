import QG.Scalar.Scattering.Trees.Vertices.FastFiveEntry
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.SoftLimits.Packets.HardGenerator

/-! Direct signed five-leg radial entries. A hard third particle
removes all the marked angular bands, also after either principal
value. The unchanged column supplies the entire mass ceiling. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding block transform
open Canonical.ActiveBands Canonical.RadialForms Canonical.LogMass
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

variable {c : Constants} {x : Realized c} (p : Packets x) {δ : ℝ}

theorem FastMassBound.mono {n : ℕ} {u : Sector n} {E F : ℝ}
    (h : FastMassBound E u) (he : E ≤ F) : FastMassBound F u :=
  fun k i hn => (h k i hn).trans he

theorem fastFive_active_bands (A : CollisionData) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ {u : Sector 2} {v : Sector 3},
      Canonical.ScalarPair u → FastTensorTriple δ v →
      FastMassBound m₀ u → FastMassBound m₀ v →
      entry p (prescribedBlock A c true 2 3) u v = entry p (ordinaryBlock A c) u v ∧
      ∀ ϑ d t n, active p ϑ (some (width d n)) (block d A c n 2 3)
          (labTimedSector t u) (labTimedSector t v) =
        if n = 0 then active p ϑ (some 1) (ordinaryBlock A c)
          (labTimedSector t u) (labTimedSector t v) else 0 := by
  obtain ⟨m₀,hm,h⟩ := fastFive_band_entry p A hδ
  refine ⟨m₀,hm,fun {u} {v} hu hv hu' hv' =>
    ⟨(h hu hv (Or.inl hu')).1, fun ϑ d t n => ?_⟩⟩
  let w := some (width d n)
  have huₜ := fastScalar_labTimed t hu
  have hvₜ := fastTensor_labTimed t hv
  have hR := (h huₜ (fastTensor_transform ϑ w hvₜ) (Or.inl (hu'.labTimed t))).2 d n
  have hL := (h (fastScalar_transform ϑ w huₜ) hvₜ (Or.inr (hv'.labTimed t))).2 d n
  unfold active
  rw [hR, hL]
  cases n with
  | zero => rfl
  | succ n => simp

/-- Uniform tree identity in the order used by the rescaled radial columns. -/
theorem fastFive_prescribed (A : CollisionData) {P : Set (Shell 2)} {Q : Set (Shell 3)}
    (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      entry p (prescribedBlock A c true 2 3) (rescalePacket a (symmetrize u))
        (rescalePacket a (symmetrize v)) = (a^3 : ℝ) • bracketTree p u v := by
  filter_upwards [prescribed_bracket_hard p A le_rfl (by decide) (by decide) h]
    with a ha u v hu hv
  have he := ha u v hu hv true
  have hs {n : ℕ} (f : Sector n) :
      symmetrize (rescalePacket a f) = rescalePacket a (symmetrize f) :=
    funext fun k => funext (symmetrize_rescalePacket a f k)
  rw [hs, hs, ite_eq_left rfl] at he
  exact he

/-- For a fixed positive width one, the signed errors cost a cubic
power of the common small scale times the radial residual sizes. -/
theorem exists_fastFive_active_price (hδ : 0 < δ) (hd : δ ≤ 1/2)
    {D L R : ℝ} (hD : 0 < D) (hL : 0 < L) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : CollisionData) (ϑ : Cutoff) (a t : ℝ), 0 < a →
      ∀ (z : ℂ), conj z = -z → ∀ (u : Sector 2) (v : Sector 3),
      Canonical.ScalarPair u → FastTensorTriple δ v →
      FastMassBound (a*D) u → FastMassBound (a*D) v →
      Ordered (cartesian c u) → Ordered (cartesian c v) →
      Ordered (cartesian c (labTimedSector t u)) → Ordered (cartesian c (labTimedSector t v)) →
      normSector (cartesian c (labTimedSector t u)) ≤ L →
      normSector (cartesian c (labTimedSector t v)) ≤ R →
      ∀ η : ℝ, 0 < η →
      normSector (cartesian c (timedActiveRadialResidual ϑ (some 1) t z u)) ≤ η →
      normSector (cartesian c (timedActiveRadialResidual ϑ (some 1) t z v)) ≤ η →
      ‖active p ϑ (some 1) (ordinaryBlock A c) (labTimedSector t u) (labTimedSector t v) +
        (z/2) * entry p (ordinaryBlock A c) u v‖ ≤ K * η * a^3 := by
  obtain ⟨C,hC,h⟩ := exists_fastFive_entry_price p hδ hd
  let K := C * D^3 * (L+R) / 4
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K+1, by positivity, ?_⟩
  intro A ϑ a t ha z hz u v hu hv hm hn ho hp ho' hp' hℓ hr η hη hηu hηv
  have hw : WidthValid (some 1) := ⟨one_pos, le_rfl⟩
  have hE := h A (a*D) (by positivity)
  have h₀ := (hE u v hu hv (Or.inl hm) ho.1 hp.1).1
  have h₁ := hE _ _ (fastScalar_labTimed t hu) (fastTensor_residual ϑ (some 1) t z hv)
    (Or.inl (hm.labTimed t)) ho'.1 (fastTimed_residual_memLp c ϑ hw (by decide) hp t z)
  have h₂ := hE _ _ (fastScalar_residual ϑ (some 1) t z hu) (fastTensor_labTimed t hv)
    (Or.inr (hn.labTimed t)) (fastTimed_residual_memLp c ϑ hw le_rfl ho t z) hp'.1
  refine (timed_activeRadial_entry_price p le_rfl (by decide) ϑ (some 1) _ u v t z hz
    h₀ h₁.1 h₂.1 _ _ h₁.2 h₂.2).trans ?_
  have hn₀ {m : ℕ} (f : Sector m) : 0 ≤ normSector f := Real.sqrt_nonneg _
  calc
    _ ≤ (C * (a*D)^3 * L * η + C * (a*D)^3 * η * R) / 4 :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hℓ (by positivity)) hηv (hn₀ _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hηu (by positivity)) hr (hn₀ _) (by positivity)))
        (by norm_num)
    _ = K * η * a^3 := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) (by positivity)

end QG.Scalar.Scattering
