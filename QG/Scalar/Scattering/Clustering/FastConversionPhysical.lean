import QG.Scalar.Scattering.Clustering.FastConversionDifference
import QG.Scalar.Scattering.Clustering.FastConversionInputs
import QG.Scalar.Scattering.Clustering.FastConversionShift
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow

/-! The bounded-energy conversion at independent fast dates, from
the physical composition of the hard shift and the inserted flow. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Canonical.LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- Both factors are conjugated by the flight at this end. -/
def datedLower (L : LowerClock.Data p A ϑ d B) (t : ℝ) : Op x.H :=
  delayFreeConjugate x (unitaryOp (L.insert.run 1)) t *
    delayFreeConjugate x (unitaryOp (L.shift.run 1)) t

/-- Matrix entry of the actual lower product in scaled variables. -/
def datedLowerEntry (L : LowerClock.Data p A ϑ d B) (a t s : ℝ) (u v : x.H.E) : ℂ :=
  ⟪datedLower L s (x.F.scaling a⁻¹ v), datedLower L t (x.F.scaling a⁻¹ u)⟫_ℂ

private theorem conversion_scale (c : Constants) {D η K ε : ℝ}
    (hD : 0 < D) (hη : 0 < η) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b^5 = a * D ∧ a * D ≤ η ∧
      K * b^12 < ε * a^2 := by
  filter_upwards [fastTrial_scale c hD one_pos hη hε (div_nonneg hK hD.le)] with a ha
  obtain ⟨b,hb,hb₁,hr,hE,_,h⟩ := ha
  refine ⟨b,hb,hb₁,hr,hE,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ b^5 by positivity)
  calc
    K * b^12 * b^5 = K * b^17 := by ring
    _ ≤ K * b^16 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ (by decide)) hK
    _ = K / D * b^16 * D := by field_simp
    _ < ε * a^3 * D := mul_lt_mul_of_pos_right h hD
    _ = ε * a^2 * b^5 := by rw [hr]; ring

/-- On bounded scaled energy and either allowed occupation, the measured
lower pairing has the uniform expansion a² times a bounded operator, with
an o(a²) remainder. The operator and its adjoint have the two signed
strong limits at arbitrary independent fast dates. -/
theorem fastConversion_lower
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) {D : ℝ} (hD : 0 < D) (n : ℕ) (hn : n ≤ 1)
    {a t s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun j => a j * t j) atTop (times out))
    (hs : Tendsto (fun j => a j * s j) atTop (times (!out))) :
    ∃ (T : ℕ → Op x.H) (Y : Op x.H) (C : ℝ),
      (∀ j, ‖T j‖ ≤ C) ∧
      (∀ u v, HasSum (fun k => RadialForms.lifted x
        (RadialForms.entry p (fastConversionKernel d A c D k 0)) n u v) ⟪v, Y u⟫_ℂ) ∧
      (∀ u, Tendsto (fun j => T j u) atTop
        (𝓝 ((if out then -Complex.I else Complex.I) • Y u))) ∧
      (∀ v, Tendsto (fun j => (T j).adjoint v) atTop
        (𝓝 (conj (if out then -Complex.I else Complex.I) • Y.adjoint v))) ∧
      ∀ M > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ u v : x.H.E,
          boundedEnergy x D u → boundedEnergy x D v → ‖u‖ ≤ M → ‖v‖ ≤ M →
          x.F.number.P {((2+n : ℕ) : ℝ)} u = u → x.F.number.P {((2+n : ℕ) : ℝ)} v = v →
          fastTwoScalars x u = u →
          (∀ᵐ l ∂volume, ∀ i, x.F.wave (2+n) v l i ≠ 0 → ∀ b, i b ≠ sc) →
          ‖datedLowerEntry L (a j) (t j) (s j) u v - (a j : ℂ)^2 * ⟪v, T j u⟫_ℂ‖ <
            ε * a j ^ 2 := by
  obtain ⟨T,Y,C,hC,hY,hlim,hlim',η,hη,K,hK,hconv⟩ :=
    fastConversion_difference S hF L hp h D n hn ha out ht hs
  refine ⟨T,Y,C,hC,hY,hlim,hlim',?_⟩
  intro M hM ε hε
  obtain ⟨δ,hδ,J,hJ,hshift⟩ := fastConversion_shift L hp h g gain hM
  have he := conversion_scale c hD (lt_min hη hδ) (add_nonneg hJ
    (show 0 ≤ K*M*M by positivity)) hε
  filter_upwards [ha.eventually he, ha.eventually self_mem_nhdsWithin]
    with j hj hpos u v hu hv hmu hmv hnu hnv hsc hten
  have hj' : 0 < a j := hpos
  obtain ⟨b,hb,hb₁,hr,hsmall,herr⟩ := hj
  obtain ⟨hU,hV,hNU,hNV,hSU,hSV,htensor⟩ :=
    fastConversion_inputs S hF n hj' hu hv hnu hnv hsc hten
  obtain ⟨y,z,hy,hz,hW⟩ := hshift hb hb₁ (hr.trans_le (hsmall.trans (min_le_right _ _)))
    n hn (hr.symm ▸ hU) (hr.symm ▸ hV)
    ((x.F.scaling (a j)⁻¹).norm_map u |>.trans_le hmu)
    ((x.F.scaling (a j)⁻¹).norm_map v |>.trans_le hmv)
    hNU hNV hSU hSV (t j) (s j)
  have hX := hconv j hj' (mul_pos hj' hD) (hsmall.trans (min_le_left _ _))
    u v hU hV hNU hNV hSU htensor y z hy hz
  refine lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hW hX)) (lt_of_le_of_lt ?_ herr)
  rw [add_mul, ← hr]
  apply add_le_add le_rfl
  calc
    K * (b^5)^3 * ‖u‖ * ‖v‖ ≤ K * (b^5)^3 * M * M := by gcongr
    _ = K * M * M * b^15 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ (by decide)) (by positivity)

end QG.Scalar.Scattering
