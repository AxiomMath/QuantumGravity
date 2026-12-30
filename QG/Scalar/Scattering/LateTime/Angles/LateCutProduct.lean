import QG.Scalar.Scattering.Products.LateFieldCreate
import QG.Scalar.Scattering.Transport.FieldCutProduct
import QG.Scalar.Scattering.Transport.FieldMergeDecay
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest

/-! Quantitative comparison of the normalized cut column with the field product. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private flight_norm from QG.Scalar.Scattering.Products.OrderedIncident
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H} {T : Op x.H}
  {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}

/-- A uniform bound on the count-two sector tests controls the deviation
of the normalized cut column from its independently modulated field product. -/
theorem OrderedColumns.late_cut_product (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ (j : Fin n → MarkKind) (g : Fin n → Amp),
      (∀ i, Amplitude (g i)) → (∀ i, normAmp (z.undo (j i) (g i)) ≤ K) →
      ∀ (t ε : ℝ), 0 ≤ ε →
      (∀ i, ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ‖sectorInner (addSlot (oneBody (configuration u)) (oneBody (configuration v)))
          (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ •
            S.wave 2 (T (markComplex (j i) (orderedShift S) (z.undo (j i) (g i)))) k)‖ ≤ ε) →
      ‖M.C n j t (invariant c (productLabel g)) -
        x.J (fieldNormalized (x := x) S 2 (fieldInput z S B j g) t)‖ ≤ C*ε := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  let N := 2*n+6
  have hN : 2*n ≤ N := by dsimp [N]; omega
  obtain ⟨C,hC,hCreate⟩ := late_field_create S T n N hN (4*K) (by positivity)
  let σ := (Real.sqrt (n.factorial : ℝ))⁻¹
  have hσ : 0 ≤ σ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h₂ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  refine ⟨σ*(C*(4*Real.sqrt 2)), by positivity, ?_⟩
  intro j g hg hKbound t ε hε hTest
  let a (i : Fin n) := z.undo (j i) (g i)
  let q (i : Fin n) := freeFlight t (a i)
  let u (i : Fin n) := p.single (q i)
  let r (i : Fin n) := markComplex (j i) (orderedShift S) (q i)
  let v (i : Fin n) := fieldFlight x t (fieldInput z S B j g i)
  have ha (i : Fin n) : Amplitude (a i) := (z.positive _ _ (hg i)).2.1
  have hq (i : Fin n) : Amplitude (q i) := incident_valid z (j i) t (hg i)
  have hv : v = fun i => u i + Complex.I • orderedCount S 2 (T (r i)) := by
    funext i
    exact (cutMark_freeFlight p S B hx (j i) t (ha i)).symm.trans
      (cutMark_ordered p hT B hF (j i) (hq i))
  have hu (i : Fin n) : ‖u i‖ ≤ K :=
    ((single_norm p (hq i)).trans (flight_norm t _)).trans_le (hKbound i)
  have hr (i : Fin n) : ‖r i‖ ≤ 4*K := by
    obtain ⟨R,hR,hShift,_⟩ := exists_orderedShift p S hF (j i)
    change ‖markComplex (j i) (orderedShift S) (q i)‖ ≤ _
    rw [← hShift _ (hq i)]
    exact (R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left (hu i) (by norm_num))
  have hOpening (i : Fin n) :
      ‖(orderedOpening S T).adjoint ∘L orderedInsert (r i)‖ ≤ 4*(Real.sqrt 2*ε) := by
    refine hT.merge_test_norm_unit (r i) (mul_nonneg h₂ hε) ?_
    intro a₁ a₂ h₁ h₂'
    let s := T (markComplex (j i) (orderedShift S) (a i))
    let s₂ := orderedCount S 2 s
    have hFlight := fieldFlight_wave x 2 s₂ t
    rw [hF] at hFlight
    have hWave : S.wave 2 (fieldFlight x t s₂) =ᵐ[volume] fun k =>
        forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave 2 s k := by
      filter_upwards [hFlight, orderedCount_wave_same S 2 s] with k hk hk₂
      exact hk.trans (congrArg (fun A => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • A) hk₂)
    change ‖⟪orderedPure (orderedPower S 1 a₁) (orderedPower S 1 a₂),
      orderedOpening S T (markComplex (j i) (orderedShift S) (freeFlight t (a i)))⟫_ℂ‖ ≤ _
    rw [fieldOpening_flight p hT B hx (j i) (ha i), fieldOpening_pair,
      sectorInner_congr EventuallyEq.rfl hWave, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h₂]
    exact mul_le_mul_of_nonneg_left (hTest i a₁ a₂ h₁ h₂') h₂
  obtain ⟨b,hb,he⟩ := hm.product n j t g hg
  have hdiff : ‖b Finset.univ - fieldProduct S 2 v Finset.univ‖ ≤ C*(4*(Real.sqrt 2*ε)) := by
    rw [hv]
    exact hCreate u r b (4*(Real.sqrt 2*ε)) (by positivity)
      (fun i => orderedCount_one_single p hF (hq i))
      (fun i => (hu i).trans (by linarith only [hK])) hr hOpening hb.empty hb.step Finset.univ
  have hScale (y : x.H.E) : x.J (σ • y) = σ • x.J y := by
    simp only [← Complex.coe_smul, map_smul]
  rw [he]
  change ‖σ • x.J (b Finset.univ) - x.J (σ • fieldProduct S 2 v Finset.univ)‖ ≤ _
  rw [hScale, ← smul_sub, ← map_sub, norm_smul, x.J.norm_map, Real.norm_of_nonneg hσ]
  exact (mul_le_mul_of_nonneg_left hdiff hσ).trans_eq (by ring)

end QG.Scalar.Scattering
