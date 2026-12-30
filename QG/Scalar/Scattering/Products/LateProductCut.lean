import QG.Scalar.Scattering.Products.LateWickDated
import QG.Scalar.Scattering.DatedPackets.DatedGapBand
import QG.Scalar.Scattering.Trees.Expansion.DatedPathEnd

/-! Read the physical identity column on the same band as the regular
marked product. Keep the energy of every chronological output. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {A : CollisionData} {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : RadialDelay.Windows} {start : ℝ} {n : ℕ}

/-- The same scale test covers both the unmarked column and the cut legs. -/
theorem late_product_free (M : Ends z) (R : RadialProduct.Data p A f)
    (hcal : Calibrated p A f W start) (ha : Assigned x f) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ b : ℝ}, b ∈ Ioc (0 : ℝ) 1 →
      (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      ∀ (a : Fin n → Amp), (∀ i, Amplitude (a i)) →
      (∀ i q, a i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) → ∀ t,
        let u := invariant c (productLabel a)
        datedEnergyColumn M none t u = datedLower R.low t (p.inject n u) := by
  have ht : Tendsto (fun L : ℝ => c.hbar*(1/L)) atTop (nhds 0) := by
    simpa only [one_div,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c.hbar
  filter_upwards [ht.eventually (ge_mem_nhds one_pos),ht.eventually (gt_mem_nhds R.low.shifts.small.1)]
    with L hl he δ b hb hscale a ha' hband t u
  have hin (i) : inBand δ (b^2/32) (a i) := Eventually.of_forall fun q hq =>
    not_ne_iff.mp (mt (hband i q) hq)
  have hb' : b^2/32 ≤ 2*b := by
    nlinarith only [hb.1, mul_le_mul_of_nonneg_left hb.2 hb.1.le]
  have hcap : (n : ℝ)*c.hbar*(b^2/32) ≤ c.hbar*(1/L) := by
    refine le_trans ?_ hscale
    calc
      _ ≤ (n : ℝ)*c.hbar*(2*b) :=
        mul_le_mul_of_nonneg_left hb' (mul_nonneg (by positivity) c.quantum.le)
      _ = _ := by ring
  exact datedFlight_free M R hcal ha.1 t u hl he
    (boundedEnergy_mono hcap (datedGap_product_band p ha' (a := fun _ => δ) hin))

theorem DatedRotation.late_product_cut (h : DatedRotation x S Z Γ) (p : Packets x)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (n k : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ b : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 →
      (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      ∀ (j : Fin n → MarkKind) (g : Fin n → Amp), (∀ i, Amplitude (g i)) →
      (∀ i q, g i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) → ∀ t,
        let v := datedColourSum c Γ k (lateWickInput x S B j g t)
        v ∈ orderedLow S (2*n+k) ∧ boundedEnergy x (c.hbar*L^(-1/2:ℝ)) v := by
  filter_upwards [h.late_sum hF (2*n) k (by norm_num : (0 : ℝ) < 1/2)]
    with L hsum δ b hδ hb hscale j g hg hband t v
  have hc (i) := late_cut_low p hT B hF hδ hb (j i) (hg i) (hband i)
  obtain ⟨hcnt,hE,_⟩ := late_group_floor p S hF 2
    (fun i => cutMark (lateShear c) S B (j i) (g i))
    (fun i => (hc i).2) (fun i => (hc i).1) t
  obtain ⟨h₁,h₂,_⟩ := hsum _ hcnt (boundedEnergy_mono hscale hE)
  rw [show (-1+1/2:ℝ) = -1/2 by norm_num] at h₂
  exact ⟨h₁,h₂⟩

/-- Subtract the actual unmarked column and retain only the higher counts. -/
theorem late_product_difference (M : Ends z) (R : RadialProduct.Data p A f)
    (j : Fin n → MarkKind) (u : Sector n) (t : ℝ) (y m v : x.H.E) {A B C : ℝ}
    (hfree : datedEnergyColumn M none t u = datedLower R.low t (p.inject n u))
    (hall : ‖datedEnergyColumn M (some j) t u - datedLower R.low t (x.F.free (-t) y)‖ ≤ A)
    (hmain : ‖x.F.free (-t) m - p.inject n u‖ ≤ B)
    (hsmall : ‖y - m - v‖ ≤ C) :
    ‖markedEnergyCorrection M (some j) t u - datedLower R.low t (x.F.free (-t) v)‖ ≤ A+B+C := by
  let L := datedLower R.low t
  let U := x.F.free (-t)
  rw [markedEnergyCorrection,hfree]
  have hid : datedEnergyColumn M (some j) t u - L (p.inject n u) - L (U v) =
      (datedEnergyColumn M (some j) t u - L (U y)) + L (U m - p.inject n u) +
        L (U (y - m - v)) := by
    simp only [map_sub]
    abel
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hall ?_)) ?_)
  · rw [datedLower_norm]
    exact hmain
  · rw [datedLower_norm,free_norm]
    exact hsmall

end QG.Scalar.Scattering
