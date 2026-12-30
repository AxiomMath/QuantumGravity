import QG.Scalar.Scattering.LateTime.Waves.LateColourSum
import QG.Scalar.Scattering.Products.FieldColourPole
import QG.Scalar.Scattering.Transport.FieldPlacement
import QG.Scalar.Scattering.Products.MarkCutBound

/-! At the protected energies the one-body return of a finite colour
polynomial reads the measured residue to the same Taylor accuracy.
Only the actual pre-rotation input and post-rotation polynomial need
to lie in the protected interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Canonical.RadialGroup

open private orderedCount_unitary_of_fixed_low from QG.Scalar.Scattering.Products.FieldColourPole

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {T : Op x.H} {f : Factors x} {w : Field x} {A : CollisionData} {full : Bool}
    {Z Q : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

/-- Reading the pole after the approximate rotation costs only its
applied norm error. -/
theorem late_return_projection (z : Residues p f w) (hF : x.F = S.fock c.hbar)
    (ha : Assigned x f) (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hreg : f.regular = Z.trans Q) (j : MarkKind) {g : Amp} (hg : Amplitude g)
    {u v : x.H.E} (hvac : z.vacuum j g = x.J u)
    (hu : fieldPlacement f u = u) (hv : Q v = v) :
    ‖p.single (z.z j g) - orderedCount S 1 v‖ ≤ ‖Z u - v‖ := by
  have he : orderedCount S 1 (x.energyMap (x.J u)) = p.single (z.z j g) := by
    have h := congrArg x.energyMap (z.image j g hg)
    rw [z.spectral _ (z.positive j g hg).1, pole_energyMap, hvac, hF] at h
    simpa only [orderedCount,Nat.cast_one,Sectors.fock] using h
  rw [fieldPlacement_spectral ha,hu,hreg,LinearIsometryEquiv.trans_apply,
    orderedCount_unitary_of_fixed_low hF (fun _ h => radial_low hgen hR h) le_rfl] at he
  have hbound (a : x.H.E) : ‖orderedCount S 1 a‖ ≤ ‖a‖ :=
    (fromSpectral (S.fock c.hbar).number).toEvents.contract (measurableSet_singleton _) a
  have h := hbound (Q (Z u - v))
  rw [Q.norm_map,map_sub,hv,map_sub,he] at h
  exact h

/-- The same energy and number floors that protect the dated columns
suffice for the individual return. The zero-count coefficient vanishes
and the first coefficient is accurate to any fixed order. -/
theorem DatedRotation.late_return (h : DatedRotation x S Z Γ)
    (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (ha : Assigned x f) (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hreg : f.regular = Z.trans Q) (k : ℕ) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2+k) v → U v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ (j : MarkKind) (g : Amp), Amplitude g →
      let u := cutMark (lateShear c) S B j g
      let v := datedColourSum c Γ k u
      boundedEnergy x (c.hbar * (1/L)) u →
      v ∈ orderedLow S (2+k) ∧ boundedEnergy x (c.hbar * L ^ (-1/2 : ℝ)) v ∧
        orderedCount S 0 v = 0 ∧
        ‖p.single (z.z j g) - orderedCount S 1 v‖ ≤
          3*((k : ℝ)+2)*((L ^ (-1/2 : ℝ))^(k+1)*(17/16*normAmp g)) := by
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  have hsmall : Tendsto (fun L : ℝ => c.hbar * L ^ (-1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div,mul_zero] using (tendsto_rpow_neg_atTop hhalf).const_mul c.hbar
  have hbase : Tendsto (fun L : ℝ => c.hbar * (1/L)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c.hbar
  filter_upwards [h.late_sum hF 2 k hhalf,hsmall.eventually (ge_mem_nhds hE),
    hbase.eventually (ge_mem_nhds hE),eventually_gt_atTop (0 : ℝ)]
    with L hsum htop hlo hL j g hg u v hu
  have hn := (cutMark_counts p (lateShear c) S B hF j hg).2
  obtain ⟨hc,he,hz,hd⟩ := hsum u ((field_count_iff S hF).mpr hn) hu
  rw [show (-1+1/2 : ℝ) = -1/2 by norm_num] at he hd
  have h₀ := hz (cutMark_count_zero p hT B hF j hg)
  have hpre (U) (hU : U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q]) :
      U u = u :=
    hfix U hU u (boundedEnergy_mono hlo hu) (finiteCount_mono (Nat.le_add_right _ _) hn)
  have hpl : fieldPlacement f u = u := by
    simp only [fieldPlacement,LinearIsometryEquiv.trans_apply,hpre f.emission (by simp),
      hpre f.occupied (by simp),hpre f.clockRotation.symm (by simp),hpre f.binding (by simp),
      hpre f.placement (by simp)]
  have hpost : Q v = v :=
    hfix Q (by simp) v (boundedEnergy_mono htop he) ((field_count_iff S hF).mp hc)
  refine ⟨hc,he,h₀,(late_return_projection z hF ha hgen hR hreg j hg
    (by rw [hvac]) hpl hpost).trans (hd.trans ?_)⟩
  rw [Nat.cast_ofNat, show (2 : ℝ)+1 = 3 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cutMark_norm p S B hF j hg) (by positivity)) (by positivity)

end QG.Scalar.Scattering
