import QG.Scalar.Scattering.LateTime.Waves.LateTrialSeparated
import QG.Scalar.Scattering.LateTime.Waves.LateRegularColumn
import QG.Scalar.Scattering.LateTime.Waves.LateFlightScale
import QG.Scalar.Scattering.LateTime.Waves.LateSumCorrection

/-! Split expansion on the original correlated ordered packet. Choose
the finite interpolation first, the Taylor order second, and the
waiting exponent last. The three choices precede the hard supports. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration

variable {N : ℕ} {c : Constants} {windows : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {start : ℝ} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {T : Op x.H} {Z Q : Unitary x.H x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {A : CollisionData}

/-- At precision rᵈ, all occupations above n share the same physical
energy ceiling and the same polynomial regularity and support powers.
The free inversions in this statement occur at the actual end date. -/
def LatePacketFlight (M : Ends z) (R : RadialProduct.Data p A f) (S : Sectors x.H)
    (n d : ℕ) : Prop :=
  ∃ N l m : ℕ, ∀ {P : Set (Shell n)} {F : Set (Sector n)},
    IsCompact P → SmoothPackets c F P → ∀ {δ R₀ : ℝ}, 0 < δ → 0 < R₀ →
    (∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar * δ) (c.hbar * R₀)) →
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ j : EndKind n,
      ∃ v : ℝ → x.H.E, LateSplitFlight x S n N (r^9) ((r^3)^2/32) (r^l)
          (r^(m+d)) (c.hbar*r) (C/r^m) v ∧
        ∀ t, 1 ≤ |t| * (r^(m+d))^24 →
          ‖markedEnergyCorrection M j t (rescalePacket (r^8) u) -
            datedLower R.low t (x.F.free (-t) (v t))‖ ≤ C*r^d

set_option maxHeartbeats 2000000 in
theorem OrderedColumns.late_packet_flight (hm : OrderedColumns S T M)
    (R : RadialProduct.Data p A f) (hcal : Calibrated p A f W start) (ha : Assigned x f)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z) (hreg : f.regular = Z.trans Q)
    {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → V v = v)
    {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : LatePacketFlight M R S n d := by
  obtain ⟨q,hsep⟩ := late_trial_separated c n d
  let k := d+q+1
  let m := q + (q*n+9*lateProductCost n k)
  obtain ⟨A₀,hA,hSum⟩ := hm.late_sum_correction R n
  refine ⟨2*n+k,19*3^k,m,?_⟩
  intro P F hP hF δ R₀ hδ hR hp
  obtain ⟨K,hK,hTrials⟩ := hsep hP hF hδ hR hp
  have hK₀ := zero_le_one.trans hK
  obtain ⟨H,hH,hcol⟩ := hm.late_regular_column R hcal ha hT B hx hvac hs hd hZ hreg
    hn (show 1 ≤ k from Nat.succ_pos _) hE (fun V hV v hv _ => hfix V hV v hv) hK₀
  obtain ⟨D,hD,hprice⟩ := late_flight_price n q k d (by unfold k; omega) hK hH hA
  obtain ⟨ht,hscale⟩ := late_flight_scale c n
  refine ⟨D,hD,?_⟩
  filter_upwards [hTrials,hscale,ht.eventually hcol] with r htr hr hc u hu j
  obtain ⟨hr,hb,hL,hfloor⟩ := hr
  have hr₀ := hr.1
  have hunit (i : ℕ) : r^i ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 _,pow_le_one₀ hr.1.le hr.2⟩
  cases j with
  | none =>
    refine ⟨fun _ => 0,LateSplitFlight.zero (by positivity),fun t _ => ?_⟩
    simp only [markedEnergyCorrection,sub_self,map_zero,norm_zero]
    positivity
  | some j =>
    obtain ⟨hOrd,ι,inst,b,g,hb₀,hg,hgN,hgs,he⟩ := htr u hu
    have hD' : 1 ≤ K/r^q := hK.trans (le_div_self hK₀ (hunit q).1 (hunit q).2)
    rw [hL] at hc
    choose v hv hErr using fun i => hc (hunit 9) (hunit 3) hb hD' (hunit (m+d))
      j (g i) (hg i) (hgN i) (hgs i)
    have hPrice := hprice hr hb₀
    have hFloor : r^(19*3^k) ≤ ((r^9)^2/32)^(3^k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hfloor _
    refine ⟨fun t => ∑ i, b i • v i t, (LateSplitFlight.sum b hv).mono hFloor hPrice.1,?_⟩
    intro t ht
    exact (hSum ι b g (fun i l => (hg i l).valid) (some j) t _ hOrd
      (fun i => v i t) _ (fun i => hErr i t ht)).trans
        ((add_le_add (mul_le_mul_of_nonneg_left he hA) le_rfl).trans hPrice.2)

end QG.Scalar.Scattering
