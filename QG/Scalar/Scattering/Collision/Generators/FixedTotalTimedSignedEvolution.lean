import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedSignedGenerator
import QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetInduction

/-! Timed derivative prices for the actual finite signed Wick evolution. -/

noncomputable section
open Filter NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

set_option maxHeartbeats 2100000 in
/-- One degree reserve and one low-mass chart give the finite weighted
logarithmic derivatives of the literal signed Wick evolution. The order-zero
decodings converge strongly to the group of the given physical graph core. -/
theorem exists_trialPrescribed_fixedTotal_timedSigned_logJets
    (A₀ : CollisionData) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ (c : Constants), OrderedChargeEquation c A → ∀ {B : ℝ}, 0 ≤ B →
          ∃ ε > (0 : ℝ), ∃ C D : ℕ → ℝ → ℝ → ℝ,
            (∀ k b η, 0 ≤ C k b η) ∧ (∀ k b δ, 0 ≤ D k b δ) ∧
            ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
              ∀ {X : ℝ}, (∀ k : ℕ, ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X)) →
              ∀ M : ℕ → ℝ, (∀ k, 0 ≤ M k) →
              (∀ k j, j ≤ k → ∀ y < X, ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ M k) →
              ∀ (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
                (restTrialPoint c x).property)),
              (∀ x, Real.exp (logMassOfLogCollision c x) < ε → x < X → ∀ N u v,
                ⟪v,T x N u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c β)
                  (restTrialPoint c x) N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)) →
              ∀ x, Real.exp (logMassOfLogCollision c x) < ε → x < X →
                let K := fixedTotalTimedSignedGenerator c T
                (∀ N (k : ℕ), ContDiffAt ℝ k (K N) x ∧
                  ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ η : ℝ, 0 < η → η ≤ a-b →
                    FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
                      (iteratedDeriv k (K N) x) (C k (M k) η)) ∧
                let P := restTrialPoint c x
                let H := fixedTotalOccupationSumHilbert P P.property
                let Core := fixedTotalFiniteOccupations P P.property
                ∀ (S : Spectrum H) (G : BoundedInteraction.Group H),
                  Stone S G.U → IsGraphCore S.operator Core →
                  ∀ hCore : Core ≤ S.operator.domain,
                  (∀ u v : Core, ⟪v.val,S.operator ⟨u.val,hCore u.property⟩⟫_ℂ =
                    fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v) →
                  ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a), a ≤ 2 → ∀ t : ℝ, |t| ≤ a-b →
                    let da := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future)
                      a (hb.trans hba.le)
                    let db := fixedTotalWeightDecode (P := (1,0)) (hP := unitOccupationTotal_future) b hb
                    (∃ (E : ℕ → Op₀) (U : Op₀),
                      (∀ N u, db (E N u) = exp (t • K N x) (da u)) ∧
                      (∀ u, db (U u) = (fixedTotalRestGroup P P.property G).U t (da u)) ∧
                      (∀ N, ‖E N‖ ≤ 2) ∧ ‖U‖ ≤ 2 ∧
                      ∀ u, Tendsto (fun N => E N u) atTop (𝓝 (U u))) ∧
                    (∀ N k δ, 0 < δ → |t| + δ ≤ a-b →
                      FixedTotalTimedJetWeightBound a b (hb.trans hba.le) hb
                        (iteratedDeriv k (fun y => exp (t • K N y)) x) (D k (M k) δ)) := by
  obtain ⟨P₀,_,hPp,hPc,hTimed⟩ := exists_trialPrescribed_fixedTotal_restTimedWeighted_evolution cap hcap
  obtain ⟨R,hRA,hRp,hRc,hGenerator⟩ := exists_fixedTotalTimedSignedGenerator_prices A₀ P₀ hPp
  refine ⟨R,hRA,hRp,fun d => (hRc d).trans (hPc d),?_⟩
  intro A hχ hR hRatio hRs c hCharge B hB
  obtain ⟨εTime,hεTime,hTime⟩ :=
    hTimed A (fun d => (hR d).trans (hRc d)) hRatio hRs c hB
  obtain ⟨εGen,hεGen,C,hC,hGen⟩ := hGenerator A hχ hR hRatio hRs c hCharge
  choose D hD hDuhamel using fun (k : ℕ) (b : ℝ) =>
    exists_fixedTotal_timedDuhamelJet_weight_bounds k (fun η l => C l b η) (fun η l => hC l b η)
  let ε := min εTime εGen
  refine ⟨ε,lt_min hεTime hεGen,C,fun k b δ => D k b k δ,hC,fun k b δ => hD k b k δ,?_⟩
  intro β hβ hGlobal X hSmooth M hM hJets T hT x hx hxX K
  have hEval (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
      (hJL : ∀ k j, j ≤ k → ∀ y < X, ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ L k) :=
    hGen β hβ hGlobal hSmooth L hL hJL (min_le_right εTime εGen) T hT x hx hxX
  refine ⟨hEval M hM hJets,?_⟩
  intro P H Core S G hStone hGraph hCore hEntry a b hb hba ha t ht da db
  have hTimeAt (p q : ℝ) (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 2)
      (s : ℝ) (hs : |s| ≤ p-q) :=
    hTime β hβ hGlobal P.property (hx.le.trans (min_le_left εTime εGen))
      S G (T x) hStone hGraph hCore hEntry (hT x hx hxX) hq hqp hp s hs
  refine ⟨?_,?_⟩
  · simpa only [K,fixedTotalTimedSignedGenerator] using hTimeAt a b hb hba ha t ht
  · intro N k δ hδ hGap
    have hProp {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 2) (s : ℝ)
        (hs : |s| ≤ p-q) :
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq (exp (s • K N x)) 2 := by
      obtain ⟨E,_,hE,_,hEn,_,_⟩ := hTimeAt p q hq hqp hp s hs
      exact ⟨E N,ContinuousLinearMap.ext (hE N),hEn N⟩
    let L (l : ℕ) := if l ≤ k then M k else M l
    have hL (l : ℕ) : 0 ≤ L l := by
      unfold L
      split <;> apply hM
    have hJL (l j : ℕ) (hj : j ≤ l) (y : ℝ) (hy : y < X) :
        ‖iteratedDeriv j (fun z => β (Real.exp z)) y‖ ≤ L l := by
      by_cases hl : l ≤ k
      · simpa only [L,ite_eq_left hl] using hJets k j (hj.trans hl) y hy
      · simpa only [L,ite_eq_right hl] using hJets l j hj y hy
    have hUpper l (_hl : 0 < l) (hlk : l ≤ k) (η : ℝ) (hη : 0 < η)
        {p q : ℝ} (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 2) (hgap : η ≤ p-q) :
        FixedTotalTimedJetWeightBound p q (hq.trans hqp.le) hq
          (iteratedDeriv l (K N) x) (C l (M k) η) := by
      simpa only [L,ite_eq_left hlk] using (hEval L hL hJL N l).2 hq hqp hp η hη hgap
    exact hDuhamel k (M k) x (hEval M hM hJets N k).1 hProp hUpper k le_rfl δ hδ hb hba ha t hGap

end QG.Scalar.Scattering
