module

public import ConditionalGoldbach.Proofs.Main
public import ConditionalGoldbach.Proofs.Asymptotics
public import ConditionalGoldbach.Proofs.PrimePowers

/-! The paper's unnumbered prime-pair consequence, combining prime-power removal,
counting inequalities, and the proved conditional asymptotic in Theorem 1.1. -/
public section

set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace ConditionalGoldbach

theorem primePair_consequence (φ : ℝ → ℝ) (hφ : IsWeight φ)
    (hGRH : EvenEventually GRH) (hSpectral : HypothesisR ∨ ∃ h, HypothesisS h) :
    ∃ C : ℝ, 0 < C ∧ EvenEventually (fun N =>
      C * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) := by
  have hexS : ∃ h, HypothesisS h := by
    rcases hSpectral with hR | hS
    · exact ⟨fun N => Real.log (N : ℝ),
        theorem_1_2_hypothesisR_implies_S hR _ isAdmissible_log⟩
    · exact hS
  obtain ⟨h, hS⟩ := hexS
  obtain ⟨K, _, hK⟩ := theorem_1_1 φ hφ
  have hasym := (hK h hGRH hS).2 (1 / 2) (by norm_num)
  have hm : 0 < weightMass φ := weightMass_pos hφ
  have hε : 0 < weightMass φ * C2 / 2 := div_pos (mul_pos hm C2_pos) (by norm_num)
  have hbad := evenEventually_of_eventually
    ((tendsto_order.1 tendsto_prime_power_error).2 (weightMass φ * C2 / 2) hε)
  refine ⟨weightMass φ / 4, by positivity, ?_⟩
  obtain ⟨k, hk⟩ := hasym.and (hbad.and evenEventually_large)
  refine ⟨k, fun N hNk he => ?_⟩
  rcases hk N hNk he with ⟨happrox, hbadsmall, hlarge⟩
  rcases large_parameters hlarge with ⟨hN4, hlog, _⟩
  have hN : 0 < N := by omega
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < weightMass φ * singularSeries N := mul_pos hm (singularSeries_pos N)
  change |goldbach N φ / (weightMass φ * singularSeries N) - 1| < 1 / 2 at happrox
  have hratio : (1 / 2 : ℝ) < goldbach N φ / (weightMass φ * singularSeries N) := by
    linarith [(abs_lt.1 happrox).1]
  have hgold := (lt_div_iff₀ hden).1 hratio
  have hbadupper : badGoldbachMass N φ ≤ weightMass φ * singularSeries N / 4 := by
    have hbase := mul_le_mul_of_nonneg_left (singularSeries_uniform_lower N) hm.le
    calc
      _ ≤ 4 * Real.log N ^ 2 / Real.sqrt N := badGoldbachMass_le_sqrt N hN φ hφ
      _ ≤ weightMass φ * C2 / 2 := hbadsmall.le
      _ ≤ weightMass φ * singularSeries N / 4 := by linarith
  have hcount := goldbach_le_badGoldbachMass_add_primePairCount N hN φ hφ
  have hcountprod : (weightMass φ / 4) * singularSeries N ≤
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).2
  calc
    _ ≤ ((Real.log N ^ 2 / N) * (PrimePairCount N : ℝ)) * N :=
      mul_le_mul_of_nonneg_right hcountprod hNR.le
    _ = (PrimePairCount N : ℝ) * Real.log N ^ 2 := by
      field_simp

end ConditionalGoldbach

/-!
# A one-sided sufficient criterion for prime-pair lower bounds

Test the residual operator only on the Riesz vector of one fixed weight.
The criterion assumes a positive fixed margin. It does not establish that margin.
-/

@[expose] public section

open Filter
namespace ConditionalGoldbach

noncomputable def signedResidual (N : ℕ) [NeZero N] (ha : alpha N < beta) (φ : ℝ → ℝ) : ℝ :=
  (paperInner (residualOperator ha N (rieszVector N φ)) (rieszVector N φ)).re

theorem signedResidual_eq (N : ℕ) [NeZero N] (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N)
    (φ : ℝ → ℝ) (hw : IsWeight φ) (ha : alpha N < beta) :
    signedResidual N ha φ = weightMass φ * singularSeries N - goldbach N φ := by
  simpa only [signedResidual, Complex.ofReal_re] using
    congrArg Complex.re (theorem_7_1 N he hlarge hg φ hw ha).1.symm

/-- A bound at a single N. The sign is important here. -/
theorem count_bound_of_residual (N : ℕ) [NeZero N] (he : Even N)
    (hlarge : Real.exp 10 < (N : ℝ)) (hg : GRH N)
    (φ : ℝ → ℝ) (hw : IsWeight φ) (ha : alpha N < beta) :
    weightMass φ * singularSeries N - signedResidual N ha φ - primePowerLoss N ≤
      (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
  have hp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [signedResidual_eq N he hlarge hg φ hw ha, sub_sub_cancel]
  linarith only [badGoldbachMass_le_loss N hp φ hw,
    goldbach_le_badGoldbachMass_add_primePairCount N hp φ hw]

/-- A one-sided estimate in one direction with a fixed margin δ. -/
def ResidualMargin (φ : ℝ → ℝ) (δ : ℝ) : Prop :=
  EvenEventually fun N => ∀ (nz : NeZero N) (ha : alpha N < beta),
    @signedResidual N nz ha φ ≤ (weightMass φ - δ) * singularSeries N

/-- A sufficient operator estimate. Its right hand side need not be o(𝔖(N)). -/
def NormMargin (φ : ℝ → ℝ) (δ : ℝ) : Prop :=
  EvenEventually fun N => ∀ (nz : NeZero N) (ha : alpha N < beta),
    Real.exp 2 * weightEnergy φ * ‖@residualOperator (alpha N) ha N nz‖ ≤
      (weightMass φ - δ) * singularSeries N

theorem NormMargin.toResidual {φ : ℝ → ℝ} {δ : ℝ} (h : NormMargin φ δ)
    (hw : IsWeight φ) (hg : EvenEventually GRH) : ResidualMargin φ δ := by
  obtain ⟨k, hk⟩ := EvenEventually.and h (hg.and evenEventually_large)
  refine ⟨k, fun N hn he nz ha => ?_⟩
  obtain ⟨hbound, hG, hlarge⟩ := hk N hn he
  rw [signedResidual_eq N he hlarge hG φ hw ha]
  exact (le_abs_self _).trans ((theorem_7_1_uniform N he hlarge hG φ hw ha).trans
    (hbound nz ha))

/-- Every c below the margin is admissible. The threshold may depend on c. -/
theorem primePair_lower_of_margin {φ : ℝ → ℝ} {δ c : ℝ} (hw : IsWeight φ)
    (hg : EvenEventually GRH) (h : ResidualMargin φ δ) (hlt : c < δ) :
    EvenEventually (fun N =>
      c * singularSeries N * N / Real.log N ^ 2 ≤ (PrimePairCount N : ℝ)) := by
  have hdiff := sub_pos.mpr hlt
  have hsmall := evenEventually_of_eventually
    ((tendsto_order.1 tendsto_prime_power_error).2 ((δ - c) * (2 * C2))
      (mul_pos hdiff (mul_pos (by norm_num) C2_pos)))
  obtain ⟨k, hk⟩ := EvenEventually.and h (hg.and (hsmall.and evenEventually_large))
  refine ⟨k, fun N hn he => ?_⟩
  obtain ⟨hmargin, hG, herror, hlarge⟩ := hk N hn he
  obtain ⟨h4, hlog, ha⟩ := large_parameters hlarge
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let : NeZero N := ⟨by omega⟩
  have hloss : primePowerLoss N ≤ (δ - c) * singularSeries N :=
    (min_le_left _ _).trans (herror.le.trans
      (mul_le_mul_of_nonneg_left (singularSeries_uniform_lower N) hdiff.le))
  have hcount : c * singularSeries N ≤ (Real.log N ^ 2 / N) * (PrimePairCount N : ℝ) := by
    linarith only [hloss, hmargin inferInstance ha,
      count_bound_of_residual N he hlarge hG φ hw ha]
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  calc
    _ ≤ (Real.log N ^ 2 / N * (PrimePairCount N : ℝ)) * N :=
      mul_le_mul_of_nonneg_right hcount hN.le
    _ = (PrimePairCount N : ℝ) * Real.log N ^ 2 := by field_simp

end ConditionalGoldbach
