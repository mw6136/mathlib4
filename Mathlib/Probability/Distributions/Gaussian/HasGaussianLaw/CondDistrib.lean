/-
Copyright (c) 2026 Michael D. Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael D. Walker
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Conditional distribution of Gaussian random variables

If `(X, Y)` is a Gaussian random vector in `ℝ × ℝ`, then the conditional distribution of `Y` given
`X = x` is the Gaussian distribution with mean
$`\mathbb{E}[Y] + \frac{\mathrm{Cov}(X, Y)}{\mathrm{Var}(X)} (x - \mathbb{E}[X])` and variance
$`\mathrm{Var}(Y) - \frac{\mathrm{Cov}(X, Y)^2}{\mathrm{Var}(X)}`.

The proof uses that for $`c = \mathrm{Cov}(X, Y) / \mathrm{Var}(X)`, the residual $`Y - c X` is
Gaussian and independent of `X` (`HasGaussianLaw.indepFun_sub_mul`). Since $`Y = (Y - c X) + c X`,
the conditional distribution of `Y` given `X = x` is the law of $`Y - c X` shifted by $`c x`.

## Main statements

* `HasGaussianLaw.condDistrib_ae_eq_gaussianReal`: the conditional distribution of `Y` given `X`
  for a Gaussian pair `(X, Y)` of real random variables.

## Tags

Gaussian random variable, conditional distribution
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- If `(X, Y)` is a Gaussian pair of real random variables, then for almost every `x` (with
respect to the law of `X`), the conditional distribution of `Y` given `X = x` is the Gaussian
distribution with mean
$`\mathbb{E}[Y] + \frac{\mathrm{Cov}(X, Y)}{\mathrm{Var}(X)} (x - \mathbb{E}[X])` and variance
$`\mathrm{Var}(Y) - \frac{\mathrm{Cov}(X, Y)^2}{\mathrm{Var}(X)}`.

If $`\mathrm{Var}(X) = 0`, the convention `a / 0 = 0` gives the law of `Y`, as it should, since `X`
is then almost surely constant. -/
theorem HasGaussianLaw.condDistrib_ae_eq_gaussianReal [IsFiniteMeasure P]
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) :
    condDistrib Y X P =ᵐ[P.map X] fun x ↦
      gaussianReal (P[Y] + cov[X, Y; P] / Var[X; P] * (x - P[X]))
        (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal := by
  set c := cov[X, Y; P] / Var[X; P] with hc_def
  have hX := hXY.fst.memLp_two
  -- `c * Var[X] = Cov[X, Y]` also holds if `Var[X] = 0`, since `X` is then a.s. constant
  have hc : c * Var[X; P] = cov[X, Y; P] := by
    obtain h | h := eq_or_ne Var[X; P] 0
    · rw [h, mul_zero, eq_comm, covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_integral_of_variance_eq_zero hX h] with ω hω
      simp [hω]
    · exact div_mul_cancel₀ _ h
  have hZ : HasGaussianLaw (fun ω ↦ Y ω - c * X ω) P :=
    hXY.map_fun (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let κ : Kernel ℝ ℝ := ⟨fun x ↦ gaussianReal (P[Y] + c * (x - P[X]))
    (Var[Y; P] - cov[X, Y; P] ^ 2 / Var[X; P]).toNNReal, by fun_prop⟩
  have : IsMarkovKernel κ := ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  -- `κ x` is the law of `Y - c X` shifted by `c x`
  have hκ (x : ℝ) : κ x = (P.map fun ω ↦ Y ω - c * X ω).map (· + c * x) := by
    rw [hZ.map_eq_gaussianReal, gaussianReal_map_add_const,
      integral_sub hXY.snd.integrable (hXY.fst.integrable.const_mul c), integral_const_mul,
      variance_fun_sub hXY.snd.memLp_two (hX.const_mul c), covariance_const_mul_right,
      variance_const_mul, covariance_comm Y X]
    change gaussianReal _ _ = _
    congr 1
    · ring
    · congr 1
      linear_combination -c * hc + cov[X, Y; P] * hc_def
  have hg : Measurable fun p : ℝ × ℝ ↦ (p.1, p.2 + c * p.1) := by fun_prop
  refine condDistrib_ae_eq_of_measure_eq_compProd (κ := κ) hXY.fst.aemeasurable
    hXY.snd.aemeasurable ?_
  calc P.map (fun ω ↦ (X ω, Y ω))
  _ = (P.map fun ω ↦ (X ω, Y ω - c * X ω)).map fun p ↦ (p.1, p.2 + c * p.1) := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (hXY.fst.aemeasurable.prodMk hZ.aemeasurable)]
    simp [Function.comp_def]
  _ = ((P.map X).prod (P.map fun ω ↦ Y ω - c * X ω)).map fun p ↦ (p.1, p.2 + c * p.1) := by
    rw [(hXY.indepFun_sub_mul hc).map_prod_eq_prod_map_map hXY.fst.aemeasurable hZ.aemeasurable]
  _ = P.map X ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [hκ, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl

end ProbabilityTheory
