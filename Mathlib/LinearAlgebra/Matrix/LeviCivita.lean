/-
Copyright (c) 2026 Michael D. Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael D. Walker
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Levi-Civita symbol

This file defines the Levi-Civita symbol `leviCivitaSymbol f` of a map `f : ι → ι` on a finite type
`ι`: it is the sign of `f` if `f` is bijective, and `0` otherwise. For `ι = Fin n` and
`f = ![i₁, ..., iₙ]` it is the symbol $`\varepsilon_{i_1 \dots i_n}` of tensor calculus,
normalized by $`\varepsilon_{0 1 \dots (n - 1)} = 1`.

## Main definitions

* `leviCivitaSymbol`: the Levi-Civita symbol of a map `f : ι → ι`, as an integer.

## Main results

* `leviCivitaSymbol_perm`: the symbol of a permutation is its sign.
* `leviCivitaSymbol_eq_zero_iff`: the symbol of `f` vanishes if and only if `f` is not injective.
* `leviCivitaSymbol_comp_perm`: permuting the indices multiplies the symbol by the sign of the
  permutation.
* `Int.cast_leviCivitaSymbol`: in any commutative ring, the symbol of `f` is the determinant of the
  matrix whose rows are the standard basis vectors $`e_{f(i)}`.
* `leviCivitaSymbol_mul_leviCivitaSymbol`: the product of two symbols is a determinant of Kronecker
  deltas, $`\varepsilon_f \varepsilon_g = \det (\delta_{f(a) g(b)})_{a b}`.

## Implementation notes

We define `leviCivitaSymbol f` as the determinant of the rows of the identity matrix selected by
`f`, rather than by cases on whether `f` is bijective. The symbol is then computable, so that its
values can be checked by `decide`, and its properties follow from those of the determinant.

## References

* {url}`https://en.wikipedia.org/wiki/Levi-Civita_symbol`

## Tags

Levi-Civita symbol, permutation symbol, alternating symbol
-/

@[expose] public section

open Equiv Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The **Levi-Civita symbol** of a map `f : ι → ι` on a finite type: the sign of `f` if `f` is
bijective (`leviCivitaSymbol_perm`), and `0` otherwise (`leviCivitaSymbol_eq_zero_iff`).

It is defined as the determinant of the matrix whose `i`-th row is the row `f i` of the identity
matrix. For `ι = Fin n` and `f = ![i₁, ..., iₙ]` it is $`\varepsilon_{i_1 \dots i_n}`. -/
@[wikidata Q623761]
def leviCivitaSymbol (f : ι → ι) : ℤ :=
  ((1 : Matrix ι ι ℤ).submatrix f id).det

/-- The Levi-Civita symbol of a permutation is its sign. -/
@[simp]
theorem leviCivitaSymbol_perm (σ : Perm ι) : leviCivitaSymbol σ = Perm.sign σ := by
  simp [leviCivitaSymbol, det_permute]

/-- The Levi-Civita symbol is normalized by $`\varepsilon_{\mathrm{id}} = 1`. -/
@[simp]
theorem leviCivitaSymbol_id : leviCivitaSymbol (id : ι → ι) = 1 := by
  simp [leviCivitaSymbol]

/-- The Levi-Civita symbol vanishes if an index is repeated. -/
theorem leviCivitaSymbol_eq_zero_of_eq {f : ι → ι} {i j : ι} (hij : i ≠ j) (h : f i = f j) :
    leviCivitaSymbol f = 0 :=
  det_zero_of_row_eq hij (congrArg (1 : Matrix ι ι ℤ) h)

/-- The Levi-Civita symbol of `f` vanishes if and only if `f` is not injective, that is, if and only
if an index is repeated. -/
theorem leviCivitaSymbol_eq_zero_iff {f : ι → ι} : leviCivitaSymbol f = 0 ↔ ¬f.Injective := by
  refine ⟨fun h hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ : ∃ σ : Perm ι, ⇑σ = f :=
      ⟨.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl⟩
    simp at h
  · obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hf
    exact leviCivitaSymbol_eq_zero_of_eq hij h

/-- Permuting the indices of the Levi-Civita symbol multiplies it by the sign of the
permutation. -/
theorem leviCivitaSymbol_comp_perm (f : ι → ι) (σ : Perm ι) :
    leviCivitaSymbol (f ∘ σ) = Perm.sign σ * leviCivitaSymbol f := by
  simpa [leviCivitaSymbol] using det_permute σ ((1 : Matrix ι ι ℤ).submatrix f id)

/-- The Levi-Civita symbol is antisymmetric: exchanging two indices changes its sign. -/
theorem leviCivitaSymbol_comp_swap (f : ι → ι) {i j : ι} (hij : i ≠ j) :
    leviCivitaSymbol (f ∘ swap i j) = -leviCivitaSymbol f := by
  simp [leviCivitaSymbol_comp_perm, Perm.sign_swap hij]

/-- The Levi-Civita symbol of `f`, cast to a commutative ring `R`, is the determinant of the matrix
whose rows are the standard basis vectors $`e_{f(i)}`. -/
theorem Int.cast_leviCivitaSymbol {R : Type*} [CommRing R] (f : ι → ι) :
    (leviCivitaSymbol f : R) = ((1 : Matrix ι ι R).submatrix f id).det := by
  rw [leviCivitaSymbol, Int.cast_det, ← submatrix_map, Matrix.map_one _ Int.cast_zero Int.cast_one]

/-- The product of two Levi-Civita symbols is the determinant of the matrix of Kronecker deltas
$`\delta_{f(a) g(b)}`. -/
theorem leviCivitaSymbol_mul_leviCivitaSymbol (f g : ι → ι) :
    leviCivitaSymbol f * leviCivitaSymbol g = ((1 : Matrix ι ι ℤ).submatrix f g).det := by
  rw [leviCivitaSymbol, leviCivitaSymbol, ← det_transpose ((1 : Matrix ι ι ℤ).submatrix g id),
    ← det_mul, transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul]
