import Mathlib

/-!
# Artin–Zorn theorem — statement A (Noether)

Source (Wikipedia, "Artin–Zorn theorem"; Zorn 1930, credited to Artin):
> any finite alternative division ring is necessarily a finite field.
-/

universe u

namespace TuriMath.ArtinZorn.A

/-- A (not necessarily associative) ring `R` is *alternative*: `x(xy) = (xx)y` and
`(yx)x = y(xx)` for all `x y` (Wikipedia, "Alternative algebra"). -/
def IsAlternative (R : Type u) [Mul R] : Prop :=
  ∀ x y : R, x * (x * y) = (x * x) * y ∧ (y * x) * x = y * (x * x)

/-- Division in a (not necessarily associative) ring: for every `a ≠ 0` and every `b`,
each of `a * x = b` and `y * a = b` has exactly one solution. -/
def IsDivision (R : Type u) [Zero R] [Mul R] : Prop :=
  ∀ a : R, a ≠ 0 → ∀ b : R, (∃! x : R, a * x = b) ∧ (∃! y : R, y * a = b)

/-- **Artin–Zorn theorem.** Mapping from the source to the Lean:
* "ring" (multiplication not assumed associative) ↦ `[inst : NonAssocRing R]`: abelian additive
  group, two-sided distributivity, multiplicative identity `1`; no associativity, no commutativity.
* "division ring" includes `1 ≠ 0` ↦ `[Nontrivial R]` (equivalent to `(1 : R) ≠ 0` here).
* "finite" ↦ `[Finite R]` (the underlying set is finite).
* "alternative" ↦ `IsAlternative R`: `x(xy) = (xx)y` and `(yx)x = y(xx)` for all `x, y`.
* "division" ↦ `IsDivision R`: for `a ≠ 0`, `a x = b` and `y a = b` each have a unique solution.
* "is necessarily a finite field" ↦ there is a Mathlib `Field` structure on `R` whose underlying
  ring structure (`+`, `*`, `0`, `1`, `-`, casts, scalar actions) is exactly `inst`; in particular
  the given multiplication is associative and commutative. Finiteness is the hypothesis `[Finite R]`.
* "any" ↦ universally quantified over every type `R : Type u` and every such structure. -/
def Statement : Prop :=
  ∀ (R : Type u) [inst : NonAssocRing R] [Nontrivial R] [Finite R],
    IsAlternative R → IsDivision R →
      ∃ F : Field R, @Ring.toNonAssocRing R (@CommRing.toRing R (@Field.toCommRing R F)) = inst

/-! ## Sanity section: all hypotheses can hold at once (here for `ZMod 2`, a finite field). -/

lemma isAlternative_of_ring (R : Type u) [Ring R] : IsAlternative R :=
  fun x y => ⟨(mul_assoc x x y).symm, mul_assoc y x x⟩

lemma isDivision_of_divisionRing (R : Type u) [DivisionRing R] : IsDivision R := by
  intro a ha b
  refine ⟨⟨a⁻¹ * b, ?_, ?_⟩, ⟨b * a⁻¹, ?_, ?_⟩⟩
  · simp [← mul_assoc, mul_inv_cancel₀ ha]
  · intro x hx; subst hx; simp [← mul_assoc, inv_mul_cancel₀ ha]
  · simp [mul_assoc, inv_mul_cancel₀ ha]
  · intro y hy; subst hy; simp [mul_assoc, mul_inv_cancel₀ ha]

example : Nontrivial (ZMod 2) ∧ Finite (ZMod 2) ∧ IsAlternative (ZMod 2) ∧ IsDivision (ZMod 2) :=
  ⟨inferInstance, inferInstance, isAlternative_of_ring _, isDivision_of_divisionRing _⟩

/-- The conclusion is attainable: for `ZMod 2` the field structure is the given ring structure. -/
example : ∃ F : Field (ZMod 2),
    @Ring.toNonAssocRing _ (@CommRing.toRing _ (@Field.toCommRing _ F)) =
      (inferInstance : NonAssocRing (ZMod 2)) :=
  ⟨inferInstance, rfl⟩

end TuriMath.ArtinZorn.A
