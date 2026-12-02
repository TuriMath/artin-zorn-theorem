import Mathlib

/-!
# Artin–Zorn theorem, statement B (Gauss, blind formalizer)

Source (Wikipedia, "Artin–Zorn theorem"):
> any finite alternative division ring is necessarily a finite field.

Phrasing choice: the ring axioms are written out one by one as hypotheses on a bare
additive commutative group with a multiplication and a one, so nothing about associativity
of multiplication is ever assumed by a typeclass.

Mapping, source → Lean:
* "ring" (not assumed associative)  → `R : Type` with `[AddCommGroup R] [Mul R] [One R]`,
  plus hypotheses `hl` (left distributivity), `hr` (right distributivity),
  `h1l`, `h1r` (1 is a two-sided identity) and `h10` (`1 ≠ 0`).
* "finite"                          → `[Finite R]`.
* "alternative": x(xy) = (xx)y      → `hal : ∀ x y, x * (x * y) = (x * x) * y`.
* "alternative": (yx)x = y(xx)      → `har : ∀ x y, (y * x) * x = y * (x * x)`.
* "division ring": for a ≠ 0, each of a x = b and y a = b has exactly one solution
                                    → `hdiv : ∀ a b, a ≠ 0 → (∃! x, a * x = b) ∧ (∃! y, y * a = b)`.
* "is necessarily a finite field"   → multiplication is associative (`∀ a b c, (a * b) * c = a * (b * c)`)
  and commutative (`∀ a b, a * b = b * a`); finiteness is already a hypothesis, and with the
  ring axioms and unique division this is exactly a finite field.
-/

namespace TuriMath.ArtinZorn.B

/-- Every finite alternative division ring (multiplication not assumed associative) has
associative and commutative multiplication, i.e. is a finite field. -/
def Statement : Prop :=
  ∀ (R : Type) [AddCommGroup R] [Mul R] [One R] [Finite R],
    -- ring axioms, written out (no associativity of `*`)
    (∀ a b c : R, a * (b + c) = a * b + a * c) →          -- hl
    (∀ a b c : R, (a + b) * c = a * c + b * c) →          -- hr
    (∀ a : R, 1 * a = a) →                                -- h1l
    (∀ a : R, a * 1 = a) →                                -- h1r
    ((1 : R) ≠ 0) →                                       -- h10
    -- alternative
    (∀ x y : R, x * (x * y) = (x * x) * y) →              -- hal
    (∀ x y : R, (y * x) * x = y * (x * x)) →              -- har
    -- division ring
    (∀ a b : R, a ≠ 0 → (∃! x : R, a * x = b) ∧ (∃! y : R, y * a = b)) →   -- hdiv
    -- conclusion: it is a (finite) field
    (∀ a b c : R, (a * b) * c = a * (b * c)) ∧ (∀ a b : R, a * b = b * a)

/-! ## Sanity section: the hypotheses can all hold at once

`ZMod 3` (the field with 3 elements) satisfies every hypothesis. -/

example : ∀ a b c : ZMod 3, a * (b + c) = a * b + a * c := fun a b c => by ring
example : ∀ a b c : ZMod 3, (a + b) * c = a * c + b * c := fun a b c => by ring
example : ∀ a : ZMod 3, 1 * a = a := fun a => by ring
example : ∀ a : ZMod 3, a * 1 = a := fun a => by ring
example : (1 : ZMod 3) ≠ 0 := by decide
example : ∀ x y : ZMod 3, x * (x * y) = (x * x) * y := fun x y => by ring
example : ∀ x y : ZMod 3, (y * x) * x = y * (x * x) := fun x y => by ring
example : ∀ a b : ZMod 3, a ≠ 0 → (∃! x : ZMod 3, a * x = b) ∧ (∃! y : ZMod 3, y * a = b) := by
  unfold ExistsUnique; decide

/-! ## Concrete checks

* In `ZMod 3`, take a = 2, b = 1: the unique x with 2x = 1 is x = 2, since 2·2 = 4 ≡ 1 mod 3.
* The division hypothesis really bites: in `ZMod 4`, a = 2 ≠ 0 and 2x = 1 has no solution
  (2x is always 0 or 2 mod 4), so `ZMod 4` is ruled out.
* The conclusion holds for `ZMod 5`, as it must for a finite field. -/

example : (2 : ZMod 3) * 2 = 1 := by decide
example : ∃! x : ZMod 3, (2 : ZMod 3) * x = 1 := ⟨2, by decide, fun y hy => by revert y; decide⟩
example : ¬ ∀ a b : ZMod 4, a ≠ 0 → (∃! x : ZMod 4, a * x = b) ∧ (∃! y : ZMod 4, y * a = b) := by
  unfold ExistsUnique; decide
example : (∀ a b c : ZMod 5, (a * b) * c = a * (b * c)) ∧ (∀ a b : ZMod 5, a * b = b * a) :=
  ⟨fun a b c => mul_assoc a b c, fun a b => mul_comm a b⟩

/-- All the hypotheses of `Statement` hold together for `ZMod 3`, in one go. -/
example : (∀ a b c : ZMod 3, a * (b + c) = a * b + a * c) ∧
    (∀ a b c : ZMod 3, (a + b) * c = a * c + b * c) ∧
    (∀ a : ZMod 3, 1 * a = a) ∧ (∀ a : ZMod 3, a * 1 = a) ∧ ((1 : ZMod 3) ≠ 0) ∧
    (∀ x y : ZMod 3, x * (x * y) = (x * x) * y) ∧ (∀ x y : ZMod 3, (y * x) * x = y * (x * x)) ∧
    (∀ a b : ZMod 3, a ≠ 0 → (∃! x : ZMod 3, a * x = b) ∧ (∃! y : ZMod 3, y * a = b)) :=
  ⟨fun _ _ _ => by ring, fun _ _ _ => by ring, fun _ => by ring, fun _ => by ring, by decide,
    fun _ _ => by ring, fun _ _ => by ring, by unfold ExistsUnique; decide⟩

end TuriMath.ArtinZorn.B
