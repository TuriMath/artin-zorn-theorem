import Mathlib
import Theorems.ArtinZorn.A
import Theorems.ArtinZorn.Lib.Artin
import Theorems.ArtinZorn.Lib.Jacobi

/-!
# Artin–Zorn theorem: proof of statement A

Route: (1) Artin's theorem (two-generated subrings of an alternative ring are associative; see
`Lib/Artin.lean`) plus the little Wedderburn theorem show any two elements commute;
(2) a commutative alternative ring has 3-torsion associators, and in characteristic 3 the square
of an associator vanishes (`Lib/Jacobi.lean`); with no zero divisors this makes the ring
associative; (3) a finite associative domain is a field.
-/

universe u

namespace TuriMath.ArtinZorn

section Basic
variable {R : Type u} [NonAssocRing R]

lemma nzd_left (hdiv : A.IsDivision R) {a b : R} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  obtain ⟨⟨x, _, hu⟩, _⟩ := hdiv a ha 0
  exact (hu b h).trans (hu 0 (mul_zero a)).symm

lemma nzd_right (hdiv : A.IsDivision R) {a b : R} (ha : a ≠ 0) (h : b * a = 0) : b = 0 := by
  obtain ⟨_, ⟨x, _, hu⟩⟩ := hdiv a ha 0
  exact (hu b h).trans (hu 0 (zero_mul a)).symm

lemma nzd (hdiv : A.IsDivision R) {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (nzd_left hdiv ha h)

end Basic

section Comm
variable {R : Type u} [NonAssocRing R] [Finite R] [IsAlternative R]

/-- Any two elements of a finite alternative division ring commute. -/
lemma mul_comm_of_alt (hdiv : A.IsDivision R) [Nontrivial R] (x y : R) : x * y = y * x := by
  by_cases hx : x = 0
  · simp [hx]
  let S : NonUnitalSubring R := NonUnitalSubring.closure ({x, y} : Set R)
  have hxS : x ∈ S := NonUnitalSubring.subset_closure (Or.inl rfl)
  have hyS : y ∈ S := NonUnitalSubring.subset_closure (Or.inr rfl)
  have hassoc : ∀ a b c : S, ((a * b) * c : S) = a * (b * c) := fun a b c =>
    Subtype.ext (IsAlternative.artin_two_generated_assoc (α := R) x y a.2 b.2 c.2)
  -- the identity lies in `S`
  have h1 : (1 : R) ∈ S := by
    let f : S → S := fun s => ⟨x * s, S.mul_mem hxS s.2⟩
    have hf : Function.Injective f := by
      intro s t hst
      have : x * ((s : R) - t) = 0 := by
        rw [mul_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hst)
      exact Subtype.ext (sub_eq_zero.mp (nzd_left hdiv hx this))
    obtain ⟨e, he⟩ := Finite.injective_iff_surjective.mp hf ⟨x, hxS⟩
    have hxe : x * (e : R) = x := congrArg Subtype.val he
    have : x * ((e : R) - 1) = 0 := by rw [mul_sub, hxe, mul_one, sub_self]
    have : (e : R) = 1 := sub_eq_zero.mp (nzd_left hdiv hx this)
    exact this ▸ e.2
  letI : Ring S :=
    { (inferInstance : NonUnitalNonAssocRing S) with
      one := ⟨1, h1⟩
      mul_assoc := hassoc
      one_mul := fun a => Subtype.ext (one_mul (a : R))
      mul_one := fun a => Subtype.ext (mul_one (a : R))
      natCast := fun n => n • (⟨1, h1⟩ : S)
      natCast_zero := zero_nsmul _
      natCast_succ := fun n => succ_nsmul _ _
      intCast := fun n => n • (⟨1, h1⟩ : S)
      intCast_ofNat := fun n => natCast_zsmul _ _
      intCast_negSucc := fun n => negSucc_zsmul _ _ }
  haveI : Nontrivial S := ⟨⟨⟨1, h1⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  haveI : NoZeroDivisors S := ⟨fun {a b} hab => by
    rcases nzd hdiv (congrArg Subtype.val hab) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)⟩
  haveI : IsDomain S := NoZeroDivisors.to_isDomain S
  have := (Finite.isDomain_to_isField S).mul_comm ⟨x, hxS⟩ ⟨y, hyS⟩
  exact congrArg Subtype.val this

end Comm

section Assoc
variable {R : Type u} [NonAssocRing R] [IsAlternative R]

lemma assoc_of_comm (hdiv : A.IsDivision R) (comm : ∀ a b : R, a * b = b * a) (a b c : R) :
    (a * b) * c = a * (b * c) := by
  have E : ∀ a b c : R, (b * c) * a + (c * a) * b = (a * b) * c + (a * b) * c := by
    intro a b c
    have h := IsAlternative.left_alt_linearized a b c
    rw [comm a (b * c), comm b (a * c), comm a c, comm b a] at h
    exact h
  have h3 : ∀ r : R, (3 : ℕ) • r = 0 ∨ (3 : R) ≠ 0 := by
    intro r
    by_cases h : (3 : R) = 0
    · left; rw [nsmul_eq_mul]; simp [h]
    · right; exact h
  have hd : (a * b) * c - a * (b * c) = 0 := by
    by_cases h : (3 : R) = 0
    · have h3' : ∀ r : R, (3 : ℕ) • r = 0 := fun r => by rw [nsmul_eq_mul]; simp [h]
      letI : Module (ZMod 3) R := AddCommGroup.zmodModule h3'
      have hJ : ∀ a b c : R, (a * b) * c + (b * c) * a + (c * a) * b = 0 := by
        intro a b c
        have := E a b c
        calc (a * b) * c + (b * c) * a + (c * a) * b
            = (a * b) * c + ((b * c) * a + (c * a) * b) := by abel
          _ = (3 : ℕ) • ((a * b) * c) := by rw [this]; abel
          _ = 0 := h3' _
      have hsq := assoc_sq_zero comm hJ a b c
      exact (nzd hdiv hsq).elim id id
    · have e1 := E a b c
      have e2 := E b c a
      have : (3 : ℕ) • ((a * b) * c - a * (b * c)) = 0 := by
        rw [comm a (b * c)]
        calc (3 : ℕ) • ((a * b) * c - (b * c) * a)
            = ((a * b) * c + (a * b) * c) + (a * b) * c
              - (((b * c) * a + (b * c) * a) + (b * c) * a) := by abel
          _ = 0 := by
            rw [← e1, ← e2]; abel
      rw [nsmul_eq_mul] at this
      have h' : ((3 : ℕ) : R) ≠ 0 := by simpa using h
      exact (nzd hdiv this).resolve_left h'
  exact sub_eq_zero.mp hd

end Assoc

/-- **Artin–Zorn theorem**: any finite alternative division ring is a finite field. -/
theorem main : A.Statement.{u} := by
  intro R inst _ _ halt hdiv
  haveI : IsAlternative R := ⟨fun a b => (halt a b).1, fun a b => (halt a b).2⟩
  have hcomm := mul_comm_of_alt hdiv (R := R)
  have hass := assoc_of_comm hdiv hcomm
  let C : CommRing R := { inst with mul_assoc := hass, mul_comm := hcomm }
  haveI : NoZeroDivisors R := ⟨fun {a b} hab => nzd hdiv hab⟩
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  exact ⟨(Finite.isDomain_to_isField R).toField, rfl⟩

end TuriMath.ArtinZorn
