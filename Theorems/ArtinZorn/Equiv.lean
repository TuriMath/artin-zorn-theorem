import Mathlib
import Theorems.ArtinZorn.A
import Theorems.ArtinZorn.B

namespace TuriMath.ArtinZorn

/-- Build a non-associative ring from the bare data and axioms used in `B`. -/
def mkNonAssocRing (R : Type) [AddCommGroup R] [Mul R] [One R]
    (hl : ∀ a b c : R, a * (b + c) = a * b + a * c)
    (hr : ∀ a b c : R, (a + b) * c = a * c + b * c)
    (h1l : ∀ a : R, 1 * a = a) (h1r : ∀ a : R, a * 1 = a) : NonAssocRing R :=
  { (inferInstance : AddCommGroup R), (inferInstance : Mul R), (inferInstance : One R) with
    left_distrib := hl
    right_distrib := hr
    zero_mul := fun a => by
      have := hr 0 0 a
      simpa using this
    mul_zero := fun a => by
      have := hl a 0 0
      simpa using this
    one_mul := h1l
    mul_one := h1r
    natCast := fun n => n • (1 : R)
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ _
    intCast := fun n => n • (1 : R)
    intCast_ofNat := fun n => natCast_zsmul _ _
    intCast_negSucc := fun n => negSucc_zsmul _ _ }

theorem equiv : A.Statement.{0} ↔ B.Statement := by
  constructor
  · intro hA R _ _ _ _ hl hr h1l h1r h10 hal har hdiv
    letI inst : NonAssocRing R := mkNonAssocRing R hl hr h1l h1r
    haveI : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
    obtain ⟨F, hF⟩ := hA R (fun x y => ⟨hal x y, har x y⟩) (fun a ha b => hdiv a b ha)
    have hm : ∀ a b : R, @HMul.hMul R R R (@instHMul R (@Distrib.toMul R (@NonUnitalNonAssocSemiring.toDistrib R (@Field.toSemifield R F |>.toCommSemiring |>.toNonUnitalCommSemiring |>.toNonUnitalSemiring |>.toNonUnitalNonAssocSemiring)))) a b = a * b := by
      intro a b
      have := congrArg (fun i : NonAssocRing R => @HMul.hMul R R R (@instHMul R i.toMul)) hF
      exact congrFun (congrFun this a) b
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · rw [← hm, ← hm, ← hm, ← hm]
      exact @mul_assoc R _ a b c
    · rw [← hm, ← hm]
      exact @mul_comm R _ a b
  · intro hB R inst _ _ hal hdiv
    obtain ⟨hass, hcomm⟩ := hB R inst.left_distrib inst.right_distrib inst.one_mul inst.mul_one
      (one_ne_zero) (fun x y => hal x y |>.1) (fun x y => hal x y |>.2)
      (fun a b ha => hdiv a ha b)
    let C : CommRing R := { inst with mul_assoc := hass, mul_comm := hcomm }
    haveI : Nontrivial R := ‹Nontrivial R›
    haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
      by_contra hne
      push_neg at hne
      obtain ⟨ha, hb⟩ := hne
      obtain ⟨⟨x, hx, hu⟩, _⟩ := hdiv a ha 0
      have h1 : b = x := hu b hab
      have h2 : (0 : R) = x := hu 0 (by simpa using C.mul_zero a)
      exact hb (h1.trans h2.symm)⟩
    haveI : IsDomain R := NoZeroDivisors.to_isDomain R
    exact ⟨(Finite.isDomain_to_isField R).toField, rfl⟩

end TuriMath.ArtinZorn
