import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open Function
open scoped BigOperators

universe u

variable {G : Type u} [Group G]

/- The word carrier and dihedral action below follow the fixed TrureTuring
   definitions used in IdentityProductBracelets.card_orbits. -/
/-- Length-`n` words with ordered product one. -/
abbrev BraceletTargetWord (G : Type u) [Group G] (n : ℕ) :=
  { l : List G // l.length = n ∧ l.prod = 1 }

private def braceletRevInv (l : List G) : List G := (l.map Inv.inv).reverse

@[simp] private theorem braceletLengthRevInv (l : List G) : (braceletRevInv l).length = l.length := by
  simp [braceletRevInv]

@[simp] private theorem braceletProdRevInv (l : List G) : (braceletRevInv l).prod = l.prod⁻¹ :=
  (List.prod_inv_reverse l).symm

@[simp] private theorem braceletRevInvRevInv (l : List G) : braceletRevInv (braceletRevInv l) = l := by
  simp [braceletRevInv, List.map_reverse]

private theorem braceletRevInvRotate (l : List G) (k : ℕ) :
    braceletRevInv (l.rotate k) = (braceletRevInv l).rotate (l.length - k % l.length) := by
  simp [braceletRevInv, List.map_rotate, List.reverse_rotate]

private theorem braceletProdRotateEqOne (l : List G) (h : l.prod = 1) (k : ℕ) :
    (l.rotate k).prod = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  have aux : (l.take (k % l.length)).prod * (l.drop (k % l.length)).prod = 1 := by
    rw [← List.prod_append, List.take_append_drop, h]
  rw [eq_inv_of_mul_eq_one_left aux, mul_inv_cancel]

private def braceletRotate {n : ℕ} (k : ℕ) (w : BraceletTargetWord G n) : BraceletTargetWord G n :=
  ⟨w.val.rotate k, by simp [w.property.1], braceletProdRotateEqOne w.val w.property.2 k⟩

private def braceletReflect {n : ℕ} (w : BraceletTargetWord G n) : BraceletTargetWord G n :=
  ⟨braceletRevInv w.val, by simp [w.property.1], by simp [w.property.2]⟩

@[simp] private theorem braceletRotateZero {n : ℕ} (w : BraceletTargetWord G n) : braceletRotate 0 w = w := by
  apply Subtype.ext
  exact List.rotate_zero _

@[simp] private theorem braceletReflectReflect {n : ℕ} (w : BraceletTargetWord G n) :
    braceletReflect (braceletReflect w) = w := Subtype.ext (braceletRevInvRevInv _)

private theorem braceletRotateRotate {n : ℕ} (a b : ℕ) (w : BraceletTargetWord G n) :
    braceletRotate a (braceletRotate b w) = braceletRotate (b + a) w := Subtype.ext (List.rotate_rotate ..)

private theorem braceletRotateMod {n : ℕ} (a : ℕ) (w : BraceletTargetWord G n) :
    braceletRotate (a % n) w = braceletRotate a w := by
  apply Subtype.ext
  simpa only [braceletRotate, w.property.1] using List.rotate_mod w.val a

private theorem braceletReflectRotate {n : ℕ} [NeZero n] (a : ZMod n) (w : BraceletTargetWord G n) :
    braceletReflect (braceletRotate a.val w) = braceletRotate (-a).val (braceletReflect w) := by
  apply Subtype.ext
  change braceletRevInv (w.val.rotate a.val) = (braceletRevInv w.val).rotate (-a).val
  rw [braceletRevInvRotate, w.property.1, Nat.mod_eq_of_lt (ZMod.val_lt a)]
  by_cases ha : a = 0
  · subst a
    have hlen : (braceletRevInv w.val).length = n := (braceletLengthRevInv _).trans w.property.1
    simpa only [neg_zero, ZMod.val_zero, Nat.sub_zero, List.rotate_zero, hlen] using
      List.rotate_length (braceletRevInv w.val)
  · let : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero]

private theorem braceletRotateZmodAdd {n : ℕ} [NeZero n] (a b : ZMod n) (w : BraceletTargetWord G n) :
    braceletRotate a.val (braceletRotate b.val w) = braceletRotate (a + b).val w := by
  rw [braceletRotateRotate, ZMod.val_add, braceletRotateMod, Nat.add_comm]

/-- Rotations and reverse-and-invert reflections on identity-product words. -/
instance {n : ℕ} [NeZero n] : MulAction (DihedralGroup n) (BraceletTargetWord G n) where
  smul g w := match g with
    | .r k => braceletRotate k.val w
    | .sr k => braceletRotate (-k).val (braceletReflect w)
  one_smul w := by
    change braceletRotate (0 : ZMod n).val w = w
    simp
  mul_smul g h w := by
    cases g <;> cases h <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    · exact (braceletRotateZmodAdd ..).symm
    · change braceletRotate (-( _ - _ : ZMod n)).val (braceletReflect w) =
        braceletRotate _ (braceletRotate _ (braceletReflect w))
      rw [braceletRotateZmodAdd]
      congr 2
      abel
    · change braceletRotate (-( _ + _ : ZMod n)).val (braceletReflect w) =
        braceletRotate _ (braceletReflect (braceletRotate _ w))
      rw [braceletReflectRotate, braceletRotateZmodAdd]
      congr 2
      abel
    · change braceletRotate (_ - _ : ZMod n).val w =
        braceletRotate _ (braceletReflect (braceletRotate _ (braceletReflect w)))
      rw [braceletReflectRotate, braceletReflectReflect, braceletRotateZmodAdd]
      congr 2
      abel

abbrev BraceletTargetTorsion (G : Type u) [Group G] (e : ℕ) := { g : G // g ^ e = 1 }

/-- The reflection contribution to Burnside's numerator, evaluated by parity. -/
noncomputable def braceletReflectionContribution (G : Type u) [Group G] (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    (n / 2) * (Nat.card G ^ (n / 2) + Nat.card (BraceletTargetTorsion G 2) * Nat.card G ^ (n / 2 - 1))
  else
    n * Nat.card G ^ ((n - 1) / 2)

/-- The exact orbit count asked for by Grinberg and Mao in Section 11. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (n : ℕ) [NeZero n],
    (2 * n) * Nat.card
      (Quotient (MulAction.orbitRel (DihedralGroup n) (BraceletTargetWord G n))) =
      (∑ d ∈ n.divisors, d.totient *
        (Nat.card (BraceletTargetTorsion G d) * Nat.card G ^ (n / d - 1))) +
        braceletReflectionContribution G n
