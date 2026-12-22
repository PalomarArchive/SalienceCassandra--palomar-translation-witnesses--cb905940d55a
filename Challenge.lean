module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Int.Defs

/-!
# How many binary observations certify a period of the union of two subgroups?

A test at p compares the membership of p and p+s in the union.
All tests concern one common translation s and the fixed reference pattern.
-/

@[expose] public section
namespace TwoSubgroup
variable {G : Type*} [AddCommGroup G] (H K : AddSubgroup G)

def hit (p : G) : Prop := p ∈ H ∨ p ∈ K
def agrees (p s : G) : Prop := hit H K (p+s) ↔ hit H K p
def period (s : G) : Prop := ∀ p, agrees H K p s
def common (s : G) : Prop := s ∈ H ∧ s ∈ K
def side (x : G) : Prop := x ∈ H ∧ x ∉ K

/-- Three cosets of the intersection within H, witnessed by 0, x, y. -/
def three (H K : AddSubgroup G) : Prop :=
  ∃ x y, side H K x ∧ side H K y ∧ x-y ∉ K

/-- Four cosets of the intersection within H, witnessed by 0, x, y, z. -/
def four (H K : AddSubgroup G) : Prop :=
  ∃ x y z, side H K x ∧ side H K y ∧ side H K z ∧ x-y ∉ K ∧ x-z ∉ K ∧ y-z ∉ K

/-- The whole group is the sum of the two subgroups. -/
def full (H K : AddSubgroup G) : Prop := ∀ p : G, ∃ h ∈ H, ∃ k ∈ K, p = h+k

variable {H K : AddSubgroup G} {x y : G}

/-- The three reference hits at 0, x and y recognize exactly all periods. -/
theorem three_tests (hx : side H K x) (hy : side K H y) (s : G) :
    (hit H K s ∧ hit H K (x+s) ∧ hit H K (y+s) ↔ common H K s) ∧
    (period H K s ↔ common H K s) := by
  sorry

/-- Precisely when does every two-test design admit a false match? -/
theorem sharp_three (hx : side H K x) (hy : side K H y) :
    (∀ p q, ∃ s, ¬common H K s ∧ agrees H K p s ∧ agrees H K q s) ↔
    three H K ∧ three K H ∧ (four H K ∨ four K H ∨ ¬full H K) := by
  sorry

/-- The only one-test case is a full grid with two cosets on each side. -/
theorem one_test (hx : side H K x) (hy : side K H y) :
    (∃ p, ∀ s, agrees H K p s → common H K s) ↔
    ¬three H K ∧ ¬three K H ∧ full H K := by
  sorry

end TwoSubgroup

/-!
# Certifying a translated pattern by three membership tests
The hypotheses are algebraic conditions on the pattern and its subpatterns.
-/

namespace GuardedPattern
variable {G : Type*} [AddCommGroup G]

def agrees (S : Set G) (p s : G) := p+s ∈ S ↔ p ∈ S

/-- The first guard forces any surviving shift into H. The other guards
separate y from the remaining points outside K modulo H. -/
def guards (S : Set G) (P H K : AddSubgroup G) (x y : G) : Prop :=
  x ∈ H ∧ y ∈ K ∧ (H : Set G) ⊆ S ∧ (K : Set G) ⊆ S ∧
  (∀ s, s ∈ P ↔ s ∈ H ∧ s ∈ K) ∧
  (∀ s ∈ P, ∀ p, agrees S p s) ∧
  (∃ A : AddSubgroup G, x ∉ A ∧ ∀ p ∈ S, p ∉ H → p ∈ A) ∧
  (∀ p ∈ S, p ∉ K → ∃ B : AddSubgroup G, H ≤ B ∧ p ∈ B ∧ y ∉ B)

/-- A patch containing p admits translation by a. All hits outside the
patch lie in a subgroup that excludes a. The first two shifts are off P. -/
def patches (S : Set G) (P : AddSubgroup G) : Prop :=
  ∀ p ∈ S, ∃ (T : Set G) (L : AddSubgroup G) (a : G),
    p ∈ T ∧ T ⊆ S ∧ (∀ u, agrees T u a) ∧
    (∀ u ∈ S, u ∉ T → u ∈ L) ∧ a ∉ L ∧ a ∉ P ∧ a+a ∉ P

/-- Hits are closed under negation and doubling. At each miss at least
one symmetric pair of off-period displacements also gives two misses. -/
def supported (S : Set G) (P : AddSubgroup G) : Prop :=
  (∀ p, p ∉ S → ∃ a, a ∉ P ∧ p+a ∉ S ∧ p-a ∉ S) ∧
  (∀ p ∈ S, -p ∈ S ∧ p+p ∈ S)

/-- Integer index lift of the 360-site spiral crossing pattern. -/
def crossing : Set ℤ := {n | 20 ∣ n ∨ 24 ∣ n ∨ 36 ∣ n ∨ 45 ∣ n}

variable {S : Set G} {P H K : AddSubgroup G} {x y p q : G}

theorem alignment (h : guards S P H K x y) (s : G) :
    (s ∈ S ∧ x+s ∈ S ∧ y+s ∈ S ↔ s ∈ P) ∧
    ((∀ p, agrees S p s) ↔ s ∈ P) := by
  sorry

theorem minimal (h : guards S P H K x y) (u : patches S P) (v : supported S P) (p q : G) :
    ∃ s, s ∉ P ∧ agrees S p s ∧ agrees S q s := by
  sorry

theorem crossing_model :
    (∀ s : ℤ, (s ∈ crossing ∧ 45+s ∈ crossing ∧ 24+s ∈ crossing ↔ 360 ∣ s) ∧
      ((∀ p, agrees crossing p s) ↔ 360 ∣ s)) ∧
    (∀ p q : ℤ, ∃ s : ℤ, ¬360 ∣ s ∧ agrees crossing p s ∧ agrees crossing q s) := by
  sorry

end GuardedPattern
