module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra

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

variable {H K : AddSubgroup G} {p q s x y : G}

private theorem cancelL (hp : p ∈ H) (h : p+s ∈ H) : s ∈ H := by
  simpa using H.sub_mem h hp

private theorem cancelR (hs : s ∈ H) (h : p+s ∈ H) : p ∈ H := by
  simpa using H.sub_mem h hs

private theorem swap (p s : G) : agrees H K p s ↔ agrees K H p s := by
  simp only [agrees, hit, or_comm]

private theorem transfer (h : ¬common H K s) : ¬common K H s :=
  fun e => h e.symm

/-- The three reference hits at 0, x and y recognize exactly all periods. -/
theorem three_tests (hx : side H K x) (hy : side K H y) (s : G) :
    (hit H K s ∧ hit H K (x+s) ∧ hit H K (y+s) ↔ common H K s) ∧
    (period H K s ↔ common H K s) := by
  have a : hit H K s ∧ hit H K (x+s) ∧ hit H K (y+s) → common H K s := by
    rintro ⟨h | h, h₁, h₂⟩
    · exact ⟨h, cancelL hy.1 (h₂.resolve_left (fun z => hy.2 (cancelR h z)))⟩
    · exact ⟨cancelL hx.1 (h₁.resolve_right (fun z => hx.2 (cancelR h z))),h⟩
  have b : common H K s → period H K s := by
    rintro ⟨hs,ks⟩ p
    exact ⟨Or.imp (cancelR hs) (cancelR ks), Or.imp (fun h => H.add_mem h hs)
      (fun h => K.add_mem h ks)⟩
  have c : period H K s → hit H K s ∧ hit H K (x+s) ∧ hit H K (y+s) := by
    intro h
    exact ⟨by simpa using (h 0).mpr (.inl H.zero_mem),
      (h x).mpr (.inl hx.1), (h y).mpr (.inr hy.1)⟩
  exact ⟨⟨a,c ∘ b⟩,⟨a ∘ c,b⟩⟩

private theorem small (h : ¬three H K) (hx : side H K x) (hy : side H K y) : x-y ∈ K :=
  by_contra fun e => h ⟨x,y,hx,hy,e⟩

private theorem narrow (h : ¬four H K) (hx : side H K x) (hy : side H K y)
    (hd : x-y ∉ K) (hs : s ∈ H) (h₁ : x+s ∉ K) (h₂ : y+s ∉ K) : s ∈ K := by
  by_contra hn
  exact h ⟨x,y,-s,hx,hy,⟨H.neg_mem hs,fun e => hn (by simpa using K.neg_mem e)⟩,hd,
    by simpa using h₁, by simpa using h₂⟩

private theorem rescue (h : three H K) (x : G) :
    ∃ a, side H K a ∧ x+a ∉ K := by
  obtain ⟨a,b,ha,hb,hd⟩ := h
  by_cases e : x+a ∈ K
  · refine ⟨b,hb, fun f => hd ?_⟩
    simpa using K.sub_mem e f
  · exact ⟨a,ha,e⟩

private theorem misses (hp : ¬hit H K p) (hx : side H K x) (e : p+x ∉ K) :
    agrees H K p x :=
  iff_of_false (fun h => h.elim (fun f => hp (.inl (cancelR hx.1 f))) e) hp

private theorem onehit (h : three H K) (hp : p ∈ H) (q : G) :
    ∃ s, ¬common H K s ∧ agrees H K p s ∧ agrees H K q s := by
  by_cases e : q ∈ H
  · obtain ⟨a,_,ha,_⟩ := h
    exact ⟨a,fun z => ha.2 z.2,iff_of_true (.inl (H.add_mem hp ha.1)) (.inl hp),
      iff_of_true (.inl (H.add_mem e ha.1)) (.inl e)⟩
  by_cases f : q ∈ K
  · refine ⟨-(p+q),?_,iff_of_true (.inr ?_) (.inl hp),iff_of_true (.inl ?_) (.inr f)⟩
    · exact fun z => e (cancelL hp (by simpa using H.neg_mem z.1))
    · rw [show p + -(p+q) = -q by abel]; exact K.neg_mem f
    · rw [show q + -(p+q) = -p by abel]; exact H.neg_mem hp
  obtain ⟨a,ha,ea⟩ := rescue h q
  exact ⟨a,fun z => ha.2 z.2,iff_of_true (.inl (H.add_mem hp ha.1)) (.inl hp),
    misses (not_or.mpr ⟨e,f⟩) ha ea⟩

private theorem nofour (h : ∀ s, side H K s → p+s ∈ K ∨ q+s ∈ K) : ¬four H K := by
  rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
  have aux {a b r : G} (e : a-b ∉ K) (i : r+a ∈ K) (j : r+b ∈ K) : False :=
    e (by simpa using K.sub_mem i j)
  rcases h a ha with i|i
  · exact aux bc ((h b hb).resolve_left (aux ab i)) ((h c hc).resolve_left (aux ac i))
  · exact aux bc ((h b hb).resolve_right (aux ab i)) ((h c hc).resolve_right (aux ac i))

private theorem implyFull (hp : ¬hit H K p) (hq : ¬hit H K q)
    (h : ∀ s, ¬common H K s → agrees H K p s → ¬agrees H K q s)
    (ht : three H K) (f : ∀ s, side H K s → p+s ∈ K ∨ q+s ∈ K) : full H K := by
  obtain ⟨a,ha,ea⟩ := rescue ht q
  obtain ⟨b,hb,eb⟩ := rescue ht p
  have u := (f a ha).resolve_right ea
  have v := (f b hb).resolve_left eb
  intro s
  by_contra hs
  have aux {x r : G} (hr : side H K r) (ex : x+r ∈ K) (e : hit H K (x+s)) : False := by
    apply hs
    rcases e with w|w
    · exact ⟨x+s+r,H.add_mem w hr.1,-(x+r),K.neg_mem ex,by abel⟩
    · exact ⟨r,hr.1,(x+s)-(x+r),K.sub_mem w ex,by abel⟩
  exact h s (fun z => hs ⟨s,z.1,0,K.zero_mem,(add_zero s).symm⟩)
    (iff_of_false (aux ha u) hp) (iff_of_false (aux hb v) hq)

private theorem needThree (hx : side H K x) (hy : side K H y)
    (h : ∀ p q, ∃ s, ¬common H K s ∧ agrees H K p s ∧ agrees H K q s) :
    three H K := by
  by_contra ht
  obtain ⟨s,hs,hp,hq⟩ := h x (x+y)
  have miss : ¬hit H K (x+y) :=
    fun z => z.elim (fun e => hy.2 (cancelL hx.1 e)) (fun e => hx.2 (cancelR hy.1 e))
  have e : x+s ∉ K := by
    intro f
    apply miss
    apply hq.mp
    right
    rw [add_right_comm]
    exact K.add_mem f hy.1
  have f := (hp.mpr (.inl hx.1)).resolve_right e
  exact hs ⟨cancelL hx.1 f, by simpa using small ht (show side H K (x+s) from ⟨f,e⟩) hx⟩

private theorem pairMiss (hx : side H K x) (hy : side K H y) : ¬hit H K (x+y) :=
  fun z => z.elim (fun e => hy.2 (cancelL hx.1 e)) (fun e => hx.2 (cancelR hy.1 e))

private theorem shifted (hx : side H K x) (hy : side K H y)
    {a b : G} (ha : a ∈ H) (hb : b ∈ K) (h : agrees H K (x+y) (a+b)) :
    x+a ∉ K ∧ y+b ∉ H := by
  have e := mt h.mp (pairMiss hx hy)
  rw [show x+y+(a+b) = x+a+(y+b) by abel] at e
  exact ⟨fun v => e (.inr (K.add_mem v (K.add_mem hy.1 hb))),
    fun v => e (.inl (H.add_mem (H.add_mem hx.1 ha) v))⟩

/-- Precisely when does every two-test design admit a false match? -/
theorem sharp_three (hx : side H K x) (hy : side K H y) :
    (∀ p q, ∃ s, ¬common H K s ∧ agrees H K p s ∧ agrees H K q s) ↔
    three H K ∧ three K H ∧ (four H K ∨ four K H ∨ ¬full H K) := by
  constructor
  · intro h
    have r := needThree hx hy h
    have t : three K H := by
      apply needThree hy hx
      intro p q
      obtain ⟨s,hs,hp,hq⟩ := h p q
      exact ⟨s,transfer hs,(swap p s).mp hp,(swap q s).mp hq⟩
    refine ⟨r,t,?_⟩
    by_contra! e
    obtain ⟨i,j,hi,hj,ij⟩ := r
    obtain ⟨k,l,hk,hl,kl⟩ := t
    obtain ⟨s,hs,hp,hq⟩ := h (i+k) (j+l)
    obtain ⟨a,ha,b,hb,rfl⟩ := e.2.2 s
    have u := shifted hi hk ha hb hp
    have v := shifted hj hl ha hb hq
    exact hs ⟨H.add_mem ha (narrow e.2.1 hk hl kl hb u.2 v.2),
      K.add_mem (narrow e.1 hi hj ij ha u.1 v.1) hb⟩
  · rintro ⟨r,t,w⟩ p q
    have aux (a b : G) (ha : hit H K a) :
        ∃ s, ¬common H K s ∧ agrees H K a s ∧ agrees H K b s := by
      rcases ha with ha|ha
      · exact onehit r ha b
      obtain ⟨s,hs,hu,hv⟩ := onehit t ha b
      exact ⟨s,transfer hs,(swap a s).mpr hu,(swap b s).mpr hv⟩
    by_cases hp : hit H K p
    · exact aux p q hp
    by_cases hq : hit H K q
    · obtain ⟨s,hs,hu,hv⟩ := aux q p hq
      exact ⟨s,hs,hv,hu⟩
    by_contra! hn
    have f (s : G) (hs : side H K s) : p+s ∈ K ∨ q+s ∈ K := by
      by_contra! e
      exact hn s (fun z => hs.2 z.2) (misses hp hs e.1) (misses hq hs e.2)
    have g (s : G) (hs : side K H s) : p+s ∈ H ∨ q+s ∈ H := by
      by_contra! e
      have a : ¬hit K H p := fun u => hp u.symm
      have b : ¬hit K H q := fun u => hq u.symm
      exact hn s (fun z => hs.2 z.1) ((swap p s).mpr (misses a hs e.1))
        ((swap q s).mpr (misses b hs e.2))
    exact ((w.resolve_left (nofour f)).resolve_left (nofour g)) (implyFull hp hq hn r f)

private theorem noSingle (r : three H K) (p : G) (hp : ¬hit H K p) :
    ∃ s, ¬common H K s ∧ agrees H K p s := by
  obtain ⟨a,ha,ea⟩ := rescue r p
  exact ⟨a,fun e => ha.2 e.2,misses hp ha ea⟩

/-- The only one-test case is a full grid with two cosets on each side. -/
theorem one_test (hx : side H K x) (hy : side K H y) :
    (∃ p, ∀ s, agrees H K p s → common H K s) ↔
    ¬three H K ∧ ¬three K H ∧ full H K := by
  constructor
  · rintro ⟨p,f⟩
    have hp : ¬hit H K p := by
      rintro (u|v)
      · exact hx.2 (f x (iff_of_true (.inl (H.add_mem u hx.1)) (.inl u))).2
      · exact hy.2 (f y (iff_of_true (.inr (K.add_mem v hy.1)) (.inr v))).1
    refine ⟨?_,?_,?_⟩
    · intro ht
      obtain ⟨s,hs,hps⟩ := noSingle ht p hp
      exact hs (f s hps)
    · intro ht
      obtain ⟨s,hs,hps⟩ := noSingle ht p (fun u => hp u.symm)
      exact hs (f s ((swap p s).mpr hps)).symm
    · intro q
      by_cases hq : hit H K q
      · rcases hq with h|h
        · exact ⟨q,h,0,K.zero_mem,(add_zero q).symm⟩
        · exact ⟨0,H.zero_mem,q,h,(zero_add q).symm⟩
      have other (r : G) (hr : ¬hit H K r) : common H K (r-p) :=
        f (r-p) (iff_of_false (by simpa using hr) hp)
      have u := other q hq
      have v := other (x+y) (pairMiss hx hy)
      exact ⟨x+((q-p)-(x+y-p)),H.add_mem hx.1 (H.sub_mem u.1 v.1),y,hy.1,by abel⟩
  · rintro ⟨r,t,w⟩
    refine ⟨x+y,?_⟩
    intro s e
    obtain ⟨a,ha,b,hb,rfl⟩ := w s
    have u := shifted hx hy ha hb e
    have f : a ∈ K := by
      simpa using small r (show side H K (x+a) from ⟨H.add_mem hx.1 ha,u.1⟩) hx
    have g : b ∈ H := by
      simpa using small t (show side K H (y+b) from ⟨K.add_mem hy.1 hb,u.2⟩) hy
    exact ⟨H.add_mem ha g,K.add_mem f hb⟩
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
  obtain ⟨hx,hy,hs,ks,e,d,⟨A,ha,v⟩,z⟩ := h
  have goal : s ∈ S ∧ x+s ∈ S ∧ y+s ∈ S → s ∈ P := by
    rintro ⟨u,f,g⟩
    have j : s ∈ H := by
      by_contra hn
      have w : x+s ∉ H := fun t => hn (by simpa using H.sub_mem t hx)
      exact ha (by simpa using A.sub_mem (v _ f w) (v _ u hn))
    have k : y+s ∈ K := by
      by_contra hn
      obtain ⟨B,hb,b,yn⟩ := z _ g hn
      exact yn (by simpa using B.sub_mem b (hb j))
    exact (e s).mpr ⟨j,by simpa using K.sub_mem k hy⟩
  have c : (∀ p, agrees S p s) → s ∈ S ∧ x+s ∈ S ∧ y+s ∈ S :=
    fun t => ⟨by simpa using (t 0).mpr (hs H.zero_mem),
      (t x).mpr (hs hx),(t y).mpr (ks hy)⟩
  exact ⟨⟨goal,c ∘ d s⟩,⟨goal ∘ c,d s⟩⟩

private theorem mixed (h : patches S P) (hp : p ∈ S) (hq : q ∉ S) :
    ∃ s, s ∉ P ∧ agrees S p s ∧ agrees S q s := by
  obtain ⟨T,L,a,t,i,u,v,z,b,c⟩ := h p hp
  have pa := (u p).mpr t
  by_cases m : q+a ∈ S
  · have n : q+a ∉ T := fun e => hq (i ((u q).mp e))
    have n' : q+a+a ∉ T := fun e => n ((u _).mp e)
    refine ⟨a+a,c,iff_of_true ?_ hp,iff_of_false ?_ hq⟩
    · rw [← add_assoc]
      exact i ((u _).mpr pa)
    · rw [← add_assoc]
      exact fun e => z (by simpa using L.sub_mem (v _ e n') (v _ m n))
  exact ⟨a,b,iff_of_true (i pa) hp,iff_of_false m hq⟩

theorem minimal (h : guards S P H K x y) (u : patches S P) (v : supported S P) (p q : G) :
    ∃ s, s ∉ P ∧ agrees S p s ∧ agrees S q s := by
  obtain ⟨_,_,hs,_,_,d,_⟩ := h
  obtain ⟨w,n⟩ := v
  have z := hs H.zero_mem
  obtain ⟨T,_,a,t,i,o,_,_,b,_⟩ := u 0 z
  have ha : a ∈ S := by simpa using i ((o 0).mpr t)
  by_cases hp : p ∈ S
  · by_cases hq : q ∈ S
    · by_cases e : p+q ∈ P
      · by_cases f : p ∈ P
        · have g : q ∈ P := by simpa using P.sub_mem e f
          refine ⟨a,b,iff_of_true ?_ hp,iff_of_true ?_ hq⟩
          · rw [add_comm]; exact (d _ f _).mpr ha
          · rw [add_comm]; exact (d _ g _).mpr ha
        · exact ⟨p,f,iff_of_true (n p hp).2 hp,
            iff_of_true (by rw [add_comm]; simpa using (d _ e 0).mpr z) hq⟩
      · refine ⟨-(p+q),fun f => e (by simpa using P.neg_mem f),
          iff_of_true ?_ hp,iff_of_true ?_ hq⟩
        · rw [show p + -(p+q) = -q by abel]; exact (n q hq).1
        · rw [show q + -(p+q) = -p by abel]; exact (n p hp).1
    exact mixed u hp hq
  by_cases hq : q ∈ S
  · obtain ⟨s,r,f,g⟩ := mixed u hq hp
    exact ⟨s,r,g,f⟩
  by_cases e : p+q ∈ P
  · obtain ⟨r,hr,pr,mr⟩ := w p hp
    refine ⟨r,hr,iff_of_false pr hp,iff_of_false ?_ hq⟩
    intro hqr
    apply mr
    rw [show p-r = -(q+r) + (p+q) by abel]
    exact (d _ e _).mpr (n _ hqr).1
  refine ⟨-(p+q),fun f => e (by simpa using P.neg_mem f),
    iff_of_false ?_ hp,iff_of_false ?_ hq⟩
  · rw [show p + -(p+q) = -q by abel]
    exact fun f => hq (by simpa using (n _ f).1)
  · rw [show q + -(p+q) = -p by abel]
    exact fun f => hp (by simpa using (n _ f).1)

private def multiples (m : ℤ) : AddSubgroup ℤ where
  carrier := {n | m ∣ n}
  add_mem' := fun h k => Int.dvd_add h k
  zero_mem' := Int.dvd_zero m
  neg_mem' := fun h => Int.dvd_neg.mpr h

private theorem mem (m n : ℤ) : n ∈ multiples m ↔ m ∣ n := Iff.rfl

private theorem cross (n : ℤ) : n ∈ crossing ↔ 20 ∣ n ∨ 24 ∣ n ∨ 36 ∣ n ∨ 45 ∣ n := Iff.rfl

private theorem gate :
    guards crossing (multiples 360) (multiples 45) (multiples 24) 45 24 := by
  refine ⟨?_,?_,?_,?_,?_,?_,⟨multiples 4,?_,?_⟩,?_⟩
  · rw [mem]
  · rw [mem]
  · intro x h; change 45 ∣ x at h; rw [cross]; omega
  · intro x h; change 24 ∣ x at h; rw [cross]; omega
  · intro x; simp only [mem]; omega
  · intro s h p; rw [mem] at h; simp only [agrees,cross]; omega
  · rw [mem]; omega
  · intro p h hp; simp only [mem,cross] at *; omega
  · intro p h hp
    rw [cross] at h
    rw [mem] at hp
    by_cases e : 5 ∣ p
    · refine ⟨multiples 5,?_,?_,?_⟩
      · intro x u; simp only [mem] at *; omega
      · rw [mem]; omega
      · rw [mem]; omega
    · refine ⟨multiples 9,?_,?_,?_⟩
      · intro x u; simp only [mem] at *; omega
      · rw [mem]; omega
      · rw [mem]; omega

private theorem escape : patches crossing (multiples 360) := by
  intro p hp
  rw [cross] at hp
  by_cases e : 36 ∣ p ∨ 24 ∣ p
  · refine ⟨{n | 36 ∣ n ∨ 24 ∣ n},multiples 5,72,e,?_,?_,?_,?_,?_,?_⟩
    · intro x h; simp only [Set.mem_ofPred_eq,cross] at *; omega
    · intro x; simp only [agrees,Set.mem_ofPred_eq]; omega
    · intro x h u; simp only [mem,cross,Set.mem_ofPred_eq] at *; omega
    all_goals rw [mem]; omega
  by_cases f : 20 ∣ p
  · refine ⟨{n | 20 ∣ n},multiples 3,20,f,?_,?_,?_,?_,?_,?_⟩
    · intro x h; simp only [Set.mem_ofPred_eq,cross] at *; omega
    · intro x; simp only [agrees,Set.mem_ofPred_eq]; omega
    · intro x h u; simp only [mem,cross,Set.mem_ofPred_eq] at *; omega
    all_goals rw [mem]; omega
  · refine ⟨{n | 45 ∣ n},multiples 4,45,show 45 ∣ p by omega,?_,?_,?_,?_,?_,?_⟩
    · intro x h; simp only [Set.mem_ofPred_eq,cross] at *; omega
    · intro x; simp only [agrees,Set.mem_ofPred_eq]; omega
    · intro x h u; simp only [mem,cross,Set.mem_ofPred_eq] at *; omega
    all_goals rw [mem]; omega

private theorem symmetry : supported crossing (multiples 360) := by
  constructor
  · intro p hp
    rw [cross] at hp
    by_cases e : 12 ∣ p
    · refine ⟨90,?_,?_,?_⟩ <;> simp only [mem,cross] <;> omega
    · refine ⟨180,?_,?_,?_⟩ <;> simp only [mem,cross] <;> omega
  · intro p hp; simp only [cross] at *; omega

theorem crossing_model :
    (∀ s : ℤ, (s ∈ crossing ∧ 45+s ∈ crossing ∧ 24+s ∈ crossing ↔ 360 ∣ s) ∧
      ((∀ p, agrees crossing p s) ↔ 360 ∣ s)) ∧
    (∀ p q : ℤ, ∃ s : ℤ, ¬360 ∣ s ∧ agrees crossing p s ∧ agrees crossing q s) := by
  exact ⟨alignment gate, minimal gate escape symmetry⟩
end GuardedPattern
