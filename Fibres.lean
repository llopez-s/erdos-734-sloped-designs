import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Card

/-!
For the note on sloped quadratic families, Section 3.
We verify the regular-fibre assertion for both matrix families over any field.
The analytic estimates and the remaining parts of the note are on paper.
-/

namespace Sloped

variable {K : Type*} [Field K]

structure Mat (K : Type*) where
  a : K
  b : K
  c : K
  d : K

def mul (X Y : Mat K) : Mat K :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d, X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def adj (X : Mat K) : Mat K := ⟨X.d,-X.b,-X.c,X.a⟩

def det (X : Mat K) : K := X.a*X.d - X.b*X.c

theorem undo (H X : Mat K) (h : det X = 1) :
    mul (mul H X) (adj X) = H := by
  rcases H with ⟨u,v,w,z⟩
  rcases X with ⟨a,b,c,d⟩
  simp only [det] at h
  simp only [mul, adj, Mat.mk.injEq]
  exact ⟨by linear_combination u*h, by linear_combination v*h,
         by linear_combination w*h, by linear_combination z*h⟩

theorem twoRoots (A B C : K) (h : A ≠ 0)
    (x y z : K) (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0)
    (hz : A*z^2+B*z+C=0) : x=y ∨ x=z ∨ y=z := by
  by_cases ex : x = y
  · exact Or.inl ex
  by_cases ez : x = z
  · exact Or.inr (Or.inl ez)
  have f : ∀ t, t ≠ x → A*t^2+B*t+C=0 → A*(t+x)+B=0 := by
    intro t hne ht
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ht - hx
  right
  right
  apply mul_left_cancel₀ h
  linear_combination f y (Ne.symm ex) hy - f z (Ne.symm ez) hz

abbrev Triple (K : Type*) := K × K × K

def pair (g : K → Mat K) (a b : K) := mul (g a) (adj (g b))

def three (g : K → Mat K) (v : Triple K) :=
  mul (pair g v.1 v.2.1) (g v.2.2)

-- Counting by the third parameter. No finiteness assumption on K is needed.
theorem count (S : Finset (Triple K)) (A B C : K) (ha : A ≠ 0)
    (root : ∀ t ∈ S, A*t.2.2^2+B*t.2.2+C=0)
    (inj : ∀ x ∈ S, ∀ y ∈ S, x.2.2 = y.2.2 → x = y) : S.card ≤ 2 := by
  classical
  by_cases ne : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x,hx,y,hy,hxy⟩ := ne
    have sub : S ⊆ {x,y} := by
      intro z hz
      rcases twoRoots A B C ha _ _ _ (root x hx) (root y hy) (root z hz) with e|e|e
      · exact False.elim (hxy (inj x hx y hy e))
      · rw [← inj x hx z hz e]
        simp
      · rw [← inj y hy z hz e]
        simp
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · apply Nat.le_trans _ (show 1 ≤ 2 by decide)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact Classical.byContradiction fun h => ne ⟨x,hx,y,hy,h⟩

def G (k a : K) : Mat K := ⟨1+k*a,-k*a^2,k,1-k*a⟩

theorem Gdet (k a : K) : det (G k a) = 1 := by
  simp only [det, G]
  ring

theorem Gpair (k a b : K) :
    (pair (G k) a b).c = k^2*(a-b) ∧
    (pair (G k) a b).a = 1+k*(a-b)+a*(pair (G k) a b).c ∧
    k^2*((pair (G k) a b).a+(pair (G k) a b).d-2)=(pair (G k) a b).c^2 := by
  simp only [pair, mul, adj, G]
  constructor
  · ring
  constructor <;> ring

theorem Ginj (k a b x y : K) (hk : k ≠ 0) (hab : a ≠ b)
    (e : pair (G k) a b = pair (G k) x y) : a = x ∧ b = y := by
  obtain ⟨h0,h1,_⟩ := Gpair k a b
  obtain ⟨h2,h3,_⟩ := Gpair k x y
  rw [← e] at h2 h3
  have hd := mul_left_cancel₀ (pow_ne_zero 2 hk) (h0.symm.trans h2)
  rw [← hd] at h3
  have he : (pair (G k) a b).c ≠ 0 := h0.symm ▸ mul_ne_zero (pow_ne_zero 2 hk) (sub_ne_zero.mpr hab)
  have ax : a = x := by
    apply mul_right_cancel₀ he
    linear_combination h3 - h1
  exact ⟨ax, by linear_combination ax - hd⟩

theorem Groot (k a b c : K) (Z : Mat K) (hZ : three (G k) (a,b,c) = Z) :
    (k^2*Z.c*(k-Z.c))*c^2+
      (k^3*(Z.d-Z.a)+2*Z.c*k*(Z.c-Z.d*k))*c+
      (k^2*(Z.a-Z.b*k+Z.d-2)-(Z.c-Z.d*k)^2) = 0 := by
  have H := (Gpair k a b).2.2
  have hu : mul Z (adj (G k c)) = pair (G k) a b := by
    rw [← hZ]
    exact undo _ _ (Gdet k c)
  rw [← hu] at H
  simp only [mul, adj, G] at H
  linear_combination H

theorem constantFibres (k : K) (hk : k ≠ 0) (Z : Mat K) (h0 : Z.c ≠ 0)
    (h1 : Z.c ≠ k) (S : Finset (Triple K))
    (good : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ three (G k) t = Z) : S.card ≤ 2 := by
  apply count S (k^2*Z.c*(k-Z.c))
    (k^3*(Z.d-Z.a)+2*Z.c*k*(Z.c-Z.d*k))
    (k^2*(Z.a-Z.b*k+Z.d-2)-(Z.c-Z.d*k)^2)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hk) h0) (sub_ne_zero.mpr (Ne.symm h1)))
  · rintro ⟨a,b,c⟩ h
    exact Groot k a b c Z (good _ h).2
  · rintro ⟨a,b,c⟩ ha ⟨x,y,z⟩ hx e
    change c = z at e
    subst z
    have H := congrArg (fun U => mul U (adj (G k c))) ((good _ ha).2.trans (good _ hx).2.symm)
    change mul (mul (pair (G k) a b) (G k c)) (adj (G k c)) =
      mul (mul (pair (G k) x y) (G k c)) (adj (G k c)) at H
    rw [undo _ _ (Gdet k c), undo _ _ (Gdet k c)] at H
    obtain ⟨rfl,rfl⟩ := Ginj k a b x y hk (good _ ha).1 H
    rfl

def R (A B C D a : K) : Mat K := ⟨A,B*a,C/a,D⟩

theorem Rdet (A B C D a : K) (h : A*D-B*C = 1) (ha : a ≠ 0) :
    det (R A B C D a) = 1 := by
  simp only [det, R]
  rw [← h]
  field_simp

theorem Rpair (A B C D a b : K) :
    (pair (R A B C D) a b).a = A*D-B*C*(a/b) ∧
    (pair (R A B C D) a b).b = A*B*(a-b) ∧
    (pair (R A B C D) a b).d = A*D-B*C*(b/a) := by
  simp only [pair, mul, adj, R, div_eq_mul_inv]
  constructor
  · ring
  constructor <;> ring

theorem Ridentity (A B C D a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((pair (R A B C D) a b).a-A*D)*((pair (R A B C D) a b).d-A*D) = (B*C)^2 := by
  rw [(Rpair A B C D a b).1,(Rpair A B C D a b).2.2]
  field_simp
  ring

theorem Rinj (A B C D a b x y : K) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hb : b ≠ 0) (hy : y ≠ 0) (hab : a ≠ b)
    (e : pair (R A B C D) a b = pair (R A B C D) x y) : a = x ∧ b = y := by
  obtain ⟨h0,h1,_⟩ := Rpair A B C D a b
  obtain ⟨h2,h3,_⟩ := Rpair A B C D x y
  rw [← e] at h2 h3
  have hd := mul_left_cancel₀ (mul_ne_zero hA hB) (h1.symm.trans h3)
  have he : a/b = x/y := by
    apply mul_left_cancel₀ (mul_ne_zero hB hC)
    linear_combination h0 - h2
  have eq := (div_eq_div_iff hb hy).mp he
  have by' : b = y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination b * hd - eq
  exact ⟨by linear_combination hd + by', by'⟩

theorem Rroot (A B C D a b c : K) (he : A*D-B*C = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (Z : Mat K) (hZ : three (R A B C D) (a,b,c) = Z) :
    (-(Z.a-A)*D*Z.c*B)*c^2+
      ((Z.a-A)*D*(Z.d-D)*A+Z.b*C*Z.c*B-(B*C)^2)*c-
      Z.b*C*(Z.d-D)*A = 0 := by
  have H := Ridentity A B C D a b ha hb
  have hu : mul Z (adj (R A B C D c)) = pair (R A B C D) a b := by
    rw [← hZ]
    exact undo _ _ (Rdet A B C D c he hc)
  rw [← hu] at H
  simp only [mul, adj, R] at H
  field_simp at H
  linear_combination H

theorem reciprocalFibres (A B C D : K) (he : A*D-B*C = 1) (hA : A ≠ 0)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (Z : Mat K) (h0 : Z.c ≠ 0) (h1 : Z.a ≠ A) (S : Finset (Triple K))
    (good : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ three (R A B C D) t = Z)
    (nz : ∀ t ∈ S, t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0) : S.card ≤ 2 := by
  apply count S (-(Z.a-A)*D*Z.c*B)
    ((Z.a-A)*D*(Z.d-D)*A+Z.b*C*Z.c*B-(B*C)^2) (-(Z.b*C*(Z.d-D)*A))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1)) hD) h0) hB)
  · rintro ⟨a,b,c⟩ h
    obtain ⟨ha,hb,hc⟩ := nz _ h
    simpa only [sub_eq_add_neg] using Rroot A B C D a b c he ha hb hc Z (good _ h).2
  · rintro ⟨a,b,c⟩ ha ⟨x,y,z⟩ hx e
    change c = z at e
    subst z
    have H := congrArg (fun U => mul U (adj (R A B C D c))) ((good _ ha).2.trans (good _ hx).2.symm)
    change mul (mul (pair (R A B C D) a b) (R A B C D c)) (adj (R A B C D c)) =
      mul (mul (pair (R A B C D) x y) (R A B C D c)) (adj (R A B C D c)) at H
    have hc : c ≠ 0 := (nz _ ha).2.2
    rw [undo _ _ (Rdet A B C D c he hc), undo _ _ (Rdet A B C D c he hc)] at H
    obtain ⟨rfl,rfl⟩ := Rinj A B C D a b x y hA hB hC (nz _ ha).2.1 (nz _ hx).2.1 (good _ ha).1 H
    rfl

#print axioms constantFibres
#print axioms reciprocalFibres

end Sloped
