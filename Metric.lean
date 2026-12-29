import Blocks
import Thin
open Finset
namespace Atlas
noncomputable section

structure Metric (N : ℕ) (d : A) : Prop where
  refl : ∀ i < N, d i i = 0
  pos : ∀ i j, i < N → j < N → i ≠ j → 0 < d i j
  symm : ∀ i j, i < N → j < N → d i j = d j i
  tri : ∀ i j k, i < N → j < N → k < N → d i k ≤ d i j + d j k

def Iso (m N : ℕ) (d : A) : Prop :=
  ∃ (x : ℕ → ℕ) (p : ℕ) (f : A), (∀ i < m, x i < N) ∧
    ∀ i j, i < j → j < m → x i ≠ x j ∧
      ∑ a ∈ range p, |f i a - f j a| = d (x i) (x j)

def overlap (D : A) (z i j : ℕ) := (D i z + D j z - D i j)/2

def Mixed (D : A) (i j k l : ℕ) := D i k + D j l ≤ D i l + D j k

def Rich (D : A) (i j k l : ℕ) := 2 * D k l ≤ overlap D l i j

def K (m : ℕ) := 2*m+3

theorem chain {m N : ℕ} {d : A} (hd : Metric N d) (x : ℕ → ℕ)
    (xm : ∀ i < m+2, x i < N)
    (xi : ∀ i j, i < j → j < m+2 → x i ≠ x j)
    (sep : ∀ i j k, i < j → j < k → k < m+2 →
      (K m : ℝ)*d (x j) (x k) ≤ d (x i) (x j))
    (b c : Bool)
    (mh : ∀ i j k l, i < j → j < k → k < l → l < m+2 →
      (Mixed (fun a b => d (x a) (x b)) i j k l ↔ b = true))
    (rh : ∀ i j k l, i < j → j < k → k < l → l < m+2 →
      (Rich (fun a b => d (x a) (x b)) i j k l ↔ c = true)) :
    Iso m N d := by
  let D : A := fun i j => d (x i) (x j)
  let z := m+1
  let r : V := fun i => D i z
  let g := overlap D z
  have Z : z < m+2 := by omega
  have P (i) (hi : i < z) : 0 < r i :=
    hd.pos _ _ (xm i (by omega)) (xm z Z) (xi i z hi Z)
  have tri (i j k) (hi : i < m+2) (hj : j < m+2) (hk : k < m+2) :
      D i k ≤ D i j + D j k := hd.tri _ _ _ (xm i hi) (xm j hj) (xm k hk)
  have sy (i j) (hi : i < m+2) (hj : j < m+2) : D i j = D j i :=
    hd.symm _ _ (xm i hi) (xm j hj)
  have B (i j) (ij : i < j) (hj : j < z) :
      2*r j ≤ r i ∧ (m:ℝ)*(2*r j) ≤ r i := by
    have H : (K m : ℝ)*r j ≤ D i j := sep i j z ij hj Z
    simp only [K,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at H
    have T : D i j ≤ r i + r j := by
      have h := tri i z j (by omega) Z (by omega)
      rw [sy z j Z (by omega)] at h
      exact h
    constructor <;> linarith [P j hj, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (P j hj).le]
  have G (i j) (ij : i < j) (hj : j < m) : 0 ≤ g i j ∧ g i j ≤ r j := by
    have h := tri i z j (by omega) Z (by omega)
    rw [sy z j Z (by omega)] at h
    dsimp [g,overlap,r]
    constructor <;> linarith [tri i j z (by omega) (by omega) Z]
  have rep : Rep m r g := by
    cases c with
    | false =>
      apply tiny m r g (2*r m) (by linarith [P m (by omega)])
        (fun i hi => (B i m hi (by omega)).2)
      intro i j ij hj
      exact ⟨(G i j ij hj).1,le_of_not_ge (fun h =>
        Bool.false_ne_true ((rh i j m z ij hj (by omega) Z).mp h))⟩
    | true =>
      apply large m r r g 0 le_rfl (fun i hi => (P i (by omega)).le)
        (fun i j ij jn => (B i j ij (by omega)).1) (by simp) G
      · intro i j k ij jk kn
        rw [sub_zero]
        exact (rh i j k z ij jk (by omega) Z).mpr rfl
      · cases b with
        | true =>
          left
          intro i j k ij jk kn
          have h : D i k + D j z ≤ D i z + D j k :=
            (mh i j k z ij jk (by omega) Z).mpr rfl
          dsimp [g,overlap]; linarith
        | false =>
          have M (i j k l) (ij : i < j) (jk : j < k) (kl : k < l) (ll : l < m+2) :
              D i l + D j k ≤ D i k + D j l :=
            le_of_not_ge (fun h => Bool.false_ne_true ((mh i j k l ij jk kl ll).mp h))
          right
          refine ⟨?_,?_,?_⟩
          · intro i j k ij jk kn
            dsimp [g,overlap]; linarith [M i j k z ij jk (by omega) Z]
          · intro i j k l ij jk kl ln
            dsimp [g,overlap]; linarith [M i j k l ij jk kl (by omega)]
          · intro i j k ij jk kn
            dsimp [g,overlap,r]; linarith [tri i j k (by omega) (by omega) (by omega)]
  obtain ⟨p,f,_,h⟩ := rep
  refine ⟨x,p,f,fun i hi => xm i (by omega),?_⟩
  intro i j ij jn
  refine ⟨xi i j ij (by omega),?_⟩
  rw [h i j ij jn]
  dsimp [g,overlap,r,D]; ring

theorem chainBound (m : ℕ) : ∃ L : ℕ, ∀ (N : ℕ) (d : A), Metric N d →
    ∀ y : ℕ → ℕ, (∀ i < L, y i < N) →
    (∀ i j, i < j → j < L → y i ≠ y j) →
    (∀ i j k, i < j → j < k → k < L →
      (K m : ℝ)*d (y j) (y k) ≤ d (y i) (y j)) → Iso m N d := by
  obtain ⟨B,hb⟩ := good4.thin (m+2)
  obtain ⟨L,hl⟩ := good4.thin B
  refine ⟨L,?_⟩
  intro N d hd y ym yi ys
  let D : A := fun i j => d (y i) (y j)
  obtain ⟨s,b,ss,hs,ms⟩ := hl (Mixed D) (range L) (by simp)
  obtain ⟨t,c,ts,ht,rt⟩ := hb (Rich D) s hs
  obtain ⟨a,atm,am⟩ := indices t (m+2) ht
  have as' (i) (hi : i < m+2) := ts (atm i hi)
  have al (i) (hi : i < m+2) := mem_range.mp (ss (as' i hi))
  apply chain hd (fun i => y (a i)) (fun i hi => ym _ (al i hi))
    (fun i j ij hj => yi _ _ (am i j ij hj) (al j hj)) _ b c
  · intro i j k l ij jk kl ln
    exact four ms (as' i (by omega)) (as' j (by omega)) (as' k (by omega)) (as' l ln)
      (am i j ij (by omega)) (am j k jk (by omega)) (am k l kl ln)
  · intro i j k l ij jk kl ln
    exact four rt (atm i (by omega)) (atm j (by omega)) (atm k (by omega)) (atm l ln)
      (am i j ij (by omega)) (am j k jk (by omega)) (am k l kl ln)
  · intro i j k ij jk kn
    exact ys _ _ _ (am i j ij (by omega)) (am j k jk kn) (al k kn)
end
end Atlas
