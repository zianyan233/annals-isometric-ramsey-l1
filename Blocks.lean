import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card

open Finset
namespace Atlas
noncomputable section
abbrev V := ℕ → ℝ
abbrev A := ℕ → ℕ → ℝ

def Rep (n : ℕ) (r : V) (g : A) : Prop :=
  ∃ (p : ℕ) (f : A), (∀ i < n, ∑ a ∈ range p, |f i a| = r i) ∧
    ∀ i j, i < j → j < n →
      ∑ a ∈ range p, |f i a - f j a| = r i + r j - 2 * g i j

theorem empty (r : V) (g : A) : Rep 0 r g :=
  ⟨0, g, by intro i hi; omega, by intro i j _ hj; omega⟩

-- Join two blocks of coordinates.
theorem join {n : ℕ} {r s : V} {g h : A} (old : Rep n s h)
    (q : ℕ) (v : A)
    (mass : ∀ i < n, s i + ∑ a ∈ range q, |v i a| = r i)
    (dist : ∀ i j, i < j → j < n →
      s i + s j - 2*h i j + ∑ a ∈ range q, |v i a - v j a| =
      r i + r j - 2*g i j) : Rep n r g := by
  obtain ⟨p,f,fm,fd⟩ := old
  let F : A := fun i a => if a < p then f i a else v i (a-p)
  have lo (i a : ℕ) (ha : a ∈ range p) : F i a = f i a := ite_eq_left (mem_range.mp ha)
  have hi (i a : ℕ) : F i (p+a) = v i a := by simp [F]
  refine ⟨p+q, F, ?_, ?_⟩
  · intro i h
    rw [sum_range_add, sum_congr rfl (fun a ha => congrArg (|·|) (lo i a ha))]
    simp only [hi, fm i h, mass i h]
  · intro i j ij jn
    rw [sum_range_add, sum_congr rfl (fun a ha =>
      congrArg (|·|) (congrArg₂ (· - ·) (lo i a ha) (lo j a ha)))]
    simp only [hi, fd i j ij jn, dist i j ij jn]

theorem pad {n : ℕ} {s : V} {h : A} (old : Rep n s h) :
    Rep (n+1) (fun i => if i < n then s i else 0)
      (fun i j => if j < n then h i j else 0) := by
  obtain ⟨p,f,fm,fd⟩ := old
  refine ⟨p, fun i a => if i < n then f i a else 0, ?_, ?_⟩
  · intro i _
    by_cases hi : i < n
    · simp [hi, fm i hi]
    · simp [hi]
  · intro i j ij jn
    have hi : i < n := by omega
    by_cases hj : j < n
    · simp [hi,hj,fd i j ij hj]
    · simp [hi,hj,fm i hi]

theorem column {n : ℕ} {r : V} {g : A} (rn : 0 ≤ r n)
    (b : ∀ i < n, 0 ≤ g i n ∧ g i n ≤ r n)
    (old : Rep n (fun i => r i - g i n)
      (fun i j => g i j - min (g i n) (g j n))) : Rep (n+1) r g := by
  apply join (pad old) 1 (fun i _ => if i < n then g i n else r n)
  · intro i hi
    by_cases l : i < n
    · simp [l, abs_of_nonneg (b i l).1]
    · have : i = n := by omega
      subst i; simp [abs_of_nonneg rn]
  · intro i j ij jn
    have l : i < n := by omega
    by_cases u : j < n
    · simp [l,u]
      rcases le_total (g i n) (g j n) with h|h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · have : j = n := by omega
      subst j
      simp [l, abs_of_nonpos (sub_nonpos.mpr (b i l).2)]
      ring

theorem tiny (n : ℕ) (r : V) (g : A) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ i < n, (n:ℝ)*t ≤ r i)
    (hg : ∀ i j, i < j → j < n → 0 ≤ g i j ∧ g i j ≤ t) : Rep n r g := by
  induction n generalizing r with
  | zero => exact empty r g
  | succ n ih =>
    have b (i) (h : i < n) := hg i n h (by omega)
    have old := ih (fun i => r i - g i n) (by
      intro i hi
      have H := hr i (by omega)
      rw [Nat.cast_succ,add_mul,one_mul] at H
      linarith [(b i hi).2]) (fun i j ij jn => hg i j ij (by omega))
    let S := ∑ a ∈ range n, g a n
    have Sbound : S ≤ r n := by
      have H := sum_le_sum (s := range n) (fun i hi => (b i (mem_range.mp hi)).2)
      rw [sum_const, card_range, nsmul_eq_mul] at H
      have R := hr n (by omega)
      rw [Nat.cast_succ,add_mul,one_mul] at R
      exact H.trans (by linarith)
    let v : A := fun i a => if i < n then (if a = i then g i n else 0)
      else if a < n then g a n else r n - S
    have one (i) (hi : i < n) :
        ∑ a ∈ range (n+1), |v i a| = g i n := by
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
      · simp [v,hi,abs_of_nonneg (b i hi).1]
      · intro a _ ai; simp [v,hi,ai]
    have last : ∑ a ∈ range (n+1), |v n a| = r n := by
      rw [sum_range_succ, show (∑ a ∈ range n, |v n a|) = S from
        sum_congr rfl (fun a ha => by
          have l := mem_range.mp ha
          simp [v,l,abs_of_nonneg (b a l).1])]
      simp [v,abs_of_nonneg (sub_nonneg.mpr Sbound)]
    apply join (pad old) (n+1) v
    · intro i h
      by_cases l : i < n
      · simp [l,one i l]
      · have : i = n := by omega
        subst i; simp [last]
    · intro i j ij jn
      have l : i < n := by omega
      by_cases u : j < n
      · have D : (∑ a ∈ range (n+1), |v i a - v j a|) =
            (∑ a ∈ range (n+1), |v i a|) + ∑ a ∈ range (n+1), |v j a| := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro a _
          by_cases e : a = i
          · subst a; simp [v,l,u,ij.ne]
          · simp [v,l,u,e]
        rw [D,one i l,one j u,ite_eq_left l,ite_eq_left u,ite_eq_left u]; ring
      · have : j = n := by omega
        subst j
        have D : (∑ a ∈ range (n+1), |v i a - v n a|) =
            (∑ a ∈ range (n+1), |v n a|) - ∑ a ∈ range (n+1), |v i a| := by
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro a _
          by_cases e : a = i
          · subst a; simp [v,l]
          · simp [v,l,e]
        rw [D,last,one i l,ite_eq_left l,ite_eq_right (lt_irrefl n),ite_eq_right (lt_irrefl n)]; ring

def Shape (n : ℕ) (r : V) (g : A) : Prop :=
  (∀ i j k, i < j → j < k → k < n → g j k ≤ g i k) ∨
  ((∀ i j k, i < j → j < k → k < n → g i k ≤ g j k) ∧
   (∀ i j k l, i < j → j < k → k < l → l < n →
       g j l - g i l ≤ g j k - g i k) ∧
   (∀ i j k, i < j → j < k → k < n → g j k - g i k ≤ r j - g i j))

theorem large (n : ℕ) (R r : V) (g : A) (e : ℝ)
    (he : 0 ≤ e) (budget : ∀ i < n, e ≤ R i)
    (sep : ∀ i j, i < j → j < n → 2*R j ≤ R i)
    (hr : ∀ i < n, R i - e ≤ r i ∧ r i ≤ R i)
    (hg : ∀ i j, i < j → j < n → 0 ≤ g i j ∧ g i j ≤ r j)
    (res : ∀ i j k, i < j → j < k → k < n → 2*R k - e ≤ g i j)
    (sh : Shape n r g) : Rep n r g := by
  induction n generalizing r g e with
  | zero => exact empty r g
  | succ n ih =>
    have b (i) (h : i < n) := hg i n h (by omega)
    have B := budget n (by omega)
    have H := hr n (by omega)
    apply column (by linarith) b
    apply ih _ _ (e + R n) (by linarith)
    · intro i h
      linarith [sep i n h (by omega)]
    · exact fun i j ij jn => sep i j ij (by omega)
    · intro i hi
      have I := hr i (by omega)
      constructor <;> linarith [b i hi]
    · intro i j ij jn
      have G := hg i j ij (by omega)
      constructor
      · linarith [res i j n ij jn (by omega), min_le_right (g i n) (g j n), b j jn]
      · rcases sh with p|⟨p,_,t⟩
        · rw [min_eq_right (p i j n ij jn (by omega))]
          linarith
        · rw [min_eq_left (p i j n ij jn (by omega))]
          linarith [t i j n ij jn (by omega)]
    · intro i j k ij jk kn
      linarith [res i j k ij jk (by omega), min_le_right (g i n) (g j n),
        b j (by omega)]
    · rcases sh with p|⟨p,q,t⟩
      · left
        intro i j k ij jk kn
        dsimp only; rw [min_eq_right (p j k n jk kn (by omega)),
          min_eq_right (p i k n (by omega) kn (by omega))]
        linarith [p i j k ij jk (by omega)]
      · have M (i j) (ij : i < j) (jn : j < n) :=
          min_eq_left (p i j n ij jn (by omega))
        right
        refine ⟨?_,?_,?_⟩
        · intro i j k ij jk kn
          dsimp only; rw [M i k (by omega) kn,M j k jk kn]
          linarith [q i j k n ij jk kn (by omega)]
        · intro i j k l ij jk kl ln
          dsimp only; rw [M j l (by omega) ln,M i l (by omega) ln,M j k jk (by omega),
            M i k (by omega) (by omega)]
          linarith [q i j k l ij jk kl (by omega)]
        · intro i j k ij jk kn
          dsimp only; rw [M j k jk kn,M i k (by omega) kn,M i j ij (by omega)]
          linarith [t i j k ij jk (by omega)]
end
end Atlas
