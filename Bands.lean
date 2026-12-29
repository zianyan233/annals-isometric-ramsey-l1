import Metric
open Finset
namespace Atlas
noncomputable section
theorem bands (m q : ℕ) : ∃ B : ℕ, ∀ (N : ℕ) (d : A) (s : S) (t : ℝ), 0 ≤ t →
    B ≤ s.card → (∀ i ∈ s, i < N) →
    (∀ i ∈ s, ∀ j ∈ s, i < j → (m:ℝ)*t ≤ d i j ∧ d i j ≤ (q:ℝ)*t) →
    Iso m N d := by
  have band (s : S) (N : ℕ) (d : A) (t D : ℝ) (ht : 0 ≤ t)
      (hs : m ≤ s.card) (sn : ∀ i ∈ s, i < N)
      (bd : ∀ i ∈ s, ∀ j ∈ s, i < j → (m:ℝ)*t ≤ d i j ∧
        d i j ≤ D ∧ D ≤ d i j + t)
      (md : (m:ℝ)*t ≤ D) : Iso m N d := by
    obtain ⟨a,am,ai⟩ := indices s m hs
    let g : A := fun i j => (D - d (a i) (a j))/2
    have R : Rep m (fun _ => D/2) g := by
      apply tiny _ _ _ (t/2) (by linarith) (by intro i _; linarith)
      intro i j ij jn
      have h := bd _ (am i (by omega)) _ (am j jn) (ai i j ij jn)
      dsimp [g]; constructor <;> linarith
    obtain ⟨p,f,_,h⟩ := R
    refine ⟨a,p,f,fun i hi => sn _ (am i hi),?_⟩
    intro i j ij jn
    refine ⟨(ai i j ij jn).ne,?_⟩
    rw [h i j ij jn]; dsimp [g]; ring
  induction q with
  | zero =>
    refine ⟨m,?_⟩
    intro N d s t ht hs sn bd
    apply band s N d t ((m:ℝ)*t) ht hs sn _ le_rfl
    intro i hi j hj ij
    have H := bd i hi j hj ij
    rw [Nat.cast_zero,zero_mul] at H
    exact ⟨H.1,H.2.trans (mul_nonneg (Nat.cast_nonneg m) ht),by linarith⟩
  | succ q ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := good2.thin (max B (m+2))
    refine ⟨C,?_⟩
    intro N d s t ht hs sn bd
    obtain ⟨u,b,us,hu,H⟩ := hC (fun i j => d i j ≤ (q:ℝ)*t) s hs
    have un (i) (hi : i ∈ u) := sn _ (us hi)
    cases b with
    | true =>
      apply hB N d u t ht (by omega) un
      intro i hi j hj ij
      exact ⟨(bd i (us hi) j (us hj) ij).1,(two H hi hj ij).mpr rfl⟩
    | false =>
      have U (i) (hi : i ∈ u) (j) (hj : j ∈ u) (ij : i < j) :
          (m:ℝ)*t ≤ d i j ∧ d i j ≤ (↑(q+1 : ℕ) : ℝ)*t ∧
          (↑(q+1 : ℕ) : ℝ)*t ≤ d i j + t := by
        have G := bd i (us hi) j (us hj) ij
        have L : (q:ℝ)*t ≤ d i j :=
          le_of_not_ge (fun h => Bool.false_ne_true ((two H hi hj ij).mp h))
        refine ⟨G.1,G.2,?_⟩
        rw [Nat.cast_succ]; linarith
      obtain ⟨a,am,ai⟩ := indices u 2 (by omega)
      have h := U _ (am 0 (by omega)) _ (am 1 (by omega)) (ai 0 1 (by omega) (by omega))
      exact band u N d t _ ht (by omega) un U (h.1.trans h.2.1)

theorem bounded (m : ℕ) : ∃ B : ℕ, ∀ (N : ℕ) (d : A), Metric N d →
    ∀ x : ℕ → ℕ, (∀ i < B+2, x i < N) →
      (∀ i j, i < j → j < B+2 → x i < x j) →
      (∀ i j k, i < j → j < k → k < B+2 →
        d (x i) (x j) ≤ (K m : ℝ)*d (x j) (x k) ∧
        d (x j) (x k) ≤ (K m : ℝ)*d (x i) (x j)) → Iso m N d := by
  let Q := K m * K m * (m+1)
  obtain ⟨B,hB⟩ := bands m (K m * K m * Q)
  refine ⟨B,?_⟩
  intro N d hd x xm xi comp
  let D := d (x B) (x (B+1))
  have dp : 0 < D := hd.pos _ _ (xm _ (by omega)) (xm _ (by omega))
    (xi _ _ (by omega) (by omega)).ne
  have kp : 0 < (K m : ℝ) := Nat.cast_pos.mpr (by unfold K; omega)
  have qp : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.mul_pos (by unfold K; omega) (by unfold K; omega)) (by omega))
  let t := D/(Q : ℝ)
  have ht : 0 ≤ t := (div_pos dp qp).le
  have eq : (Q:ℝ)*t = D := mul_div_cancel₀ D qp.ne'
  let s := (range B).image x
  have inj : Set.InjOn x (↑(range B) : Set ℕ) := by
    intro i hi j hj e
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((xi i j h (by omega)).ne e)
    · exact h
    · exact False.elim ((xi j i h (by omega)).ne e.symm)
  apply hB N d s t ht (by simp [s,card_image_of_injOn inj])
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact xm i (by have := mem_range.mp hi; omega)
  · intro u hu v hv uv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have ib := mem_range.mp hi
    have jb := mem_range.mp hj
    have ij : i < j := by
      rcases lt_trichotomy i j with h|h|h
      · exact h
      · subst j; exact False.elim (lt_irrefl _ uv)
      · exact False.elim ((xi j i h (by omega)).not_ge uv.le)
    have a := comp i j B ij jb (by omega)
    have b := comp j B (B+1) jb (by omega) (by omega)
    constructor
    · have E : D ≤ (K m : ℝ) * ((K m : ℝ)*d (x i) (x j)) :=
        b.2.trans (mul_le_mul_of_nonneg_left a.2 kp.le)
      rw [← eq] at E
      simp only [Q,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at E
      apply le_of_mul_le_mul_left _ (mul_pos kp kp)
      linarith [mul_nonneg (mul_pos kp kp).le ht]
    · have E : d (x i) (x j) ≤ (K m : ℝ) * ((K m : ℝ)*D) :=
        a.1.trans (mul_le_mul_of_nonneg_left b.1 kp.le)
      rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,eq,mul_assoc]
      exact E
end
end Atlas
