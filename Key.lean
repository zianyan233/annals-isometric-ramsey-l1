import Bands
open Finset
namespace Atlas

/-- Divergent isometric Ramsey guarantee for real finite-dimensional l1.
The enumeration of the input metric is arbitrary; the output dimension is existential. -/
theorem isometric_ramsey (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d : A, Metric n d → Iso m n d := by
  obtain ⟨B,hB⟩ := bounded m
  obtain ⟨L,hL⟩ := chainBound m
  let R := max (B+2) L
  obtain ⟨C,hC⟩ := good3.thin R
  obtain ⟨N,hN⟩ := good3.thin C
  refine ⟨N,?_⟩
  intro n hn d hd
  obtain ⟨s,b,ss,hs,F⟩ := hN (fun i j k => (K m:ℝ)*d j k ≤ d i j)
    (range n) (by simpa using hn)
  obtain ⟨t,c,ts,ht,G⟩ := hC (fun i j k => (K m:ℝ)*d i j ≤ d j k) s hs
  obtain ⟨x,xt,xi⟩ := indices t R ht
  have bl : B+2 ≤ R := le_max_left _ _
  have ll : L ≤ R := le_max_right _ _
  have xs (i) (hi : i < R) := ts (xt i hi)
  have xn (i) (hi : i < R) := mem_range.mp (ss (xs i hi))
  have f (i j k) (ij : i < j) (jk : j < k) (kr : k < R) :
      (K m:ℝ)*d (x j) (x k) ≤ d (x i) (x j) ↔ b = true :=
    three F (xs i (by omega)) (xs j (by omega)) (xs k kr) (xi i j ij (by omega))
      (xi j k jk kr)
  have g (i j k) (ij : i < j) (jk : j < k) (kr : k < R) :
      (K m:ℝ)*d (x i) (x j) ≤ d (x j) (x k) ↔ c = true :=
    three G (xt i (by omega)) (xt j (by omega)) (xt k kr) (xi i j ij (by omega))
      (xi j k jk kr)
  by_cases fb : b = true
  · exact hL n d hd x (fun i hi => xn i (by omega))
      (fun i j ij jn => (xi i j ij (by omega)).ne)
      (fun i j k ij jk kr => (f i j k ij jk (by omega)).mpr fb)
  by_cases gc : c = true
  · let a := fun i => L-1-i
    have al (i) (hi : i < L) : a i < R := by unfold a; omega
    have rev (i j) (ij : i < j) (jl : j < L) : a j < a i := by unfold a; omega
    apply hL n d hd (fun i => x (a i)) (fun i hi => xn _ (al i hi))
      (fun i j ij jl => (xi _ _ (rev i j ij jl) (al i (by omega))).ne')
    intro i j k ij jk kl
    have H := (g _ _ _ (rev j k jk kl) (rev i j ij (by omega)) (al i (by omega))).mpr gc
    rw [hd.symm _ _ (xn _ (al k kl)) (xn _ (al j (by omega))),
      hd.symm _ _ (xn _ (al j (by omega))) (xn _ (al i (by omega)))] at H
    exact H
  · apply hB n d hd x (fun i hi => xn i (by omega))
      (fun i j ij jn => xi i j ij (by omega))
    intro i j k ij jk kn
    exact ⟨le_of_not_ge (fun h => fb ((f i j k ij jk (by omega)).mp h)),
      le_of_not_ge (fun h => gc ((g i j k ij jk (by omega)).mp h))⟩

#print Atlas.Metric
#print Atlas.Iso
#print axioms Atlas.step
#print axioms Atlas.tiny
#print axioms Atlas.large
#print axioms Atlas.chain
#print axioms Atlas.bounded
#print axioms Atlas.isometric_ramsey
end Atlas
