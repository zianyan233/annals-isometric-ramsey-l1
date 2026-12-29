import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
open Finset
namespace Atlas
abbrev S := Finset ℕ
abbrev Test (α : Type) := α → Bool → S → Prop
variable {α β : Type}

def Step (H : Test α) : Test (ℕ → α) :=
  fun p b s => ∀ i ∈ s, H (p i) b (s.filter (i < ·))

structure Good (H : Test α) : Prop where
  down : ∀ {p b s t}, t ⊆ s → H p b s → H p b t
  thin : ∀ n : ℕ, ∃ N : ℕ, ∀ (p : α) (s : S), N ≤ s.card →
    ∃ (t : S) (b : Bool), t ⊆ s ∧ n ≤ t.card ∧ H p b t

theorem step {H : Test α} (h : Good H) : Good (Step H) := by
  have down : ∀ {p b s t}, t ⊆ s → Step H p b s → Step H p b t := by
    intro p b s t sub hs i hi
    exact h.down (filter_subset_filter _ sub) (hs i (sub hi))
  have aux (m n : ℕ) : ∃ N : ℕ, ∀ (p : ℕ → α) (s : S), N ≤ s.card →
      ∃ t : S, t ⊆ s ∧ ((m ≤ t.card ∧ Step H p true t) ∨
        (n ≤ t.card ∧ Step H p false t)) := by
    induction m generalizing n with
    | zero => exact ⟨0,fun _ _ _ => ⟨∅,empty_subset _,Or.inl ⟨by simp,by simp [Step]⟩⟩⟩
    | succ m ihm =>
      induction n with
      | zero => exact ⟨0,fun _ _ _ => ⟨∅,empty_subset _,Or.inr ⟨by simp,by simp [Step]⟩⟩⟩
      | succ n ihn =>
        obtain ⟨A,ha⟩ := ihm (n+1)
        obtain ⟨B,hb⟩ := ihn
        obtain ⟨C,hc⟩ := h.thin (max A B)
        refine ⟨C+1,?_⟩
        intro p s big
        have ne : s.Nonempty := card_pos.mp (by omega)
        let i := s.min' ne
        have im : i ∈ s := min'_mem s ne
        obtain ⟨u,b,us,cu,hu⟩ := hc (p i) (s.erase i) (by
          rw [card_erase_of_mem im]; omega)
        have sub := us.trans (erase_subset i s)
        have extend (t : S) (tu : t ⊆ u) (ht : Step H p b t) :
            insert i t ⊆ s ∧ (insert i t).card = t.card+1 ∧ Step H p b (insert i t) := by
          have high (x) (hx : x ∈ t) : i < x :=
            lt_of_le_of_ne (min'_le s x (sub (tu hx))) (mem_erase.mp (us (tu hx))).1.symm
          refine ⟨insert_subset im (tu.trans sub),card_insert_of_notMem
            (fun h => (lt_irrefl i) (high i h)),?_⟩
          intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · apply h.down _ hu
            intro y hy
            exact tu ((mem_insert.mp (mem_filter.mp hy).1).resolve_left
              (mem_filter.mp hy).2.ne')
          · apply h.down _ (ht x hx)
            intro y hy
            obtain ⟨hy,xy⟩ := mem_filter.mp hy
            exact mem_filter.mpr ⟨(mem_insert.mp hy).resolve_left
              (lt_trans (high x hx) xy).ne',xy⟩
        cases b with
        | true =>
          obtain ⟨t,tu,ht|ht⟩ := ha p u (by omega)
          · obtain ⟨ts,ct,st⟩ := extend t tu ht.2
            exact ⟨_,ts,Or.inl ⟨by omega,st⟩⟩
          · exact ⟨_,tu.trans sub,Or.inr ht⟩
        | false =>
          obtain ⟨t,tu,ht|ht⟩ := hb p u (by omega)
          · exact ⟨_,tu.trans sub,Or.inl ht⟩
          · obtain ⟨ts,ct,st⟩ := extend t tu ht.2
            exact ⟨_,ts,Or.inr ⟨by omega,st⟩⟩
  refine ⟨down,?_⟩
  intro n
  obtain ⟨N,hN⟩ := aux n n
  refine ⟨N,?_⟩
  intro p s hs
  obtain ⟨t,ts,ht|ht⟩ := hN p s hs
  · exact ⟨_,true,ts,ht⟩
  · exact ⟨_,false,ts,ht⟩

def base : Test Prop := fun p b _ => (p ↔ b = true)
theorem first : Good base where
  down _ h := h
  thin n := by
    classical
    exact ⟨n,fun p s hs => ⟨s,decide p,Subset.rfl,hs,by simp [base]⟩⟩

abbrev T2 := Step (Step base)
abbrev T3 := Step T2
abbrev T4 := Step T3
theorem good2 : Good T2 := step (step first)
theorem good3 : Good T3 := step good2
theorem good4 : Good T4 := step good3

theorem two {p b s} (h : T2 p b s) {i j} (hi : i ∈ s) (hj : j ∈ s) (ij : i < j) :
    p i j ↔ b = true := h i hi j (mem_filter.mpr ⟨hj,ij⟩)
theorem three {p b s} (h : T3 p b s) {i j k} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i < j) (jk : j < k) : p i j k ↔ b = true :=
  two (h i hi) (mem_filter.mpr ⟨hj,ij⟩) (mem_filter.mpr ⟨hk,lt_trans ij jk⟩) jk
theorem four {p b s} (h : T4 p b s) {i j k l} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (hl : l ∈ s) (ij : i < j) (jk : j < k) (kl : k < l) :
    p i j k l ↔ b = true :=
  three (h i hi) (mem_filter.mpr ⟨hj,ij⟩) (mem_filter.mpr ⟨hk,lt_trans ij jk⟩)
    (mem_filter.mpr ⟨hl,lt_trans (lt_trans ij jk) kl⟩) jk kl

theorem indices (s : S) (n : ℕ) (h : n ≤ s.card) :
    ∃ a : ℕ → ℕ, (∀ i < n, a i ∈ s) ∧ ∀ i j, i < j → j < n → a i < a j := by
  let f := s.orderEmbOfFin rfl
  refine ⟨fun i => if hi : i < s.card then f ⟨i,hi⟩ else 0,?_,?_⟩
  · intro i hi
    dsimp only
    rw [dite_eq_left (show i < s.card by omega)]
    exact s.orderEmbOfFin_mem rfl _
  · intro i j ij jn
    dsimp only
    rw [dite_eq_left (show i < s.card by omega),dite_eq_left (show j < s.card by omega)]
    exact f.strictMono (show (⟨i,_⟩ : Fin s.card) < ⟨j,_⟩ from ij)
end Atlas
