import Std
namespace Sleep

/-- Represent a schedule by choosing a named earliest starter. The other people
    appear in label order with their offsets from the first start. -/
structure Rota (m : Nat) where
  lead : Fin m
  day : Nat
  others : List Nat
  size : others.length = m-1

def charges (n s : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (s + if x = 0 then n else x) + charges n s xs

def total {m : Nat} (n : Nat) (r : Rota m) := r.day + n + charges n r.day r.others
def single {m : Nat} (i : Fin m) : Rota m :=
  ⟨i, 0, List.replicate (m-1) 1, by simp⟩

private theorem charges_bound {n : Nat} (hn : 1 < n) (s : Nat) (xs : List Nat) :
    xs.length ≤ charges n s xs ∧
    (s = 0 → (charges n s xs = xs.length ↔ xs = List.replicate xs.length 1)) := by
  induction xs with
  | nil => simp [charges]
  | cons x xs ih =>
    have l : 1 ≤ (if x = 0 then n else x) := by split <;> omega
    have e : (if x = 0 then n else x) = 1 ↔ x = 1 := by split <;> omega
    rw [charges, List.length_cons, List.replicate_succ, List.cons.injEq]
    constructor
    · omega
    · intro h
      rw [← ih.2 h, ← e]
      omega

theorem first_to_rise {m n : Nat} (hm : 2 ≤ m) (hn : 1 < n) (r : Rota m) :
    n+m-1 ≤ total n r ∧ (total n r = n+m-1 ↔ r = single r.lead) := by
  rcases r with ⟨i,s,xs,hx⟩
  have a := charges_bound hn s xs
  simp only [single, total, Rota.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  constructor
  · intro h
    have hs : s = 0 := by omega
    have e := (a.2 hs).mp (by omega)
    rw [hx] at e
    exact ⟨hs,e⟩
  · rintro ⟨hs,e⟩
    have he := (a.2 hs).mpr (by rw [hx]; exact e)
    omega

/-- An explicit bijection via the label of the first starter. -/
theorem arrangements {m n : Nat} (hm : 2 ≤ m) (hn : 1 < n) :
    (∀ i : Fin m, total n (single i) = n+m-1) ∧
    (∀ r : Rota m, total n r = n+m-1 → single r.lead = r) ∧
    (∀ i : Fin m, (single i).lead = i) := by
  exact ⟨fun i => (first_to_rise hm hn (single i)).2.mpr rfl,
    fun r h => ((first_to_rise hm hn r).2.mp h).symm, fun _ => rfl⟩

def personal (n i j : Nat) := if i = j then n else 1
def approved (n i : Nat) (xs : List Nat) :=
  xs.countP (fun j => decide (personal n i j = 1))

private theorem count_other {n : Nat} (hn : 1 < n) (i : Nat) (xs : List Nat) :
    approved n i xs + xs.count i = xs.length := by
  unfold approved
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.count_cons, List.length_cons]
    by_cases e : i = x
    · subst x
      simp [personal, show n ≠ 1 by omega] at ih ⊢
      omega
    · simp [personal, e, Ne.symm e] at ih ⊢
      omega

theorem vote {m n : Nat} (hm : 2 ≤ m) (hn : 1 < n) (i : Fin m) :
    (∀ j : Fin m, 1 ≤ personal n i j) ∧
    approved n i (List.range m) = m-1 ∧ 0 < approved n i (List.range m) := by
  have a := count_other hn i.val (List.range m)
  rw [List.nodup_range.count, List.length_range, ite_eq_left (List.mem_range.mpr i.isLt)] at a
  refine ⟨?_, by omega, by omega⟩
  intro j
  unfold personal
  split <;> omega

/-- Multiply both the bill and the transfer by m. -/
theorem funding {m n : Nat} (hm : 2 ≤ m) (hn : 1 < n) :
    m*n = (n+m-1) + (m-1)*(n-1) ∧ m + (n-1) = n+m-1 := by
  have h := Nat.mul_le_mul_right n (show 1 ≤ m by omega)
  rw [Nat.one_mul] at h
  have g := Nat.mul_le_mul_left (m-1) (show 1 ≤ n by omega)
  rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at g
  rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
  omega

/-- Opening ledger in integral units, with release at date 366. -/
theorem year (a b : Nat) : a + 367*b < 365*a + 365*b ↔ 2*b < 364*a := by omega

/-- Link the unit-bill test in vote to the paper's definition of approval:
    the named optimal schedule minimizes this person's own payment. -/
theorem approves_iff {m n : Nat} (hm : 2 ≤ m) (hn : 1 < n) (i j : Fin m) :
    (∀ k : Fin m, personal n i j ≤ personal n i k) ↔ i ≠ j := by
  constructor
  · intro lowest heq
    subst j
    let k : Fin m := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
    have ne : i.val ≠ k.val := by simp only [k]; split <;> omega
    have h := lowest k
    simp [personal, ne] at h
    omega
  · intro ne k
    have d : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp only [personal, ite_eq_right d]
    split <;> omega

end Sleep
