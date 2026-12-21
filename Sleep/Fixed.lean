import Sleep.Clock
namespace Sleep

/-- A certificate for a fixed date at a proposed ratio p/q (q positive). -/
def Cap (n d p q : Nat) := ∀ c, Good n c → ∀ s, q * cost c d ≤ p * cost c s

theorem uninterrupted (n : Nat) (d p q : Nat) :
    Cap n d p q ↔ q*d ≤ p ∧ q*(d+n) ≤ p * min n (d+1) := by
  constructor
  · intro h
    constructor
    · by_cases e : d = 0
      · simp [e]
      · have a := h _ (launch_good n 0) 1
        simpa [cost, launch, show ¬d ≤ 0 by omega] using a
    · have a := h _ (launch_good n d) (d+1)
      have b := h _ (launch_good n d) 0
      by_cases e : n ≤ d+1
      · rw [Nat.min_eq_left e]
        simpa [cost, launch] using b
      · rw [Nat.min_eq_right (by omega)]
        simpa [cost, launch, show ¬d+1 ≤ d by omega] using a
  · rintro ⟨h1,h2⟩ c hc s
    unfold cost
    have b := hc.2 0 d (Nat.zero_le _)
    have i := hc.1
    by_cases e : s = 0 ∨ d < s
    · apply Nat.le_trans (Nat.mul_le_mul_left q (Nat.add_le_add_left (show c d ≤ n by omega) d))
      exact Nat.le_trans h2 (Nat.mul_le_mul_left p (by rcases e with rfl|e <;> omega))
    · have m := hc.2 s d (by omega)
      have l : q ≤ p := Nat.le_trans (by simpa using Nat.mul_le_mul_left q (show 1 ≤ d by omega)) h1
      have u : p ≤ p*s := by simpa using Nat.mul_le_mul_left p (show 1 ≤ s by omega)
      rw [Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (Nat.le_trans h1 u) (Nat.mul_le_mul l m)

/-- The n=1 case is exceptional. Sleeping one period can double the bill. -/
theorem one_unit (p q : Nat) : Cap 1 0 p q ↔ q ≤ p := by
  rw [uninterrupted 1]
  simp

private theorem root_bounds {n k : Nat} (hn : 2 ≤ n)
    (a : k*k ≤ n) (b : n < (k+1)*(k+1)) :
    1 ≤ k ∧ k+1 ≤ n := by
  have h : 1 ≤ k := by
    by_cases e : 1 ≤ k
    · exact e
    have : k = 0 := by omega
    subst k
    omega
  have l : k+1 ≤ n := by
    by_cases e : k = 1
    · omega
    · have := Nat.mul_le_mul_left k (show 2 ≤ k by omega)
      omega
  exact ⟨h,l⟩

private theorem earlier (d n k : Nat) (h : d ≤ k) (hn : 1 ≤ n) :
    (k+n)*(d+1) ≤ (d+n)*(k+1) := by
  have a := Nat.mul_le_mul_right (n-1) h
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at a
  have := Nat.mul_le_mul_left d hn
  have := Nat.mul_le_mul_left k hn
  simp only [Nat.mul_one] at *
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm k d, Nat.mul_comm n d, Nat.mul_comm n k]
  omega

/-- Select the earlier of the two dates on a tie. -/
def date (n : Nat) :=
  let k := Nat.sqrt n
  if n = 1 then 0 else if k+n ≤ (k+1)*(k+1) then k else k+1

def numer (n : Nat) :=
  let k := Nat.sqrt n
  min (k+n) ((k+1)*(k+1))

theorem best_date {n : Nat} (hn : 2 ≤ n) :
    let k := Nat.sqrt n
    Cap n (date n) (numer n) (k+1) ∧ ∀ d p q, Cap n d p q → q * numer n ≤ p*(k+1) := by
  let k := Nat.sqrt n
  have a : k*k ≤ n := Nat.sqrt_le n
  have b : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  obtain ⟨_,hkn⟩ := root_bounds hn a b
  constructor
  · rw [uninterrupted]
    have e : date n = if k+n ≤ (k+1)*(k+1) then k else k+1 := by
      simp [date, k, show n ≠ 1 by omega]
    rw [e]
    change _ ≤ min (k+n) ((k+1)*(k+1)) ∧ _ ≤ min (k+n) ((k+1)*(k+1)) * _
    split
    next h =>
      rw [Nat.min_eq_left h, Nat.min_eq_right hkn]
      constructor
      · change (k+1)*k ≤ k+n
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · exact Nat.le_of_eq (Nat.mul_comm ..)
    next h =>
      rw [Nat.min_eq_right (by omega : (k+1)*(k+1) ≤ k+n)]
      refine ⟨Nat.le_refl _, ?_⟩
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have y : k+1+1 ≤ n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h
        omega
      rw [Nat.min_eq_right y, Nat.mul_add (k+1) (k+1) 1, Nat.mul_one]
      omega
  · intro d p q hc
    change q * min (k+n) ((k+1)*(k+1)) ≤ p*(k+1)
    obtain ⟨r,w⟩ := (uninterrupted n d p q).mp hc
    by_cases e : d ≤ k
    · apply Nat.le_trans (Nat.mul_le_mul_left q (Nat.min_le_left ..))
      rw [Nat.min_eq_right (by omega : d+1 ≤ n)] at w
      apply Nat.le_of_mul_le_mul_right (c := d+1) _ (by omega)
      calc
        _ = q * ((k+n)*(d+1)) := Nat.mul_assoc ..
        _ ≤ q * ((d+n)*(k+1)) := Nat.mul_le_mul_left q (earlier d n k e (by omega))
        _ = q * (d+n) * (k+1) := (Nat.mul_assoc ..).symm
        _ ≤ p * (d+1) * (k+1) := Nat.mul_le_mul_right _ w
        _ = _ := Nat.mul_right_comm ..
    · have u := Nat.mul_le_mul_left q (show k+1 ≤ d by omega)
      calc
        _ ≤ q*((k+1)*(k+1)) := Nat.mul_le_mul_left q (Nat.min_le_right ..)
        _ = q*(k+1)*(k+1) := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans u r)

theorem square_band (n : Nat) :
    let k := Nat.sqrt n
    k*(k+1) ≤ numer n ∧ numer n ≤ (k+1)*(k+1) := by
  let k := Nat.sqrt n
  have a : k*k ≤ n := Nat.sqrt_le n
  change k*(k+1) ≤ min (k+n) ((k+1)*(k+1)) ∧ _
  refine ⟨Nat.le_min.mpr ⟨?_,Nat.mul_le_mul_right _ (by omega)⟩,Nat.min_le_right ..⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem root_eq (n k : Nat) (l : k*k ≤ n) (u : n < (k+1)*(k+1)) :
    Nat.sqrt n = k := by
  have a := Nat.sqrt_le n
  have b := Nat.lt_succ_sqrt n
  rcases Nat.lt_trichotomy (Nat.sqrt n) k with h|h|h
  · have := Nat.mul_le_mul h h
    omega
  · exact h
  · have : (k+1)*(k+1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h h
    omega

theorem calendar :
    date 1 = 0 ∧ date 9 = 3 ∧ date 42 = 6 ∧ date 43 = 6 ∧ date 44 = 7 ∧
    numer 42 = 48 ∧ numer 43 = 49 ∧ numer 44 = 49 ∧ Cap 43 7 7 1 := by
  rw [uninterrupted]
  unfold date numer
  rw [root_eq 1 1 (by decide) (by decide), root_eq 9 3 (by decide) (by decide),
      root_eq 42 6 (by decide) (by decide), root_eq 43 6 (by decide) (by decide),
      root_eq 44 6 (by decide) (by decide)]
  decide
end Sleep
