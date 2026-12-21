import Std
namespace Sleep
abbrev Path := Nat → Nat
def Good (n : Nat) (c : Path) := c 0 = n ∧ ∀ i j, i ≤ j → c j ≤ c i
/-- A stopping rule cannot distinguish paths that agree through its stopping time. -/
def Online (T : Path → Nat) := ∀ c d : Path, (∀ i, i ≤ T c → c i = d i) → T d = T c
def cost (c : Path) (t : Nat) := t + c t

/-- First time satisfying the test, truncated at k. -/
def ring (c : Path) : Nat → Nat
  | 0 => 0
  | k+1 => if c (ring c k) ≤ ring c k + 1 then ring c k else k+1

theorem spec (c : Path) (k : Nat) :
    ring c k ≤ k ∧ (ring c k = k ∨ c (ring c k) ≤ ring c k + 1) ∧
    ∀ i, i < ring c k → i+1 < c i := by
  induction k with
  | zero => simp [ring]
  | succ k ih =>
    rw [ring]
    split
    · exact ⟨by omega, Or.inr (by assumption), ih.2.2⟩
    · rename_i no
      have e : ring c k = k := by omega
      rw [e] at no
      refine ⟨by omega, Or.inl rfl, ?_⟩
      intro i hi
      by_cases h : i = k
      · subst i; omega
      · exact ih.2.2 i (by omega)

def alarm (n : Nat) (c : Path) := ring c (n-1)
theorem online (n : Nat) : Online (alarm n) := by
  intro c d he
  unfold alarm at *
  have a := spec c (n-1)
  have b := spec d (n-1)
  by_cases h : ring d (n-1) < ring c (n-1)
  · have := a.2.2 _ h
    have := he (ring d (n-1)) (by omega)
    omega
  by_cases g : ring c (n-1) < ring d (n-1)
  · have := b.2.2 _ g
    have := he _ (Nat.le_refl _)
    omega
  omega

theorem upper {n : Nat} (hn : 0 < n) (c : Path) (hc : Good n c) (s : Nat) :
    n * cost c (alarm n c) ≤ (2*n-1) * cost c s := by
  let t := alarm n c
  have a : t ≤ n-1 ∧ (t = n-1 ∨ c t ≤ t+1) ∧
      ∀ i, i < t → i+1 < c i := spec c (n-1)
  have init := hc.1
  have bound := hc.2 0 t (Nat.zero_le _)
  have wake : c t ≤ t+1 := by omega
  change n * (t + c t) ≤ (2*n-1) * (s + c s)
  by_cases easy : t + c t ≤ s + c s
  · exact Nat.mul_le_mul (by omega) easy
  have low : t+1 ≤ s + c s := by
    by_cases h : s < t
    · have := a.2.2 (t-1) (by omega)
      have := hc.2 s (t-1) (by omega)
      omega
    by_cases hst : s = t
    · subst s; omega
    omega
  have h1 := Nat.mul_le_mul_left n (show t + c t ≤ (t+1)+(t+1)-1 by omega)
  rw [Nat.mul_sub, Nat.mul_add n (t+1) (t+1), Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_left (2*n-1) low
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc] at h2
  omega

/-- All jobs cost at least one unit including delay. -/
theorem positive {n : Nat} (hn : 0 < n) {c : Path} (hc : Good n c) (s : Nat) :
    0 < cost c s := by
  cases s with
  | zero => simp [cost, hc.1, hn]
  | succ => unfold cost; omega

theorem minimum (c : Path) : ∃ s, ∀ r, cost c s ≤ cost c r := by
  suffices ∀ k, (∃ s, cost c s = k) → ∃ s, ∀ r, cost c s ≤ cost c r from
    this _ ⟨0, rfl⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨s, hs⟩
    by_cases h : ∀ r, cost c s ≤ cost c r
    · exact ⟨s,h⟩
    · obtain ⟨r,hr⟩ := Classical.not_forall.mp h
      exact ih (cost c r) (by omega) ⟨r,rfl⟩

theorem first_ring {n : Nat} (hn : 0 < n) {c : Path} (hc : Good n c) :
    let t := alarm n c
    t ≤ n-1 ∧ c t ≤ t+1 ∧ ∀ i, i < t → i+1 < c i := by
  have h := spec c (n-1)
  have := hc.1
  have := hc.2 0 (ring c (n-1)) (Nat.zero_le _)
  exact ⟨h.1, by unfold alarm; omega, h.2.2⟩

def flat (n : Nat) : Path := fun _ => n
/-- A launch immediately after date u. -/
def launch (n u : Nat) : Path := fun i => if i ≤ u then n else 0
def OneLaunch (n : Nat) (c : Path) := c = flat n ∨ ∃ u, c = launch n u

theorem launch_good (n u : Nat) : Good n (launch n u) := by
  refine ⟨by simp [launch], ?_⟩
  intro i j hij
  unfold launch
  split <;> split <;> omega

/-- One and the same path and comparison date witness both lower bounds. -/
theorem one_launch {n : Nat} (hn : 0 < n) (T : Path → Nat) (on : Online T) :
    ∃ c : Path, Good n c ∧ OneLaunch n c ∧ ∃ s,
      (2*n-1) * cost c s ≤ n * cost c (T c) ∧
      cost c s + (n-1) ≤ cost c (T c) := by
  let u := T (flat n)
  by_cases h : n-1 ≤ u
  · refine ⟨flat n, ⟨rfl, fun _ _ _ => Nat.le_refl _⟩, Or.inl rfl, 0, ?_, ?_⟩
    · change (2*n-1) * (0+n) ≤ n * (u+n)
      rw [Nat.zero_add, Nat.mul_comm (2*n-1)]
      exact Nat.mul_le_mul_left n (by omega)
    · change 0+n+(n-1) ≤ u+n
      omega
  have eq : T (launch n u) = u := by
    apply on (flat n) (launch n u)
    intro i hi
    exact (ite_eq_left (show i ≤ u from hi)).symm
  refine ⟨launch n u, launch_good n u, Or.inr ⟨u,rfl⟩, u+1, ?_⟩
  rw [eq]
  simp only [cost, launch, ite_eq_left (Nat.le_refl u),
    ite_eq_right (show ¬u+1 ≤ u by omega), Nat.add_zero]
  have h1 := Nat.mul_le_mul_left (n-1) (show u+1 ≤ n by omega)
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h1
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_add n u n]
  omega

theorem great_sleep {n : Nat} (hn : 0 < n) :
    Online (alarm n) ∧
    (∀ c : Path, Good n c → ∀ s, n * cost c (alarm n c) ≤ (2*n-1) * cost c s) ∧
    (∀ T : Path → Nat, Online T →
      ∃ c : Path, Good n c ∧ ∃ s, (2*n-1) * cost c s ≤ n * cost c (T c)) := by
  refine ⟨online n, upper hn, ?_⟩
  intro T ht
  obtain ⟨c,g,_,s,h,_⟩ := one_launch hn T ht
  exact ⟨c,g,s,h⟩

theorem additive {n : Nat} (hn : 0 < n) :
    Online (fun _ => 0) ∧
    (∀ c : Path, Good n c → ∀ s, cost c 0 ≤ cost c s + (n-1) ∧
       cost c (alarm n c) ≤ cost c s + (n-1)) ∧
    (∀ T : Path → Nat, Online T →
      ∃ c : Path, Good n c ∧ ∃ s, cost c s + (n-1) ≤ cost c (T c)) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro c hc s
    have := positive hn hc s
    have h0 : cost c 0 = n := by simp [cost, hc.1]
    refine ⟨by omega, ?_⟩
    have h := first_ring hn hc
    let t := alarm n c
    change t + c t ≤ s + c s + (n-1)
    have ht : t ≤ n-1 := h.1
    by_cases e : s ≤ t
    · have := hc.2 s t e
      omega
    · have := hc.2 0 t (Nat.zero_le _)
      have := hc.1
      omega
  · intro T ht
    obtain ⟨c,g,_,s,_,h⟩ := one_launch hn T ht
    exact ⟨c,g,s,h⟩

/-- The director appointed at i acts now iff the restarted clock rings at zero. -/
def resetNow (c : Path) (i : Nat) := alarm (c i) (fun j => c (i+j)) = 0

theorem succession {n : Nat} (hn : 1 < n) (i : Nat) : ¬resetNow (flat n) i := by
  have h := (first_ring (n := n) (by omega) (c := flat n)
    ⟨rfl, fun _ _ _ => Nat.le_refl _⟩).2.1
  change n ≤ alarm n (flat n) + 1 at h
  change ¬ alarm n (flat n) = 0
  omega

end Sleep
