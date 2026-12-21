import Sleep.Budget

/-! Match the quantifiers in Sections 3, 5 and 6. The internal algorithms are
total on all inputs. These results also apply to competitors required to
behave online only on admissible histories and only up to their last visit. -/

namespace Sleep

def OnlineOn (n : Nat) (T : Path → Nat) : Prop :=
  ∀ c d, Good n c → Good n d → (∀ i, i ≤ T c → c i = d i) → T d = T c

def LegalThrough (n b : Nat) (P : Plan) : Prop :=
  (∀ c, Good n c → P c 0 = 0) ∧
  (∀ c, Good n c → ∀ i, i < b → P c i ≤ P c (i+1)) ∧
  ∀ c d, Good n c → Good n d → ∀ i, i < b →
    (∀ r, r ≤ P c i → c r = d r) → P c (i+1) = P d (i+1)

/-- Extend a quote history causally by retaining the lowest offer seen so far. -/
private def retain (n : Nat) (c : Path) : Path
  | 0 => n
  | i+1 => min (retain n c i) (c (i+1))

private theorem retained (n : Nat) (c : Path) : Good n (retain n c) := by
  refine ⟨rfl, ?_⟩
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (Nat.min_le_left ..) ih

private theorem unchanged {n : Nat} {c : Path} (g : Good n c) : retain n c = c := by
  funext i
  induction i with
  | zero => exact g.1.symm
  | succ i ih =>
    rw [retain, ih, Nat.min_eq_right (g.2 i (i+1) (by omega))]

private theorem same_prefix {n t : Nat} {c d : Path}
    (h : ∀ i, i ≤ t → c i = d i) :
    ∀ i, i ≤ t → retain n c i = retain n d i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih => rw [retain, retain, ih (by omega), h _ hi]

/-- The lower bounds need no behavior on histories outside the model. -/
theorem one_launch_on {n : Nat} (hn : 0 < n) (T : Path → Nat) (h : OnlineOn n T) :
    ∃ c : Path, Good n c ∧ OneLaunch n c ∧ ∃ s,
      (2*n-1)*cost c s ≤ n*cost c (T c) ∧ cost c s + (n-1) ≤ cost c (T c) := by
  have hol : Online (fun c => T (retain n c)) :=
    fun c d e => h _ _ (retained n c) (retained n d) (same_prefix e)
  obtain ⟨c, g, w, s, a⟩ := one_launch hn _ hol
  exact ⟨c, g, w, s, by simpa only [unchanged g] using a⟩

/-- Restrict a total plan, or extend a finite one by repeating its last date.
    Any property of the terminal date on admissible paths is preserved. -/
theorem finite_plan {n b : Nat} (R : Path → Nat → Prop) :
    (∃ P, LegalThrough n b P ∧ ∀ c, Good n c → R c (P c b)) ↔
    (∃ P, Legal P ∧ ∀ c, Good n c → R c (P c b)) := by
  constructor
  · rintro ⟨P, legal, meets⟩
    let Q : Plan := fun c i => P (retain n c) (min i b)
    refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro c
      simpa [Q] using legal.1 _ (retained n c)
    · intro c i
      by_cases hi : i < b
      · simpa [Q, Nat.min_eq_left (show i ≤ b by omega), Nat.min_eq_left hi]
          using legal.2.1 _ (retained n c) i hi
      · simp [Q, Nat.min_eq_right (show b ≤ i by omega),
          Nat.min_eq_right (show b ≤ i+1 by omega)]
    · intro c d i e
      by_cases hi : i < b
      · have h := legal.2.2 _ _ (retained n c) (retained n d) i hi
          (same_prefix (by simpa [Q, Nat.min_eq_left (Nat.le_of_lt hi)] using e))
        simpa [Q, Nat.min_eq_left hi] using h
      -- After the budget runs out, agreement at the last date suffices:
      -- it includes the history at the time the last visit was booked.
      simp only [Q, Nat.min_eq_right (show b ≤ i by omega),
        Nat.min_eq_right (show b ≤ i+1 by omega)] at e ⊢
      cases b with
      | zero => rw [legal.1 _ (retained n c), legal.1 _ (retained n d)]
      | succ j =>
        have step := legal.2.1 _ (retained n c) j (Nat.lt_succ_self j)
        exact legal.2.2 _ _ (retained n c) (retained n d) j (Nat.lt_succ_self j)
          (same_prefix (fun r hr => e r (Nat.le_trans hr step)))
    · intro c g
      simpa [Q, unchanged g] using meets c g
  · rintro ⟨P, legal, meets⟩
    exact ⟨P, ⟨fun c _ => legal.1 c, fun c _ i _ => legal.2.1 c i,
      fun c d _ _ i _ => legal.2.2 c d i⟩, meets⟩

/-- The sharp ratio with the finite visit convention of the paper. -/
theorem finite_newsletter {n : Nat} (hn : 0 < n) (b : Nat) :
    (∃ P, LegalThrough n b P ∧ Meets n b P) ↔ n ≤ 2^b :=
  (finite_plan (n := n) (b := b) (fun c t => ∀ s, n*cost c t ≤ (2*n-1)*cost c s)).trans
    (newsletter hn b)

/-- The exact subscription criterion with that same convention. -/
theorem finite_budget {n p q : Nat} (hn : 0 < n) (hq : 0 < q) (r : q ≤ p) (b : Nat) :
    (∃ P, LegalThrough n b P ∧ covers p q n b P) ↔
      q*(2*n-1) ≤ p*n ∧ enough p q (horizon p q b) n :=
  (finite_plan (n := n) (b := b) (fun c t => ∀ s, q*cost c t ≤ p*cost c s)).trans
    (budget hn hq r b)

/-- Ceiling of log base two, computed without real numbers. -/
def minVisits (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem least_visits {n : Nat} (hn : 0 < n) (b : Nat) :
    (∃ P, LegalThrough n b P ∧ Meets n b P) ↔ minVisits n ≤ b := by
  rw [finite_newsletter hn, minVisits]
  split
  · have : 0 < 2^b := Nat.pow_pos (by decide)
    omega
  · rw [Nat.add_one_le_iff, Nat.log2_lt (by omega)]
    omega

/-- Both optimality statements against an actual minimum, including the
    additive upper bound. One path witnesses both lower bounds. -/
theorem optimal_clock {n : Nat} (hn : 0 < n) :
    OnlineOn n (alarm n) ∧
    (∀ c, Good n c → ∃ s, (∀ r, cost c s ≤ cost c r) ∧
      n * cost c (alarm n c) ≤ (2*n-1) * cost c s ∧
      cost c (alarm n c) ≤ cost c s + (n-1)) ∧
    (∀ T, OnlineOn n T → ∃ c, Good n c ∧ OneLaunch n c ∧ ∃ s,
      (∀ r, cost c s ≤ cost c r) ∧
      (2*n-1) * cost c s ≤ n * cost c (T c) ∧
      cost c s + (n-1) ≤ cost c (T c)) := by
  refine ⟨fun c d _ _ => online n c d, ?_, ?_⟩
  · intro c g
    obtain ⟨s, best⟩ := minimum c
    exact ⟨s, best, upper hn c g s, ((additive hn).2.1 c g s).2⟩
  · intro T h
    obtain ⟨c, g, w, t, a, b⟩ := one_launch_on hn T h
    obtain ⟨s, best⟩ := minimum c
    exact ⟨c, g, w, s, best, Nat.le_trans (Nat.mul_le_mul_left _ (best t)) a,
      Nat.le_trans (Nat.add_le_add_right (best t) _) b⟩

end Sleep
