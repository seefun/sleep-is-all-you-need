import Sleep.Examples
import Sleep.Scope

namespace Sleep
/-- The conjecture with an arbitrary observation budget. Natural-number
    inequalities encode rational guarantees. No limit, rounding of a price,
    or claim about the existence of an AI system is required. -/
theorem sleep_is_all_you_need {n : Nat} (hn : 0 < n) :
    (Online (alarm n) ∧
      ∀ c, Good n c → ∀ s, n * cost c (alarm n c) ≤ (2*n-1) * cost c s) ∧
    (∀ T, Online T → ∃ c, Good n c ∧ OneLaunch n c ∧ ∃ s,
      (2*n-1) * cost c s ≤ n * cost c (T c) ∧
      cost c s + (n-1) ≤ cost c (T c)) ∧
    (∀ b, (∃ P, Legal P ∧ Meets n b P) ↔ n ≤ 2^b) ∧
    (∀ p q, 0 < q → q ≤ p → ∀ b,
      (∃ P, Legal P ∧ covers p q n b P) ↔
      q*(2*n-1) ≤ p*n ∧ enough p q (horizon p q b) n) :=
  ⟨⟨online n, upper hn⟩, one_launch hn, newsletter hn,
    fun _ _ hq r => budget hn hq r⟩
end Sleep
