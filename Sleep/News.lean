import Sleep.Clock
namespace Sleep

/-- At each visit choose the next visit. A rule may even consult all earlier quotes.
    Repeating a date is allowed, so an early commitment can be padded for free. -/
abbrev Plan := Path → Nat → Nat
def Legal (P : Plan) :=
  (∀ c, P c 0 = 0) ∧ (∀ c i, P c i ≤ P c (i+1)) ∧
  ∀ c d : Path, ∀ i, (∀ r, r ≤ P c i → c r = d r) → P c (i+1) = P d (i+1)

def Meets (n b : Nat) (P : Plan) :=
  ∀ c, Good n c → ∀ s, n * cost c (P c b) ≤ (2*n-1)*cost c s

theorem forward {P : Plan} (h : Legal P) (c : Path) {i j : Nat} (e : i ≤ j) :
    P c i ≤ P c j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h.2.1 c _)

theorem terminal_online {P : Plan} (h : Legal P) (b : Nat) :
    Online (fun c => P c b) := by
  intro c d e
  cases b with
  | zero => simp [h.1]
  | succ i =>
    exact (h.2.2 c d i fun r hr => e r (Nat.le_trans hr (h.2.1 c i))).symm

/-- A strict integer doubling bound on both scales gives the exact ratio. -/
theorem convert_bound {A B n : Nat} (u : A < 2*B) (v : A < 2*n) :
    n*A ≤ (2*n-1)*B := by
  by_cases h : n ≤ B
  · rw [Nat.mul_comm n A]
    exact Nat.mul_le_mul (by omega) h
  · have t := Nat.mul_le_mul_left n (show A ≤ 2*B-1 by omega)
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm n 2 B] at t
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    omega

private theorem strict {A B n : Nat} (hn : 0 < n) (hb : 0 < B)
    (h : n*A ≤ (2*n-1)*B) : A < 2*B := by
  have g := Nat.mul_lt_mul_of_pos_right (show 2*n-1 < 2*n by omega) hb
  rw [Nat.mul_assoc, ← Nat.mul_left_comm n 2 B] at g
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h g)

/-- Only the current quote and date enter this policy. -/
def nextVisit (c : Path) (t : Nat) :=
  if c t ≤ t+1 then t else min (2*t+1) (c t-1)
def visits (c : Path) : Nat → Nat
  | 0 => 0
  | i+1 => nextVisit c (visits c i)

theorem legal_visits : Legal visits := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro c i
    rw [visits]
    unfold nextVisit
    split <;> omega
  · intro c d i
    induction i with
    | zero =>
      intro h
      change nextVisit c 0 = nextVisit d 0
      unfold nextVisit
      rw [h 0 (Nat.le_refl _)]
    | succ i ih =>
      intro h
      have e : visits c i ≤ visits c (i+1) := by
        rw [visits]
        unfold nextVisit
        split <;> omega
      have a := ih (fun r hr => h r (Nat.le_trans hr e))
      change nextVisit c (visits c (i+1)) = nextVisit d (visits d (i+1))
      rw [← a]
      unfold nextVisit
      rw [h _ (Nat.le_refl _)]

theorem growth {n : Nat} {c : Path} (g : Good n c) (b : Nat) :
    c (visits c b) ≤ visits c b + 1 ∨ 2^b ≤ visits c b + 1 := by
  induction b with
  | zero => right; simp [visits]
  | succ i ih =>
    rw [visits, Nat.pow_succ]
    unfold nextVisit
    split
    · left; assumption
    next h =>
      by_cases l : 2 * visits c i + 1 ≤ c (visits c i)-1
      · rw [Nat.min_eq_left l]
        right; omega
      · rw [Nat.min_eq_right (by omega)]
        left
        have := g.2 (visits c i) (c (visits c i)-1) (by omega)
        omega

/-- Record only the last strictly earlier visit. -/
private theorem last_visit (c : Path) (b : Nat) :
    let t := visits c b
    t = 0 ∨ ∃ i, i < t ∧ t ≤ 2*i+1 ∧ t+1 ≤ c i := by
  induction b with
  | zero => exact Or.inl rfl
  | succ j ih =>
    dsimp only
    rw [visits]
    unfold nextVisit
    split
    · exact ih
    · exact Or.inr ⟨visits c j, by omega, by omega, by omega⟩

theorem sufficient {n b : Nat} (hn : 0 < n) (h : n ≤ 2^b) :
    Meets n b visits := by
  intro c g s
  let t := visits c b
  have h0 := g.1
  have u : c t ≤ t+1 := by
    have ag : c t ≤ t+1 ∨ 2^b ≤ t+1 := growth g b
    have := g.2 0 t (by omega)
    omega
  have l : t = 0 ∨ ∃ i, i < t ∧ t ≤ 2*i+1 ∧ t+1 ≤ c i := last_visit c b
  have v : t+1 ≤ n := by
    rcases l with e|⟨i,_,_,hi⟩
    · omega
    · have := g.2 0 i (by omega)
      omega
  change n*(t+c t) ≤ (2*n-1)*(s+c s)
  apply convert_bound _ (by omega)
  rcases l with e|⟨i,_,hi,hc⟩
  · have := positive hn g s
    unfold cost at this
    omega
  · by_cases a : s ≤ i
    · have := g.2 s i a
      omega
    · by_cases z : s ≤ t
      · have := g.2 s t z
        omega
      · omega

private theorem gap {P : Plan} (l : Legal P) {n b : Nat} (hn : 0 < n)
    (h : Meets n b P) (i : Nat) (e : i < b) :
    P (flat n) (i+1) ≤ 2 * P (flat n) i + 1 := by
  let u := P (flat n) i
  let c := launch n u
  have eq : P (flat n) (i+1) = P c (i+1) := by
    apply l.2.2
    intro r hr
    exact (ite_eq_left (show r ≤ u from hr)).symm
  have a : P c (i+1) ≤ P c b := forward l c e
  have g : Good n c := launch_good n u
  have w := strict hn (positive hn g (u+1)) (h c g (u+1))
  have z : c (u+1) = 0 := by simp [c, launch, show ¬u+1 ≤ u by omega]
  unfold cost at w
  rw [z] at w
  rw [eq]
  change P c (i+1) ≤ 2*u+1
  omega

theorem necessary {n b : Nat} (hn : 0 < n) {P : Plan} (l : Legal P)
    (h : Meets n b P) : n ≤ 2^b := by
  let u := P (flat n) b
  have lower : n ≤ u+1 := by
    let c := launch n u
    have g : Good n c := launch_good n u
    have eq : P c b = u := terminal_online l b (flat n) c
      (fun r hr => (ite_eq_left (show r ≤ u from hr)).symm)
    have w := strict hn (positive hn g (u+1)) (h c g (u+1))
    have z : c (u+1) = 0 := by simp [c, launch, show ¬u+1 ≤ u by omega]
    have y : c u = n := by simp [c, launch]
    unfold cost at w
    rw [eq,z,y] at w
    omega
  have bound (j : Nat) (hj : j ≤ b) : P (flat n) j + 1 ≤ 2^j := by
    induction j with
    | zero => simp [l.1]
    | succ i ih =>
      have := ih (by omega)
      have := gap l hn h i hj
      rw [Nat.pow_succ]
      omega
  exact Nat.le_trans lower (bound b (Nat.le_refl b))

theorem newsletter {n : Nat} (hn : 0 < n) (b : Nat) :
    (∃ P, Legal P ∧ Meets n b P) ↔ n ≤ 2^b := by
  constructor
  · rintro ⟨P,l,h⟩
    exact necessary hn l h
  · intro h
    exact ⟨visits,legal_visits,sufficient hn h⟩

end Sleep
