import Sleep.News
namespace Sleep
/-! Exact feasibility at an arbitrary rational target p/q. -/

def covers (p q n b : Nat) (P : Plan) :=
  ∀ c, Good n c → ∀ s, q * cost c (P c b) ≤ p * cost c s

def horizon (p q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => p * (horizon p q j + 1) / q

def enough (p q t x : Nat) := q * (t+x) ≤ p * (t+1)

theorem later {p q t u x y : Nat} (r : q ≤ p) (a : t ≤ u)
    (e : enough p q t x) (d : y ≤ x) : enough p q u y := by
  have h := Nat.mul_le_mul r (Nat.le_refl (u-t))
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have := Nat.mul_le_mul_left p a
  have := Nat.mul_le_mul_left q a
  have := Nat.mul_le_mul_left q d
  unfold enough at *
  simp only [Nat.mul_add] at *
  omega

private theorem universal {n p q : Nat} (hn : 0 < n)
    (l : q*(2*n-1) ≤ p*n) {A B : Nat} (u : A < 2*B) (v : A < 2*n) :
    q*A ≤ p*B := by
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(q*A) = q*(n*A) := Nat.mul_left_comm ..
    _ ≤ q*((2*n-1)*B) := Nat.mul_le_mul_left _ (convert_bound u v)
    _ = q*(2*n-1)*B := (Nat.mul_assoc ..).symm
    _ ≤ p*n*B := Nat.mul_le_mul_right _ l
    _ = n*(p*B) := by rw [Nat.mul_comm p n, Nat.mul_assoc]

private theorem forced {n b p q : Nat} (hn : 0 < n) (hq : 0 < q) (r : q ≤ p)
    {P : Plan} (l : Legal P) (h : covers p q n b P) :
    q*(2*n-1) ≤ p*n ∧ enough p q (horizon p q b) n := by
  constructor
  · obtain ⟨c,g,_,s,w,_⟩ := one_launch hn _ (terminal_online l b)
    apply Nat.le_of_mul_le_mul_right _ (positive hn g s)
    calc
      _ = q*((2*n-1)*cost c s) := Nat.mul_assoc ..
      _ ≤ q*(n*cost c (P c b)) := Nat.mul_le_mul_left q w
      _ = n*(q*cost c (P c b)) := Nat.mul_left_comm ..
      _ ≤ n*(p*cost c s) := Nat.mul_le_mul_left _ (h c g s)
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm n p]
  · have step (i : Nat) (e : i < b) : P (flat n) (i+1) ≤ p*(P (flat n) i+1)/q := by
      let u := P (flat n) i
      let c := launch n u
      have eq : P (flat n) (i+1) = P c (i+1) :=
        l.2.2 _ _ _ (fun _ hr => (ite_eq_left hr).symm)
      have m : P c (i+1) ≤ P c b := forward l c e
      have w := h c (launch_good n u) (u+1)
      have z : c (u+1) = 0 := by simp [c, launch, show ¬u+1 ≤ u by omega]
      unfold cost at w
      rw [z, Nat.add_zero] at w
      rw [eq, Nat.le_div_iff_mul_le hq, Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left q (by omega)) w
    have bound (j : Nat) (hj : j ≤ b) : P (flat n) j ≤ horizon p q j := by
      induction j with
      | zero => simp [l.1,horizon]
      | succ i ih =>
        rw [horizon]
        exact Nat.le_trans (step i hj) (Nat.div_le_div_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ih (by omega)) 1)))
    let u := P (flat n) b
    let c := launch n u
    have eq : P c b = u := terminal_online l b (flat n) c
      (fun r hr => (ite_eq_left (show r ≤ u from hr)).symm)
    have w := h c (launch_good n u) (u+1)
    have z : c (u+1) = 0 := by simp [c, launch, show ¬u+1 ≤ u by omega]
    have y : c u = n := by simp [c, launch]
    unfold cost at w
    rw [eq,z,y,Nat.add_zero] at w
    exact later r (bound b (Nat.le_refl _)) w (Nat.le_refl _)

/-- The max makes the rule total on arbitrary inputs, including invalid offers. -/
def advance (p q t x : Nat) :=
  if q*(t+x) ≤ p*(t+1) then t else max t (min (p*(t+1)/q) (x-1))

def policy (p q : Nat) (c : Path) : Nat → Nat
  | 0 => 0
  | i+1 => advance p q (policy p q c i) (c (policy p q c i))

theorem policy_legal (p q : Nat) : Legal (policy p q) := by
  have m (c : Path) (i : Nat) : policy p q c i ≤ policy p q c (i+1) := by
    rw [policy]
    unfold advance
    split <;> omega
  refine ⟨fun _ => rfl, m, ?_⟩
  intro c d i
  induction i with
  | zero =>
    intro h
    change advance p q 0 (c 0) = advance p q 0 (d 0)
    rw [h 0 (Nat.le_refl _)]
  | succ i ih =>
    intro h
    have e := ih (fun r hr => h r (Nat.le_trans hr (m c i)))
    simp only [policy] at e ⊢
    rw [← e]
    exact congrArg (advance p q _) (h _ (Nat.le_refl _))

private theorem arrives {n p q : Nat} (hn : 0 < n) (hq : 0 < q) (r : q ≤ p)
    (base : q*(2*n-1) ≤ p*n) {c : Path} (g : Good n c) (b : Nat) :
    let t := policy p q c b
    (enough p q t (c t) ∨ t = horizon p q b) ∧
    (t = 0 ∨ ∃ i, i < t ∧ q*t ≤ p*(i+1) ∧ t+1 ≤ c i) := by
  induction b with
  | zero => exact ⟨Or.inr rfl, Or.inl rfl⟩
  | succ j ih =>
    let i := policy p q c j
    have u : c i ≤ n := Nat.le_trans (g.2 0 i (by omega)) (Nat.le_of_eq g.1)
    dsimp only
    rw [policy]
    by_cases e : enough p q i (c i)
    · have a : advance p q i (c i) = i := ite_eq_left e
      rw [show advance p q (policy p q c j) (c (policy p q c j)) = i from a]
      exact ⟨Or.inl e, ih.2⟩
    have hi : i = horizon p q j := ih.1.resolve_left e
    have z : i+1 < c i := by
      by_cases f : i+1 < c i
      · exact f
      apply False.elim
      apply e
      by_cases a : i < n
      · exact universal hn base (by omega) (by omega)
      · have b0 : enough p q (n-1) n := universal hn base (by omega) (by omega)
        exact later r (by omega) b0 u
    have f : i+1 ≤ p*(i+1)/q := by
      rw [Nat.le_div_iff_mul_le hq,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ r
    let t := min (p*(i+1)/q) (c i-1)
    have a : advance p q i (c i) = t := by
      unfold enough at e
      unfold advance
      rw [ite_eq_right e, Nat.max_eq_right (by omega)]
    rw [show advance p q (policy p q c j) (c (policy p q c j)) = t from a]
    constructor
    · by_cases h : t = c i-1
      · have v : c t ≤ c i := g.2 i t (by omega)
        left
        exact universal hn base (by omega) (by omega)
      · right
        rw [horizon, ← hi]
        omega
    · have w : t*q ≤ p*(i+1) := (Nat.le_div_iff_mul_le hq).mp (Nat.min_le_left ..)
      exact Or.inr ⟨i, by omega, by rw [Nat.mul_comm]; exact w, by omega⟩

theorem budget {n p q : Nat} (hn : 0 < n) (hq : 0 < q) (r : q ≤ p) (b : Nat) :
    (∃ P, Legal P ∧ covers p q n b P) ↔
      q*(2*n-1) ≤ p*n ∧ enough p q (horizon p q b) n := by
  constructor
  · rintro ⟨P,l,h⟩
    exact forced hn hq r l h
  · rintro ⟨base,h⟩
    refine ⟨policy p q, policy_legal p q, ?_⟩
    intro c g s
    let t := policy p q c b
    obtain ⟨a,z⟩ := arrives hn hq r base g b
    have v : c t ≤ n := Nat.le_trans (g.2 0 t (by omega)) (Nat.le_of_eq g.1)
    have w : enough p q t (c t) := a.elim id (fun e => later r (Nat.le_of_eq e.symm) h v)
    change q*(t+c t) ≤ p*(s+c s)
    by_cases hs : t < s
    · exact Nat.le_trans w (Nat.mul_le_mul_left p (by omega))
    rcases z with eq|⟨i,hi,cap,old⟩
    · have e : s = t := by omega
      rw [e]
      exact Nat.mul_le_mul_right _ r
    · by_cases before : s ≤ i
      · have := g.2 s i before
        have := g.2 i t (by omega)
        have := g.2 0 i (by omega)
        have := g.1
        exact universal hn base (by omega) (by omega)
      · rw [Nat.mul_add,Nat.mul_add]
        exact Nat.add_le_add (Nat.le_trans cap (Nat.mul_le_mul_left p (by omega)))
          (Nat.mul_le_mul r (g.2 s t (by omega)))
end Sleep
