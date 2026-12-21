import Sleep.Budget
import Sleep.Fixed
import Sleep.Society
namespace Sleep

/-- The left limit at p/q of the furthest calendar. -/
def leftH (p q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (p * (leftH p q j + 1) - 1) / q

def Best (n b p q : Nat) :=
  (∃ P, Legal P ∧ covers p q n b P) ∧
  ∀ a d : Nat, 0 < d → d ≤ a → (∃ P, Legal P ∧ covers a d n b P) → d*p ≤ a*q

private theorem cheaper {p q a d x y : Nat} (e : a*q < d*p) (z : 0 < x)
    (h : d*y ≤ a*x) : q*y < p*x := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  calc
    _ = q*(d*y) := Nat.mul_left_comm ..
    _ ≤ q*(a*x) := Nat.mul_le_mul_left _ h
    _ = a*q*x := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ < d*p*x := Nat.mul_lt_mul_of_pos_right e z
    _ = _ := Nat.mul_assoc ..

theorem certify {n b p q : Nat} (hn : 0 < n) (hq : 0 < q) (r : q ≤ p)
    (lo : q*(2*n-1) ≤ p*n)
    (hi : enough p q (horizon p q b) n)
    (edge : p*n = q*(2*n-1) ∨ p*(leftH p q b+1) ≤ q*(leftH p q b+n)) :
    Best n b p q := by
  refine ⟨(budget hn hq r b).mpr ⟨lo,hi⟩, ?_⟩
  intro a d hd dr feas
  obtain ⟨u,v⟩ := (budget hn hd dr b).mp feas
  by_cases e : a*q < d*p
  · rcases edge with eq|l
    · have := cheaper e hn u
      omega
    · have limit (j : Nat) : horizon a d j ≤ leftH p q j := by
        induction j with
        | zero => exact Nat.le_refl _
        | succ j ih =>
          have a1 : d * horizon a d (j+1) ≤ a * (leftH p q j + 1) := by
            rw [Nat.mul_comm,horizon]
            exact Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left _ (by omega))
          have := cheaper e (by omega) a1
          rw [leftH, Nat.le_div_iff_mul_le hq,Nat.mul_comm]
          omega
      have v' : enough a d (leftH p q b) n := later dr (limit b) v (Nat.le_refl _)
      have := cheaper e (by omega) v'
      omega
  · omega

theorem forty_two :
    Best 42 0 42 1 ∧ Best 42 1 48 7 ∧ Best 42 2 56 15 ∧ Best 42 3 8 3 ∧
    Best 42 4 76 35 ∧ Best 42 5 2 1 ∧ Best 42 6 83 42 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply certify <;> first | decide | unfold enough; decide

def archive (i : Nat) := if i ≤ 1 then 9 else if i = 2 then 7 else
  if i = 3 then 6 else if i = 4 then 3 else 0

theorem archive_bill :
    Good 9 archive ∧ alarm 9 archive = 4 ∧ cost archive 4 = 7 ∧
    cost archive 0 = 9 ∧ cost archive 5 = 5 ∧ (∀ s, 5 ≤ cost archive s) ∧
    visits archive 4 = 5 := by
  refine ⟨⟨rfl,?_⟩,by decide,by decide,by decide,by decide,?_,by decide⟩
  · intro i j h
    unfold archive
    repeat' first | split | omega
  · intro s
    unfold cost archive
    repeat' first | split | omega

/-- Actual dates in the final column of Table 2, excluding the initial quote. -/
def appointments (p q b : Nat) := (List.range b).map (fun i => policy p q (flat 42) (i+1))

theorem table_two :
    appointments 42 1 0 = [] ∧
    appointments 48 7 1 = [6] ∧
    appointments 56 15 2 = [3,14] ∧
    appointments 8 3 3 = [2,8,24] ∧
    appointments 76 35 4 = [2,6,15,34] ∧
    appointments 2 1 5 = [2,6,14,30,41] ∧
    appointments 83 42 6 = [1,3,7,15,31,41] ∧
    (List.range 7).map (visits (flat 42)) = [0,1,3,7,15,31,41] := by
  decide

theorem table_one :
    Cap 42 6 48 7 ∧ Cap 42 7 7 1 ∧ Cap 43 6 7 1 ∧ Cap 43 7 7 1 ∧
    Cap 44 6 50 7 ∧ Cap 44 7 7 1 := by
  simp only [uninterrupted]
  decide

/-- Losing an old quote makes a finite competitive bound impossible for a
    policy that waits on the initial quote of two. -/
def withdrawn (m : Nat) (t : Nat) := if t = 0 then 2 else m

theorem retention (m : Nat) (h : 2 < m) :
    cost (withdrawn m) 0 = 2 ∧ (∀ t, 0 < t → m+1 ≤ cost (withdrawn m) t) ∧
    ¬ Good 2 (withdrawn m) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    simp [cost,withdrawn,Nat.ne_of_gt ht]
    omega
  · intro good
    have := good.2 0 1 (by decide)
    change m ≤ 2 at this
    omega

/-- Table 1 lists every date attaining each optimal guarantee, including the tie. -/
theorem table_one_dates (d : Nat) :
    (Cap 42 d 48 7 ↔ d = 6) ∧ (Cap 43 d 7 1 ↔ d = 6 ∨ d = 7) ∧
    (Cap 44 d 7 1 ↔ d = 7) := by
  simp only [uninterrupted]
  omega

/-- Both numerical horizon columns, which need not be actual dates. -/
theorem table_two_horizons :
    [(42,1,0), (48,7,1), (56,15,2), (8,3,3), (76,35,4), (2,1,5), (83,42,6)].map
      (fun (p, q, b) => (horizon p q b, leftH p q b)) =
      [(0,0), (6,6), (14,14), (24,21), (34,34), (62,31), (63,63)] := by
  decide

/-- In Table 3 the fourth return is only padding. The third already starts work. -/
theorem archive_calendar :
    (List.range 6).map (cost archive) = [9,10,9,9,7,5] ∧
    (List.range 5).map (visits archive) = [0,1,3,5,5] := by
  decide

/-- Without retention, no finite multiplicative guarantee survives for
    this clock. An arbitrary natural number K is enough to show unboundedness. -/
theorem loss_without_retention (K : Nat) :
    ∃ m, 2 < m ∧ ¬Good 2 (withdrawn m) ∧
      K * cost (withdrawn m) 0 < cost (withdrawn m) (alarm 2 (withdrawn m)) := by
  let m := 2*K + 3
  have hi : 2 < m := by omega
  obtain ⟨now, laterCost, bad⟩ := retention m hi
  have wake : alarm 2 (withdrawn m) = 1 := rfl
  refine ⟨m, hi, bad, ?_⟩
  rw [now, wake]
  have := laterCost 1 (by decide)
  omega
end Sleep
