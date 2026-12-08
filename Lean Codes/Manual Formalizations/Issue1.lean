variable (P1 P2 R3 R4 R5 R6 R7 : Prop)

theorem fiqh_reasoning_chain
    (rule1 : P1 → R3)
    (rule2 : P2 → R4)
    (rule3 : R3 ∧ R4 → R5)
    (rule4 : R5 → R6)
    (rule5 : R6 → R7) :
    P1 → P2 → R7 := by
  intro hP1
  intro hP2
  have hR3 : R3 := rule1 hP1
  have hR4 : R4 := rule2 hP2
  have hR5 : R5 := rule3 ⟨hR3, hR4⟩
  have hR6 : R6 := rule4 hR5
  exact rule5 hR6
