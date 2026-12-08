-- المسألة السابعة: نية الصوم في النذر المعين (Theorem 1: Q1 to Cr6)

section NadhrMuayyan_Theorem1

-- 1. المتغيرات والقضايا الأساسية
variable {QurbahSufficientInDeterminedNadhr : Prop}
variable {IntentQurbah : Prop}
variable {NeedsTaiyin : Prop}
variable {RequiresWujubIntent : Prop}

-- أصحاب الأقوال
variable {SO1_Scholars : Prop}
variable {JF2_Motamad  : Prop}
variable {JF1_Muhaqqiq : Prop}
variable {SO2_Shaykh   : Prop}

-- حيثيات برهان المعتمد (Cl1)
variable {DeterminedNadhr          : Prop}
variable {DeterminedTime           : Prop}
variable {LikeRamadan              : Prop}
variable {DifferenceInTaiyinOrigin : Prop}
variable {DifferenceInRuling       : Prop}

-- حيثيات الدليل الأول للخصم ونقده (Res2, Res5, Res6)
variable {LikeAbsoluteNadr : Prop}

-- حيثيات الدليل الثاني للخصم ونقده (Res3, I1, Ist1, Res4, Res7, Res8)
variable {Act                : Prop}
variable {BasedOnIntent      : Prop}
variable {UsuliRule          : Prop}
variable {Ramadan            : Prop}
variable {CauseInRamadan     : Prop}
variable {CauseInNadr        : Prop}
variable {AqliImpossibility  : Prop}
variable {ShariImpossibility : Prop}

-- حيثيات ملازمة الشهيد الثاني ونقدها (SA1, Res10, Ref1 / Cr6)
variable {Ref1_ShahidConcession : Prop}


-- 2. المبرهنة الكاملة (Q1 to Cr6)
theorem Theorem1_NadhrMuayyan
    -- الفروض الموضوعية
    (h_intent  : IntentQurbah)
    (h_nadhr   : DeterminedNadhr)
    (h_ramadan : Ramadan)
    (h_act     : Act)

    -- Claim 1 Claimant: SO1 & JF2
    (so1_rule : SO1_Scholars → QurbahSufficientInDeterminedNadhr)
    (h_so1    : SO1_Scholars)
    (jf2_rule : JF2_Motamad → QurbahSufficientInDeterminedNadhr)
    (h_jf2    : JF2_Motamad)

    -- برهان Cl1: Res1, Pos1, P1, R1
    (res1_time       : DeterminedNadhr → DeterminedTime)
    (pos1_ramadan    : DeterminedTime → LikeRamadan)
    (p1_r1_rule      : Ramadan ∧ DeterminedNadhr → DifferenceInTaiyinOrigin ∧ ¬ DifferenceInRuling)
    (ramadan_analogy : LikeRamadan → ¬ DifferenceInRuling → QurbahSufficientInDeterminedNadhr)

    -- Claim 2 Claimant: JF1 & SO2 & Cl3
    (jf1_rule : JF1_Muhaqqiq → ¬ QurbahSufficientInDeterminedNadhr)
    (h_jf1    : JF1_Muhaqqiq)
    (so2_rule : SO2_Shaykh → ¬ QurbahSufficientInDeterminedNadhr)
    (h_so2    : SO2_Shaykh)
    (cl3_rule : DeterminedNadhr → NeedsTaiyin → ¬ QurbahSufficientInDeterminedNadhr)

    -- Claimant 1 (Res2) & Rebuttal Res5 & Rebuttal Res6
    (question_here        : QurbahSufficientInDeterminedNadhr ∨ ¬ QurbahSufficientInDeterminedNadhr)
    (res2                 : ¬ QurbahSufficientInDeterminedNadhr → NeedsTaiyin)
    (r2_needs_to_not_suff : NeedsTaiyin → ¬ QurbahSufficientInDeterminedNadhr)
    (res2_like_absolute   : NeedsTaiyin → LikeAbsoluteNadr)
    (res6_false_analogy   : LikeAbsoluteNadr → ¬ DeterminedNadhr)

    -- Claimant 2 (UsuliRule / Res3) & Rebuttal Res7 & Rebuttal Res8
    (acts_based_on_intent    : Act → BasedOnIntent)
    (usuli_rule_def          : BasedOnIntent → UsuliRule)
    (usuli_rule_needs_taiyin : UsuliRule → (∀ (_ : Act), NeedsTaiyin))
    (ramadan_exception       : (∃ (_ : Act), Ramadan) → CauseInRamadan → ¬ NeedsTaiyin)
    (res7_rebuttal           : ∀ (_ : Act), IntentQurbah → ¬ NeedsTaiyin)
    (vow_equals_ramadan      : (CauseInRamadan ↔ CauseInNadr) → CauseInNadr → ¬ NeedsTaiyin)
    (Cond1_Cond2             : AqliImpossibility ∨ ShariImpossibility)
    (R5                      : AqliImpossibility → (¬ CauseInRamadan ∧ ¬ CauseInNadr))
    (R6                      : ShariImpossibility → (CauseInRamadan ∧ CauseInNadr))

    -- SA1 & Res10 & Ref1 (Cr6)
    (sa1_entailment : NeedsTaiyin → RequiresWujubIntent)
    (h_ref1         : Ref1_ShahidConcession)
    (ref1_to_res10  : Ref1_ShahidConcession → (NeedsTaiyin → ¬ RequiresWujubIntent)) :

    QurbahSufficientInDeterminedNadhr := by

  -- 1. إثبات Cl1 (برهان المعتمد + SO1 + JF2)
  have h_time : DeterminedTime :=
    res1_time h_nadhr

  have h_like_ram : LikeRamadan :=
    pos1_ramadan h_time

  have h_p1_r1 : DifferenceInTaiyinOrigin ∧ ¬ DifferenceInRuling :=
    p1_r1_rule ⟨h_ramadan, h_nadhr⟩

  have _h_diff_origin : DifferenceInTaiyinOrigin :=
    h_p1_r1.1

  have h_no_diff_ruling : ¬ DifferenceInRuling :=
    h_p1_r1.2

  have h_cl1 : QurbahSufficientInDeterminedNadhr :=
    ramadan_analogy h_like_ram h_no_diff_ruling

  have _cl1_so1 : QurbahSufficientInDeterminedNadhr :=
    so1_rule h_so1

  have _cl1_jf2 : QurbahSufficientInDeterminedNadhr :=
    jf2_rule h_jf2

  -- 2. إبطال Cl2 ودرء أقوال الخلاف (JF1 و SO2)
  have cl2_refutation : ¬ QurbahSufficientInDeterminedNadhr → False :=
    fun h_cl2 => h_cl2 h_cl1

  have _jf1_contra : False :=
    cl2_refutation (jf1_rule h_jf1)

  have _so2_contra : False :=
    cl2_refutation (so2_rule h_so2)

  -- 3. إبطال الدليل الأول (Res2) بالمصادرة (Res5) والقياس مع الفارق (Res6)
  have q := question_here
  have circle : ¬ QurbahSufficientInDeterminedNadhr ↔ NeedsTaiyin := ⟨res2, r2_needs_to_not_suff⟩

  -- عكس النقيض لـ res2: (¬ NeedsTaiyin → QurbahSufficientInDeterminedNadhr)
  have not_taiyin_to_cl1 : ¬ NeedsTaiyin → QurbahSufficientInDeterminedNadhr := by
    intro h_no_taiyin
    rcases q with s | ns
    · exact s
    · exact absurd (res2 ns) h_no_taiyin

  -- أ. إبطال التعيين بالمصادرة على المطلوب (Res5)
  have res5_rebuttal : ¬ NeedsTaiyin := by
    intro hn
    rcases q with _s | ns
    · exact (circle.2 hn) h_cl1
    · exact ns h_cl1

  -- ب. إبطال التعيين والقياس على النذر المطلق (Pos2 + Res6)
  have res6_rebuttal : ¬ NeedsTaiyin :=
    fun hn => (res6_false_analogy (res2_like_absolute hn)) h_nadhr

  -- 4. إبطال الدليل الثاني (UsuliRule / Res3) وتفريع (Cl3) ونقض (Res7, Res8)
  have h_based : BasedOnIntent :=
    acts_based_on_intent h_act

  have h_usuli : UsuliRule :=
    usuli_rule_def h_based

  have h_needs2 : NeedsTaiyin :=
    usuli_rule_needs_taiyin h_usuli h_act

  have _res5_contra : False :=
    res5_rebuttal h_needs2

  have _res6_contra : False :=
    res6_rebuttal h_needs2

  have _cl3_contra : False :=
    cl2_refutation (cl3_rule h_nadhr h_needs2)

  -- Rebuttal Res7
  have h_not_taiyin : ¬ NeedsTaiyin :=
    res7_rebuttal h_act h_intent

  have _res7_contra : False :=
    h_not_taiyin h_needs2

  -- Rebuttal Res8: Cond1_Cond2 & R5 & R6
  have h_causes_equiv : CauseInRamadan ↔ CauseInNadr := by
    rcases Cond1_Cond2 with h_aqli | h_shari
    · have h_r5 := R5 h_aqli
      exact ⟨fun h_ram => absurd h_ram h_r5.1, fun h_vow => absurd h_vow h_r5.2⟩
    · have h_r6 := R6 h_shari
      have _ram_no_taiyin : ¬ NeedsTaiyin :=
        ramadan_exception ⟨h_act, h_ramadan⟩ h_r6.1
      exact ⟨fun _ => h_r6.2, fun _ => h_r6.1⟩

  have res8_vow_no_taiyin : CauseInNadr → ¬ NeedsTaiyin :=
    vow_equals_ramadan h_causes_equiv

  -- استخدام res8_vow_no_taiyin كداعم لـ Cl1 عبر عكس النقيض لـ res2
  have _cl1_from_res8 : CauseInNadr → QurbahSufficientInDeterminedNadhr :=
    fun h_cause => not_taiyin_to_cl1 (res8_vow_no_taiyin h_cause)

  -- 5. إبطال ملازمة الشهيد الثاني (SA1) بـ Res10 و Ref1 (Cr6)
  have h_res10 : NeedsTaiyin → ¬ RequiresWujubIntent :=
    ref1_to_res10 h_ref1

  have h_wujub : RequiresWujubIntent :=
    sa1_entailment h_needs2

  have h_not_wujub : ¬ RequiresWujubIntent :=
    h_res10 h_needs2

  have _sa1_contra : False :=
    h_not_wujub h_wujub

  -- 6. النتيجة النهائية (Cl1)
  exact h_cl1

end NadhrMuayyan_Theorem1

-- المسألة السابعة: الجزء الثاني (Q2 to Cond7)

section Issue07_Part2

variable {SpecifyAbsoluteNadhr : Prop}
variable {DeterminedNadhr      : Prop}
variable {DeterminedTime       : Prop}
variable {OtherTimesExcluded   : Prop}

-- حيثيات Cl4 (Res11, Ist2, R8)
variable {OtherTimesValidForIt : Prop}
variable {OnlyGivesImmediacy   : Prop}
variable {LikeAbsoluteWajib    : Prop}

-- حيثيات I2 (Cond3, R10, Cond4, R11, JI3, Res13)
variable {RulingRevolvesAroundWordMuayyan : Prop}
variable {Def1_MissedBecomesQada          : Prop}
variable {Def2_CannotDelayFromTime        : Prop}
variable {IsLexicallyMuayyan              : Prop}

-- حيثيات قضاء رمضان (R13, Cond5, R14, Cond6, Cond7)
variable {NarrowedRamadanQada            : Prop}
variable {NoOtherWajibFastInDhimma       : Prop}
variable {MandubInvalidWhenWajibInDhimma : Prop}


-- 1. مبرهنة فرع نذر تعيين المنذور المطلق (Q2 إلى Res14)
theorem Theorem2_SpecifyAbsoluteNadhr
    (h_spec : SpecifyAbsoluteNadhr)

    -- Cl4: No (Res11, Ist2, R8)
    (res11_ist2_rule : SpecifyAbsoluteNadhr → OtherTimesValidForIt ∧ OnlyGivesImmediacy)
    (r8_rule         : OtherTimesValidForIt ∧ OnlyGivesImmediacy → LikeAbsoluteWajib)
    (cl4_rule        : LikeAbsoluteWajib → ¬ DeterminedNadhr)

    -- Cl5: Yes (Res12, R9)
    (res12_factors : SpecifyAbsoluteNadhr → DeterminedTime ∧ OtherTimesExcluded)
    (res12_rule    : DeterminedTime ∧ OtherTimesExcluded → DeterminedNadhr)

    -- I2 (Cond3, R10, Cond4, R11) & Rebuttal (JI3, Res13)
    (h_word_claim   : RulingRevolvesAroundWordMuayyan)
    (i2_claim       : SpecifyAbsoluteNadhr → RulingRevolvesAroundWordMuayyan →
                        Def1_MissedBecomesQada ∨ Def2_CannotDelayFromTime)
    (cond3_to_r10   : Def1_MissedBecomesQada → ¬ IsLexicallyMuayyan)
    (cond4_to_r11   : Def2_CannotDelayFromTime → IsLexicallyMuayyan)
    (res13_rebuttal : SpecifyAbsoluteNadhr → ¬ RulingRevolvesAroundWordMuayyan) :

    DeterminedNadhr := by

  -- 1. Cl5 عبر Res12 (DeterminedTime ∧ OtherTimesExcluded → DeterminedNadhr)
  have h_factors : DeterminedTime ∧ OtherTimesExcluded :=
    res12_factors h_spec

  have h_det_nadhr : DeterminedNadhr :=
    res12_rule h_factors

  -- 2. استعراض Cl4 (Res11, Ist2, R8) وإبطاله بالتناقض (False)
  have h_res11_ist2 : OtherTimesValidForIt ∧ OnlyGivesImmediacy :=
    res11_ist2_rule h_spec

  have h_r8 : LikeAbsoluteWajib :=
    r8_rule h_res11_ist2

  have h_cl4 : ¬ DeterminedNadhr :=
    cl4_rule h_r8

  have _cl4_contra : False :=
    h_cl4 h_det_nadhr

  -- 3. استعراض I2 (Cond3, R10, Cond4, R11) وإبطاله بـ Res13 (False)
  have h_defs : Def1_MissedBecomesQada ∨ Def2_CannotDelayFromTime :=
    i2_claim h_spec h_word_claim

  have _r10_or_r11 : ¬ IsLexicallyMuayyan ∨ IsLexicallyMuayyan := by
    rcases h_defs with h_def1 | h_def2
    · exact Or.inl (cond3_to_r10 h_def1)
    · exact Or.inr (cond4_to_r11 h_def2)

  have h_no_word : ¬ RulingRevolvesAroundWordMuayyan :=
    res13_rebuttal h_spec

  have _res13_contra : False :=
    h_no_word h_word_claim

  -- 4. R12 & Res14: SpecifyAbsoluteNadhr ↔ DeterminedNadhr since res12
  have r12_equiv : SpecifyAbsoluteNadhr ↔ DeterminedNadhr :=
    ⟨fun hs => res12_rule (res12_factors hs), fun _ => h_spec⟩

  have h_solution : DeterminedNadhr :=
    r12_equiv.1 h_spec

  exact h_solution


-- استدلال فقهي آخر عن قضاء شهر رمضان
theorem r13_narrowed_ramadan_qada
    (h_det : DeterminedNadhr) :
    NarrowedRamadanQada → (¬ DeterminedNadhr ∨ DeterminedNadhr) :=
  fun _ => Or.inr h_det

theorem r14_general_ramadan_qada {NoOtherSiyam WajibSiyam MustahabSiyam RamadanQada}
    (h_no_other : NoOtherSiyam)
    (fd1 : WajibSiyam → ¬ MustahabSiyam) :
    (RamadanQada → DeterminedNadhr) → NoOtherSiyam ∧ (WajibSiyam → ¬ MustahabSiyam) :=
  fun _ => ⟨h_no_other, fd1⟩

end Issue07_Part2
