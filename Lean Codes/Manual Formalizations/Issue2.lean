-- المسألة الثانية: تعريف التقليد ومفهومه (Theorem 1: Q1 to JF1)

section Taqlid_Theorem1

-- 1. المتغيرات والقضايا الأساسية
variable {Taqlid                   : Prop}
variable {Action                   : Prop}
variable {Commitment               : Prop}
variable {Taking                   : Prop}
variable {Acceptance               : Prop}
variable {DifferenceIsMerelyVerbal : Prop}
variable {DisputeBWFuqaha          : Prop}

-- كلام العضدي (I1, Cr1, SO2)
variable {AdudiSaying : Prop}

-- علاقة التوقف وشبهتا السبقية والدور (Log1, Res1, Res2)
variable {DependsOn    : Prop → Prop → Prop}
variable {Knowledge    : Prop}
variable {KnowStatus   : Prop}
variable {QurbahIntent : Prop}

-- كلام العلامة الحلي (Cl4, SO3, I2, C2)
variable {TaqlidVerbalMeaning  : Prop}
variable {TaqlidTerminological : Prop}

-- نقض الشبهتين، Cl5 و Cr3
variable {Fatwa                    : Prop}
variable {IsHujja                  : Prop}
variable {NotHujja                 : Prop}
variable {HujjiyahEvidence         : Prop}
variable {ApparentHujjiyahEvidence : Prop}
variable {CertainHujjiyahEvidence  : Prop}

-- شواهد الأخذ في الروايات (C3, Pos1-Pos4, H1-H3)
variable {H1   : Prop}
variable {H2   : Prop}
variable {H3   : Prop}
variable {Pos1 : Prop}
variable {Pos2 : Prop}
variable {Pos3 : Prop}
variable {Pos4 : Prop}

-- نفي دخل الالتزام والنتيجة (Cr5, C5, C6, Pos5)
variable {C5_CommitmentInSafety        : Prop}
variable {C6_CommitmentIsWajibTakhyiri : Prop}
variable {Pos5_UrfiExpression          : Prop}


-- 2. المبرهنة
theorem Theorem1_DefinitionOfTaqlid

    -- C1: عدم النزاع بين الفقهاء يعني أن الخلاف لفظي
    (h_not_verbal_dispute : ¬ DifferenceIsMerelyVerbal → DisputeBWFuqaha)
    (h_no_dispute         : ¬ DisputeBWFuqaha)
    (c1_rule : DifferenceIsMerelyVerbal →
       ((Taqlid → Taking) ↔ (Taqlid → Action)) ∧ ((Taqlid → Action) ↔ (Taqlid → Acceptance)))

    -- SO1: الخلاف اللفظي يعني أن المراد هو العمل
    (h_so1 : DifferenceIsMerelyVerbal → (Taqlid → Action))

    -- I1, Cr1, SO2: كلام العضدي
    (h_adudi   : AdudiSaying)
    (cr1_adudi : DifferenceIsMerelyVerbal → AdudiSaying → ((Taqlid → Taking) ↔ (Taqlid → Action)))

    -- القواعد المنطقية للتوقف (تُستخدم فقط في Res1 و Res2)
    (dep_trans  : ∀ {A B C : Prop}, DependsOn A B ∧ DependsOn B C → DependsOn A C)
    (dep_irrefl : ∀ {A : Prop}, ¬ DependsOn A A)

    -- فروض Res1 و Res2
    (fusul_res1_premise : (Taqlid → Action) → DependsOn Action Knowledge)
    (status_to_action   : DependsOn Knowledge Action)
    (h1                 : (Taqlid → Action) → DependsOn Action QurbahIntent)
    (h2                 : DependsOn QurbahIntent Knowledge)
    (h3                 : DependsOn Knowledge KnowStatus)
    (h4                 : DependsOn KnowStatus Action)

    -- كلام العلامة الحلي (SO3, I2, C2) ومانعة الجمع بين التعريفين
    (verbal_is_action               : TaqlidVerbalMeaning → Action)
    (h_istilahan                    : TaqlidTerminological)
    (istilahan_options              : TaqlidTerminological → ((Taqlid → Action) ∨ (Taqlid → Commitment)))
    (action_and_commitment_disjoint : ¬ ((Taqlid → Action) ∧ (Taqlid → Commitment)))

    -- فروض نقض Res1 ونقض Res2 (Cr2, Fd1)
    (taqlid_to_fatwa      : Taqlid → Fatwa)
    (fatwa_to_hujja       : Fatwa → IsHujja)
    (hujja_to_status      : IsHujja → KnowStatus)
    (fatwa_qurba          : Fatwa → QurbahIntent)
    (qurbah_to_know       : QurbahIntent → Knowledge)
    (know_to_status       : Knowledge → KnowStatus)
    (status_to_action_imp : KnowStatus → Action)

    -- Cl5: الحلي وشرط الحجية
    (hilli : Taqlid → Action ∧ NotHujja)
    (h_cl5 : NotHujja → HujjiyahEvidence → (Fatwa → IsHujja) → (Taqlid → Commitment))

    -- Cr3: خلاف ظاهر أدلة الحجية وخلاف المقطوع به من بعضها
    (h_not_apparent : ¬ ApparentHujjiyahEvidence)
    (h_not_certain  : ¬ CertainHujjiyahEvidence)
    (h_not_huj_ev   : ¬ ApparentHujjiyahEvidence ∧ ¬ CertainHujjiyahEvidence → ¬ HujjiyahEvidence)

    -- C3, Pos1-Pos3, H1-H3, Pos4
    (h_h1              : H1)
    (h_h2              : H2)
    (h_h3              : H3)
    (pos4              : Pos4)
    (h1_to_pos1        : H1 → Pos1)
    (h2_to_pos2        : H2 → Pos2)
    (h3_to_pos3        : H3 → Pos3)
    (c3_taking_to_work : Pos1 ∨ Pos2 ∨ Pos3 ∨ Pos4 → ((Taqlid → Taking) ↔ (Taqlid → Action)))

    -- C4, Cr5, C5, C6
    (c4_or_not    : ((Taqlid → Acceptance) ↔ (Taqlid → Action)) ∨ ¬ ((Taqlid → Acceptance) ↔ (Taqlid → Action)))
    (cr5_to_c5_c6 : ¬ (Taqlid → Commitment) → ¬ C5_CommitmentInSafety ∧ ¬ C6_CommitmentIsWajibTakhyiri)

    -- R1, Pos5, JF1
    (pos5_explanation : (Taqlid → Action) → Pos5_UrfiExpression) :

    (Taqlid → Action) ∧ ¬ (Taqlid → Commitment) := by

  -- 1. C1: عدم النزاع بين الفقهاء ثابت، فالخلاف لفظي
  have h_verbal : DifferenceIsMerelyVerbal :=
    Classical.byContradiction (fun h_nv => h_no_dispute (h_not_verbal_dispute h_nv))

  -- C1 (الاتجاه →) وكلام العضدي (الاتجاه ←): الأخذ والعمل متحدان
  have h_taking_iff_action : (Taqlid → Taking) ↔ (Taqlid → Action) := by
    constructor
    · exact (c1_rule h_verbal).1.mp
    · exact (cr1_adudi h_verbal h_adudi).mpr

  -- SO1: الخلاف لفظي، فالمراد هو العمل
  have h_so1_action : Taqlid → Action :=
    h_so1 h_verbal


  have Res1_and_Res2 : ¬ (Taqlid → Action) := by
    have Res1 : (Taqlid → Action) → False := by
      intro h_taqlid_action
      have h_action_to_know : DependsOn Action Knowledge :=
        fusul_res1_premise h_taqlid_action
      have h_cycle : DependsOn Action Action :=
        dep_trans ⟨h_action_to_know, status_to_action⟩
      exact dep_irrefl h_cycle

    have Res2 : (Taqlid → Action) → False := by
      intro h_taqlid_action
      have h_action_cycle : DependsOn Action Action :=
        dep_trans ⟨dep_trans ⟨dep_trans ⟨h1 h_taqlid_action, h2⟩, h3⟩, h4⟩
      exact dep_irrefl h_action_cycle

    have h_res1_and_res2 : ((Taqlid → Action) → False) ∧ ((Taqlid → Action) → False) :=
      ⟨Res1, Res2⟩
    exact h_res1_and_res2.1

  -- 3. SO3, I2
  have h_verbal_action : TaqlidVerbalMeaning → Action :=
    verbal_is_action

  -- 4. C2, Cl4
  have Cl4 : Taqlid → Commitment := by
    rcases istilahan_options h_istilahan with h_act | h_comm
    · exact False.elim (Res1_and_Res2 h_act)
    · exact h_comm

  -- 5. Cr2, Fd1: not_Res1_and_Res2 : Taqlid → Action ونفي الالتزام مباشرة منه
  have not_Res1_and_Res2 : Taqlid → Action := by
    have not_Res1 : Taqlid → Action :=
      fun ht => status_to_action_imp (hujja_to_status (fatwa_to_hujja (taqlid_to_fatwa ht)))

    have not_Res2 : Taqlid → Action :=
      fun ht => status_to_action_imp (know_to_status (qurbah_to_know (fatwa_qurba (taqlid_to_fatwa ht))))

    have h_not_res1_and_not_res2 : (Taqlid → Action) ∧ (Taqlid → Action) :=
      ⟨not_Res1, not_Res2⟩
    exact h_not_res1_and_not_res2.1

  have res1_res2_contra : False :=
    Res1_and_Res2 not_Res1_and_Res2

  have h_not_commitment : ¬ (Taqlid → Commitment) :=
    fun h_comm => action_and_commitment_disjoint ⟨not_Res1_and_Res2, h_comm⟩

  have cl4_does_not_stand : False :=
    h_not_commitment Cl4

  -- 6. Cl5, Cr3
  have h_commitment_if_evidence : HujjiyahEvidence → (Taqlid → Commitment) :=
    fun h_ev ht => h_cl5 (hilli ht).2 h_ev fatwa_to_hujja ht

  have h_not_ev : ¬ HujjiyahEvidence :=
    h_not_huj_ev ⟨h_not_apparent, h_not_certain⟩

  -- 7. C3: الأخذ بمعنى العمل بشواهد الروايات
  have h_pos1 : Pos1 :=
    h1_to_pos1 h_h1

  have h_c3_taking_iff_action : (Taqlid → Taking) ↔ (Taqlid → Action) :=
    c3_taking_to_work (Or.inl h_pos1)

  -- 8. C4, Cr5: سواء أُريد القبول بمعنى العمل أم لا، لا دخل للالتزام (C5, C6)
  have h_not_c5_c6 : ¬ C5_CommitmentInSafety ∧ ¬ C6_CommitmentIsWajibTakhyiri := by
    rcases c4_or_not with h_c4 | h_not_c4
    · exact cr5_to_c5_c6 h_not_commitment
    · exact cr5_to_c5_c6 h_not_commitment

  -- 9. R1, Pos5, JF1: التفسير العرفي والنتيجة النهائية
  have h_pos5_explanation : Pos5_UrfiExpression :=
    pos5_explanation not_Res1_and_Res2

  exact ⟨not_Res1_and_Res2, h_not_commitment⟩

end Taqlid_Theorem1
----------------------------------------------------------------------------------
-- المسألة الثانية: حكم تعدد المجتهدين عند الاتفاق والاختلاف (Theorem 2: P1, Cond2 إلى F1)
-- النسخة المعتمدة: مطابقة لتسلسل السجل، بسيطة ومنطقية، وفق منهجية المسألة الثامنة

-- برهان مساعد لقاعدة صرف الوجود (Res9 / Pos6): يُطبّق بنفس الصيغة على الخبر وعلى الفتوى
theorem sarf_wujud_all_and_not_one
    {α : Type}
    (Hujja           : α → Prop)
    (SameRuling      : α → α → Prop)
    (Restricted      : Prop)
    (x1 x2           : α)
    (h_neq           : x1 ≠ x2)
    (h_ag            : ∀ x y : α, SameRuling x y)
    (res9_sarf_wujud : ∀ x y : α, SameRuling x y → Hujja x → Hujja y)
    (h_uniq          : Restricted → ∀ x y : α, Hujja x → Hujja y → x = y)
    (h_one           : ∃ x : α, Hujja x) :
    ((∃ x : α, Hujja x) ↔ (∀ x : α, Hujja x)) ∧ (∀ x : α, Hujja x) ∧ ¬ Restricted := by
  have h_iff : (∃ x : α, Hujja x) ↔ (∀ x : α, Hujja x) :=
    ⟨fun ⟨x0, hx0⟩ x => res9_sarf_wujud x0 x (h_ag x0 x) hx0,
     fun h_all => ⟨x1, h_all x1⟩⟩
  have h_all : ∀ x : α, Hujja x := h_iff.mp h_one
  have h_not_one : ¬ Restricted := fun h_r => h_neq (h_uniq h_r x1 x2 (h_all x1) (h_all x2))
  exact ⟨h_iff, h_all, h_not_one⟩


section MultipleMujtahids_Theorem2

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Mujtahid     : Type}
variable {Khabar       : Type}
variable {Entity       : Type}
variable {Act          : Type}
variable {FatwaRank    : Type}
variable {RulingOption : Type}

-- P1, Cond2, Cond3, Res9, Pos6
variable {IsHujjaFatwa  : Mujtahid → Prop}
variable {IsHujjaKhabar : Khabar → Prop}
variable {SameRuling    : ∀ {α : Type}, α → α → Prop}

variable {m1 : Mujtahid}
variable {m2 : Mujtahid}
variable {k1 : Khabar}
variable {k2 : Khabar}

variable {MultipleMujtahids  : Prop}
variable {Cond2_Agreement    : Prop}
variable {Cond3_Disagreement : Prop}

-- A1, A2 → Res10، مع H4-H7 (فصل المضمون عن الظهور والحجية)
variable {A1Says  : Prop}
variable {A1Zuhur : Prop}
variable {A2Says  : Prop}
variable {A2Zuhur : Prop}
variable {Res10_QuranicIndication : Prop}
variable {H4Says  : Prop}
variable {H4Hujja : Prop}
variable {H5Says  : Prop}
variable {H5Hujja : Prop}
variable {H6Says  : Prop}
variable {H6Hujja : Prop}
variable {H7Says  : Prop}
variable {H7Hujja : Prop}

-- Res8, R3, Pos6
variable {RestrictedToOneFatwa  : Prop}
variable {RestrictedToOneKhabar : Prop}
variable {EvidenceForTaiyin     : Prop}
variable {TaqlidAll             : Prop}
variable {TaqlidSome            : Prop}

-- JF2, Ist1, R4, Res11 (الفصل بين التعيين الشخصي والتعيين المقابل للترديد)
variable {PersonalTaiyinInTaqlid       : Prop}
variable {Ist1_TaiyinMeansExitTaraddud : Prop}
variable {R4_ValidTaiyin               : Prop}

variable {IsMoraddad         : Entity → Prop}
variable {HasExternalReality : Entity → Prop}
variable {IsRulingSubject    : Entity → Prop}
variable {IsHujjaSubject     : Entity → Prop}

-- Cond4, Cl6-Cl8, Res12-Res14, R5
variable {AllHujja      : Prop}
variable {OneHujja      : Prop}
variable {NoHujja       : Prop}
variable {HujjaByChoice : Prop}

variable {IsObligatory    : Act → Prop}
variable {act_a           : Act}
variable {HujjaOfMujtahid : Mujtahid → Prop}
variable {fatwaRank       : Mujtahid → FatwaRank}
variable {Favors          : FatwaRank → FatwaRank → Prop}
variable {IsAgainstIjma   : RulingOption → Prop}
variable {no_hujja_option : RulingOption}

-- I4, Ist5, C7, F1
variable {IsPrerequisite : Prop → Prop → Prop}
variable {Choice         : Prop}
variable {Commitment     : Prop}
variable {Taqlid         : Prop}


-- 2. المبرهنة الكاملة (P1 إلى F1)
theorem Theorem2_MultipleMujtahids
    -- P1 & Cond2: تعدد المجتهدين وتقسيم المسألة إلى اتفاق (Cond2) واختلاف (Cond3)
    (h_mult      : MultipleMujtahids)
    (p1_division : MultipleMujtahids → Cond2_Agreement ∨ Cond3_Disagreement)
    (h_diff      : m1 ≠ m2)
    (cond2_agree : Cond2_Agreement → ∀ x y : Mujtahid, SameRuling x y)

    -- A1, A2 → Res10، مع H4-H7 (فصل المضمون عن الظهور والحجية، وكفاية أي شاهد بـ ∨)
    (a1_says : A1Says) (a1_zuhur : A1Says → A1Zuhur)
    (a2_says : A2Says) (a2_zuhur : A2Says → A2Zuhur)
    (quran_to_res10 : A1Zuhur ∨ A2Zuhur → Res10_QuranicIndication)
    (h4_says : H4Says) (h4_hujja : H4Says → H4Hujja)
    (h5_says : H5Says) (h5_hujja : H5Says → H5Hujja)
    (h6_says : H6Says) (h6_hujja : H6Says → H6Hujja)
    (h7_says : H7Says) (h7_hujja : H7Says → H7Hujja)
    (evidences_to_hujja :
      Res10_QuranicIndication ∨ H4Hujja ∨ H5Hujja ∨ H6Hujja ∨ H7Hujja →
      ∃ m : Mujtahid, IsHujjaFatwa m)

    -- Res9 (صرف الوجود): توافق الفردين في الحكم ينقل الحجية بينهما (في الخبر والفتوى)
    (res9_sarf_wujud : ∀ {α : Type} (Hujja : α → Prop) (x y : α),
      SameRuling x y → Hujja x → Hujja y)

    -- Pos6: معطيات تعدد الخبر المتفق على حكم واحد
    (h_khabar_agree  : ∀ a b : Khabar, SameRuling a b)
    (h_khabar_diff   : k1 ≠ k2)
    (h_khabar_one    : ∃ k : Khabar, IsHujjaKhabar k)
    (khabar_one_only : RestrictedToOneKhabar → ∀ a b : Khabar, IsHujjaKhabar a → IsHujjaKhabar b → a = b)

    -- R3, Res8, JF2: جواز تقليد الجميع والبعض، نفي دليل التعيين الشخصي وضعف أخذه في مفهوم التقليد
    (fatwa_one_only                 : RestrictedToOneFatwa → ∀ x y : Mujtahid, IsHujjaFatwa x → IsHujjaFatwa y → x = y)
    (evidence_to_taiyin             : EvidenceForTaiyin → RestrictedToOneFatwa)
    (hujja_to_taqlid_all            : (∀ m : Mujtahid, IsHujjaFatwa m) → TaqlidAll)
    (hujja_to_taqlid_some           : (∃ m : Mujtahid, IsHujjaFatwa m) → TaqlidSome)
    (taiyin_in_taqlid_needs_evidence : PersonalTaiyinInTaqlid → EvidenceForTaiyin)

    -- Res11, Ist1, R4: الفرد المردد لا خارجية له، فيلزم الخروج عن التردد في موضوع الحجية والأحكام
    (res11_moraddad_no_reality  : ∀ (e : Entity), IsMoraddad e → ¬ HasExternalReality e)
    (res11_ruling_needs_reality : ∀ (e : Entity), IsRulingSubject e → HasExternalReality e)
    (hujja_is_ruling            : ∀ (e : Entity), IsHujjaSubject e → IsRulingSubject e)
    (ist1_to_r4 :
      Ist1_TaiyinMeansExitTaraddud →
      (∀ (e : Entity), IsHujjaSubject e → ¬ IsMoraddad e) →
      R4_ValidTaiyin)

    -- Cond4, Cl6-Cl8, Res12-Res14: حصر الاحتمالات وإبطال الأقوال الثلاثة عند الاختلاف
    (cond4_disagreement_cases : Cond3_Disagreement → AllHujja ∨ OneHujja ∨ NoHujja ∨ HujjaByChoice)
    (res12_contradiction      : AllHujja → (IsObligatory act_a ∧ ¬ IsObligatory act_a))
    (favors_irrefl            : ∀ (x : FatwaRank), ¬ Favors x x)
    (h_eq_rank                : fatwaRank m1 = fatwaRank m2)
    (res13_one_hujja_split    : OneHujja → HujjaOfMujtahid m1 ∨ HujjaOfMujtahid m2)
    (res13_m1_favors          : HujjaOfMujtahid m1 → Favors (fatwaRank m1) (fatwaRank m2))
    (res13_m2_favors          : HujjaOfMujtahid m2 → Favors (fatwaRank m2) (fatwaRank m1))
    (res14_against_ijma       : ∀ (opt : RulingOption), IsAgainstIjma opt → False)
    (res14_no_hujja_ijma      : NoHujja → IsAgainstIjma no_hujja_option)

    -- I4, Ist5, C7, F1: الاختيار مقدمة للتقليد وهو عين الالتزام، ومقدمة الشيء غير عينه (مع R1 في شق الاتفاق)
    (i4_choice_is_prereq       : HujjaByChoice → IsPrerequisite Choice Taqlid)
    (ist5_choice_is_commitment : Choice = Commitment)
    (c7_prereq_not_self        : IsPrerequisite Commitment Taqlid → ¬ (Taqlid → Commitment))
    (h_r1_on_agreement         : Cond2_Agreement → ¬ (Taqlid → Commitment)) :

    -- الهدف المركّز للمبرهنة (نقض قيدي O1 عند تعدد المجتهدين): JF2 (نفي التعيين الشخصي عند الاتفاق) و F1 (نفي أن التقليد هو الالتزام)
    (Cond2_Agreement → ¬ PersonalTaiyinInTaqlid) ∧ ¬ (Taqlid → Commitment) := by

  -- 1. Pos6: تطبيق البرهان المساعد لقاعدة صرف الوجود على تعدد الخبر المتفق
  have h_pos6 : ¬ RestrictedToOneKhabar :=
    (sarf_wujud_all_and_not_one IsHujjaKhabar SameRuling RestrictedToOneKhabar
      k1 k2 h_khabar_diff h_khabar_agree (res9_sarf_wujud IsHujjaKhabar)
      khabar_one_only h_khabar_one).2.2

  -- 2. Res11, Ist1, R4: الفرد المردد لا خارجية له فلا يصلح موضوعاً للأحكام ولا للحجية، فيصح التعيين بمعنى نفي الترديد
  have h_r4_valid_taiyin : Ist1_TaiyinMeansExitTaraddud → R4_ValidTaiyin := fun h_ist1 =>
    ist1_to_r4 h_ist1 fun e h_hujja h_mor =>
      res11_moraddad_no_reality e h_mor (res11_ruling_needs_reality e (hujja_is_ruling e h_hujja))

  -- 3. الشق الأول (Cond2): اتفاق المجتهدين (A1 → Res10 → Res9 → R3 → Res8 → JF2)
  have h_agreement_jf2 : Cond2_Agreement → ¬ PersonalTaiyinInTaqlid := by
    intro h_cond2
    have h_fatwa_one : ∃ m : Mujtahid, IsHujjaFatwa m :=
      evidences_to_hujja (Or.inl (quran_to_res10 (Or.inl (a1_zuhur a1_says))))
    have h_sarf :=
      sarf_wujud_all_and_not_one IsHujjaFatwa SameRuling RestrictedToOneFatwa
        m1 m2 h_diff (cond2_agree h_cond2) (res9_sarf_wujud IsHujjaFatwa)
        fatwa_one_only h_fatwa_one
    have h_r3 : TaqlidAll ∧ TaqlidSome :=
      ⟨hujja_to_taqlid_all h_sarf.2.1, hujja_to_taqlid_some h_fatwa_one⟩
    have h_res8 : ¬ EvidenceForTaiyin := fun h_ev => h_sarf.2.2 (evidence_to_taiyin h_ev)
    exact fun h_t => h_res8 (taiyin_in_taqlid_needs_evidence h_t)

  -- 4. الشق الثاني (Cond3/Cond4): حصر الاحتمالات وإبطال الثلاثة (Cl6-Cl8 / Res12-Res14 → R5) ثم I4, Ist5, C7
  have h_disagreement_c7 : Cond3_Disagreement → ¬ (Taqlid → Commitment) := by
    intro h_cond3
    have h_r5_choice : HujjaByChoice := by
      rcases cond4_disagreement_cases h_cond3 with h_all | h_one | h_none | h_choice
      · have h_c := res12_contradiction h_all
        exact False.elim (h_c.2 h_c.1)
      · rcases res13_one_hujja_split h_one with hm1 | hm2
        · have h_f := res13_m1_favors hm1
          rw [h_eq_rank] at h_f
          exact False.elim (favors_irrefl (fatwaRank m2) h_f)
        · have h_f := res13_m2_favors hm2
          rw [h_eq_rank] at h_f
          exact False.elim (favors_irrefl (fatwaRank m2) h_f)
      · exact False.elim (res14_against_ijma no_hujja_option (res14_no_hujja_ijma h_none))
      · exact h_choice
    have h_pr : IsPrerequisite Choice Taqlid := i4_choice_is_prereq h_r5_choice
    rw [ist5_choice_is_commitment] at h_pr
    exact c7_prereq_not_self h_pr

  -- 5. F1: النتيجة النهائية عبر P1 (في شق الاتفاق بـ R1 وفي شق الاختلاف بـ C7)
  have h_f1 : ¬ (Taqlid → Commitment) := by
    rcases p1_division h_mult with h_cond2 | h_cond3
    · exact h_r1_on_agreement h_cond2
    · exact h_disagreement_c7 h_cond3

  exact ⟨h_agreement_jf2, h_f1⟩

end MultipleMujtahids_Theorem2

-------------------------------------------------------------------------------------------------------------------------------------------------
-- المسألة الثانية: المبرهنة الثالثة — اختلاف المجتهدين ومقدمية الالتزام (Theorem 3: Cond4 إلى F1، الصفوف 64–75)

section Disagreement_Theorem3

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Act          : Type}
variable {Mujtahid     : Type}
variable {FatwaRank    : Type}
variable {RulingOption : Type}

-- Cond4: شق الاختلاف والاحتمالات الأربعة (Cl6, Cl7, Cl8, R5)
variable {Cond4_Disagreement : Prop}
variable {AllHujja           : Prop}
variable {OneHujja           : Prop}
variable {NoHujja            : Prop}
variable {HujjaByChoice      : Prop}

-- Res12: التكاذب الموجب للتناقض في الفعل الواحد
variable {IsObligatory : Act → Prop}
variable {act_a        : Act}

-- Res13: امتناع الترجيح بلا مرجح بين مجتهدين متساويين
variable {m1              : Mujtahid}
variable {m2              : Mujtahid}
variable {HujjaOfMujtahid : Mujtahid → Prop}
variable {fatwaRank       : Mujtahid → FatwaRank}
variable {Favors          : FatwaRank → FatwaRank → Prop}

-- Res14: مخالفة الإجماع والسيرة
variable {IsAgainstIjmaAndSira : RulingOption → Prop}
variable {no_hujja_option      : RulingOption}

-- I4, Ist5, C7, F1: الاختيار والالتزام ومقدميته للتقليد
variable {IsPrerequisite : Prop → Prop → Prop}
variable {Choice         : Prop}
variable {Commitment     : Prop}
variable {Taqlid         : Prop}


-- 2. المبرهنة الثالثة (Cond4 إلى F1)
theorem Theorem3_DisagreementAndCommitment
    -- Cond4: عند اختلاف المجتهدين تنحصر الاحتمالات في أربعة
    (cond4_cases : Cond4_Disagreement → AllHujja ∨ OneHujja ∨ NoHujja ∨ HujjaByChoice)

    -- Cl6 & Res12: إبطال حجية الجميع للتكاذب الموجب للتناقض (الفعل واجب وغير واجب معاً)
    (res12_contradiction : AllHujja → IsObligatory act_a ∧ ¬ IsObligatory act_a)

    -- Cl7 & Res13: إبطال حجية واحد معين لامتناع الترجيح بلا مرجح مع تساوي المجتهدين
    (favors_irrefl   : ∀ x : FatwaRank, ¬ Favors x x)
    (h_eq_rank       : fatwaRank m1 = fatwaRank m2)
    (res13_one_split : OneHujja → HujjaOfMujtahid m1 ∨ HujjaOfMujtahid m2)
    (res13_m1_favors : HujjaOfMujtahid m1 → Favors (fatwaRank m1) (fatwaRank m2))
    (res13_m2_favors : HujjaOfMujtahid m2 → Favors (fatwaRank m2) (fatwaRank m1))

    -- Cl8 & Res14: إبطال التساقط والرجوع لغير الفتوى لمخالفة الإجماع والسيرة
    (res14_against_ijma  : ∀ opt : RulingOption, ¬ IsAgainstIjmaAndSira opt)
    (res14_no_hujja_ijma : NoHujja → IsAgainstIjmaAndSira no_hujja_option)

    -- I4, Ist5, C7, F1: الاختيار مقدمة لتحصيل الحجة (التقليد)، وهو عين الالتزام، ومقدمة الشيء غير عينه
    (i4_choice_prereq          : HujjaByChoice → IsPrerequisite Choice Taqlid)
    (ist5_choice_is_commitment : Choice = Commitment)
    (c7_prereq_not_self        : IsPrerequisite Commitment Taqlid → ¬ (Taqlid → Commitment)) :

    -- النتيجة (C7 و F1): عند اختلاف المجتهدين يكون الالتزام مقدمة للتقليد لا أنه عينه
    Cond4_Disagreement → IsPrerequisite Commitment Taqlid ∧ ¬ (Taqlid → Commitment) := by

  intro h_cond4

  -- 1. R5: حصر الاحتمالات وإبطال Cl6 (Res12) و Cl7 (Res13) و Cl8 (Res14) لتعيّن الحجية بما يختاره
  have h_r5_choice : HujjaByChoice := by
    rcases cond4_cases h_cond4 with h_all | h_one | h_none | h_choice
    · -- Cl6 & Res12: التكاذب والتناقض
      have h_contra := res12_contradiction h_all
      exact False.elim (h_contra.2 h_contra.1)
    · -- Cl7 & Res13: الترجيح بلا مرجح مع تساوي الرتبة
      rcases res13_one_split h_one with hm1 | hm2
      · have h_f := res13_m1_favors hm1
        rw [h_eq_rank] at h_f
        exact False.elim (favors_irrefl (fatwaRank m2) h_f)
      · have h_f := res13_m2_favors hm2
        rw [h_eq_rank] at h_f
        exact False.elim (favors_irrefl (fatwaRank m2) h_f)
    · -- Cl8 & Res14: مخالفة الإجماع والسيرة
      exact False.elim (res14_against_ijma no_hujja_option (res14_no_hujja_ijma h_none))
    · exact h_choice

  -- 2. I4 و Ist5: الاختيار مقدمة لتحصيل الحجة، وليس الاختيار إلا الالتزام
  have h_commitment_prereq : IsPrerequisite Commitment Taqlid := by
    have h_choice_prereq : IsPrerequisite Choice Taqlid := i4_choice_prereq h_r5_choice
    rw [ist5_choice_is_commitment] at h_choice_prereq
    exact h_choice_prereq

  -- 3. C7 و F1: الالتزام مقدمة للتقليد لا أنه عينه، فبطلت دعوى أن التقليد هو الالتزام
  have h_f1_not_commitment : ¬ (Taqlid → Commitment) :=
    c7_prereq_not_self h_commitment_prereq

  exact ⟨h_commitment_prereq, h_f1_not_commitment⟩

end Disagreement_Theorem3
